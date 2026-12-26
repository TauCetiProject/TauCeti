/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# The connection form of a covariant derivative in a trivialization

In a trivialization `e` of a vector bundle with fibre `F`, a covariant derivative has the form
`D = d + A` on sections differentiable at the point of evaluation, where `A` is a one-form with
values in the continuous endomorphisms of `F`. The base and the fibre may be infinite-dimensional.
When `F` is infinite-dimensional, the sum and Leibniz rules alone do not force this shape: if `T` is
a discontinuous linear endomorphism of `F` and `l` a nonzero covector field, then
`s ↦ ds + l ⊗ T s` satisfies both rules. So the shape is stated as a predicate; for
finite-dimensional `F` it is a theorem.

## Main definitions and results

* `Bundle.Trivialization.HasLocalConnectionForm`: the operation `D` is `d + A` on a set `u` in `e`,
  for sections differentiable at the point of evaluation.
* `Bundle.Trivialization.HasLocalConnectionForm.isCovariantDerivativeOn`: then `D` is a covariant
  derivative.
* `Bundle.Trivialization.HasLocalConnectionForm.eqOn`: the form `A` is unique on `u`.
* `Bundle.Trivialization.HasLocalConnectionForm.apply_eq_conj_sub`: the change of trivialization
  `A' = g A g⁻¹ - dg g⁻¹`.
* `Bundle.Trivialization.covariantDerivativeOfConnectionForm`: the covariant derivative `d + A` of
  a given one-form, with `Bundle.Trivialization.covariantDerivativeOfConnectionForm_apply` its value
  on any section.
* `IsCovariantDerivativeOn.exists_hasLocalConnectionForm`: existence of `A` for finite-dimensional
  fibres.
-/

public section

open Bundle Filter FiberBundle Set TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

namespace Bundle.Trivialization

/-- The operation `D` on sections has **local connection form** `A` on `u` in the trivialization
`e`: at each point `x` of `u`, which lies in the base set of `e`, the coordinates of `D σ` are
`ds + A s` for every section `σ` differentiable at `x`, where `s` are the coordinates of `σ`.
Nothing is required of `D σ` at points where `σ` is not differentiable. -/
structure HasLocalConnectionForm
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (A : RoughForm I M (F →L[ℝ] F) 1) (u : Set M) : Prop where
  /-- The set lies in the domain of the trivialization. -/
  subset_baseSet : u ⊆ e.baseSet
  /-- The coordinate formula `D σ = ds + A s` at a point where `σ` is differentiable. -/
  apply_eq ⦃σ : Π x : M, V x⦄ ⦃x : M⦄ (hx : x ∈ u) (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    (e ⟨x, D σ x v⟩).2 =
      mvfderiv I (fun y ↦ (e ⟨y, σ y⟩).2) x v + A x ![v] (e ⟨x, σ x⟩).2

variable {e e' : Trivialization F (TotalSpace.proj : TotalSpace F V → M)}
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']
  {D D' : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {A A' : RoughForm I M (F →L[ℝ] F) 1} {u u' : Set M} {x : M}

namespace HasLocalConnectionForm

omit [MemTrivializationAtlas e] in
/-- A local connection form restricts to smaller sets. -/
theorem mono (h : e.HasLocalConnectionForm D A u) (hu : u' ⊆ u) :
    e.HasLocalConnectionForm D A u' :=
  ⟨hu.trans h.subset_baseSet, fun _ _ hx ↦ h.apply_eq (hu hx)⟩

omit [MemTrivializationAtlas e] in
/-- Only the values of the form on `u` matter. -/
theorem congr (h : e.HasLocalConnectionForm D A u) (hA : ∀ x ∈ u, A x = A' x) :
    e.HasLocalConnectionForm D A' u :=
  ⟨h.subset_baseSet, fun _ _ hx hσ v ↦ hA _ hx ▸ h.apply_eq hx hσ v⟩

variable [VectorBundle ℝ F V]

/-- An operation on sections with a local connection form satisfies the sum and Leibniz rules. -/
theorem isCovariantDerivativeOn [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle 1 F V I]
    (h : e.HasLocalConnectionForm D A u) : IsCovariantDerivativeOn F D u where
  add {σ σ' x} hσ hσ' hx := by
    have hxe := h.subset_baseSet hx
    ext v
    apply (e.equivAt x hxe).injective
    simp only [equivAt_apply]
    have hs := (e.mdifferentiableAt_section_iff I _ hxe).1 hσ
    have hs' := (e.mdifferentiableAt_section_iff I _ hxe).1 hσ'
    have hadd : (fun y ↦ (e ⟨y, (σ + σ') y⟩).2) =ᶠ[𝓝 x]
        fun y ↦ (e ⟨y, σ y⟩).2 + (e ⟨y, σ' y⟩).2 :=
      eventually_of_mem (e.open_baseSet.mem_nhds hxe) fun y hy ↦
        (e.linear ℝ hy).map_add _ _
    rw [h.apply_eq hx (mdifferentiableAt_add_section hσ hσ'), hadd.mvfderiv_eq, hadd.eq_of_nhds,
      mvfderiv_fun_add hs hs', _root_.add_apply, _root_.add_apply, (e.linear ℝ hxe).map_add,
      h.apply_eq hx hσ, h.apply_eq hx hσ', map_add]
    abel
  leibniz {σ g x} hσ hg hx := by
    have hxe := h.subset_baseSet hx
    ext v
    apply (e.equivAt x hxe).injective
    simp only [equivAt_apply]
    have hs := (e.mdifferentiableAt_section_iff I _ hxe).1 hσ
    have hsmul : (fun y ↦ (e ⟨y, (g • σ) y⟩).2) =ᶠ[𝓝 x] fun y ↦ g y • (e ⟨y, σ y⟩).2 :=
      eventually_of_mem (e.open_baseSet.mem_nhds hxe) fun y hy ↦
        (e.linear ℝ hy).map_smul _ _
    rw [h.apply_eq hx (MDifferentiableAt.smul_section hg hσ), hsmul.mvfderiv_eq, hsmul.eq_of_nhds,
      mvfderiv_fun_smul hg hs]
    simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, (e.linear ℝ hxe).map_add,
      (e.linear ℝ hxe).map_smul, h.apply_eq hx hσ, map_smul, smul_add]
    abel

/-- The connection form is read off from the sections with constant coordinates:
`A v w` is the coordinate vector of `D (e.symm · w) v`. -/
theorem apply_symm [ContMDiffVectorBundle 1 F V I] (h : e.HasLocalConnectionForm D A u)
    (hx : x ∈ u) (v : TangentSpace I x) (w : F) :
    (e ⟨x, D (fun y ↦ e.symm y w) x v⟩).2 = A x ![v] w := by
  have hxe := h.subset_baseSet hx
  have hw : (fun y ↦ (e ⟨y, e.symm y w⟩).2) =ᶠ[𝓝 x] fun _ ↦ w :=
    e.snd_apply_symm_eventuallyEq hxe _
  have hσ := Manifold.mdifferentiableAt_symm_of_mem_baseSet (I := I) w hxe
  rw [h.apply_eq hx hσ, hw.mvfderiv_eq, hw.eq_of_nhds, mvfderiv_const]
  simp

/-- **Uniqueness of the local connection form.** -/
theorem eqOn [ContMDiffVectorBundle 1 F V I] (h : e.HasLocalConnectionForm D A u)
    (h' : e.HasLocalConnectionForm D A' u) : ∀ x ∈ u, A x = A' x := by
  intro x hx
  ext m w
  have hm : m = ![m 0] := (FinVec.etaExpand_eq m).symm
  rw [hm, ← h.apply_symm hx, ← h'.apply_symm hx]

/-- **Change of trivialization.** If `g` is the coordinate change from `e` to `e'`, then the local
connection forms `A` in `e` and `A'` in `e'` are related by `A' = g A g⁻¹ - dg g⁻¹`. -/
theorem apply_eq_conj_sub [ContMDiffVectorBundle 1 F V I] (h : e.HasLocalConnectionForm D A u)
    (h' : e'.HasLocalConnectionForm D A' u) (hx : x ∈ u) (v : TangentSpace I x) :
    A' x ![v] =
      ((e.coordChangeL ℝ e' x : F →L[ℝ] F) ∘L A x ![v] -
        mvfderiv I (fun y ↦ (e.coordChangeL ℝ e' y : F →L[ℝ] F)) x v) ∘L
          ((e.coordChangeL ℝ e' x).symm : F →L[ℝ] F) := by
  have hxe := h.subset_baseSet hx
  have hxe' := h'.subset_baseSet hx
  suffices key : ∀ w, A' x ![v] (e.coordChangeL ℝ e' x w) =
      e.coordChangeL ℝ e' x (A x ![v] w) -
        mvfderiv I (fun y ↦ (e.coordChangeL ℝ e' y : F →L[ℝ] F)) x v w by
    ext w
    simpa using key ((e.coordChangeL ℝ e' x).symm w)
  intro w
  have hσ := Manifold.mdifferentiableAt_symm_of_mem_baseSet (I := I) w hxe
  have hw' : (fun y ↦ (e' ⟨y, e.symm y w⟩).2) =ᶠ[𝓝 x]
      fun y ↦ (e.coordChangeL ℝ e' y : F →L[ℝ] F) w :=
    eventually_of_mem ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hxe, hxe'⟩) fun y hy ↦
      (e.coordChangeL_apply e' hy w).symm
  have hg := mdifferentiableAt_coordChangeL (𝕜 := ℝ) (IB := I) hxe hxe'
  have hval : (e' ⟨x, D (fun y ↦ e.symm y w) x v⟩).2 = e.coordChangeL ℝ e' x (A x ![v] w) := by
    rw [← h.apply_symm hx]
    exact (e.coordChangeL_apply_snd ℝ e' (p := ⟨x, _⟩) hxe hxe').symm
  have hD := h'.apply_eq hx hσ v
  rw [hval, hw'.mvfderiv_eq, mvfderiv_clm_apply_const hg, hw'.eq_of_nhds] at hD
  rw [hD]
  simp

end HasLocalConnectionForm

variable [VectorBundle ℝ F V]

/-- The covariant derivative over the base set of the trivialization `e` with connection form `A`:
the coordinates of `D σ` are `ds + A s`, where `s` are those of `σ`. Outside the base set of `e`
its value is zero. -/
def covariantDerivativeOfConnectionForm
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (A : RoughForm I M (F →L[ℝ] F) 1) (σ : Π x : M, V x) (x : M) :
    TangentSpace I x →L[ℝ] V x :=
  (e.symmL ℝ x) ∘L (mvfderiv I (fun y ↦ (e ⟨y, σ y⟩).2) x +
    ContinuousLinearMap.apply ℝ F (e ⟨x, σ x⟩).2 ∘L A.evalL x)

/-- The value of `covariantDerivativeOfConnectionForm` on an arbitrary section: `ds + A s`, read
back through the trivialization. No differentiability of the section is needed. -/
@[simp]
theorem covariantDerivativeOfConnectionForm_apply (A : RoughForm I M (F →L[ℝ] F) 1)
    (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    e.covariantDerivativeOfConnectionForm A σ x v =
      e.symmL ℝ x (mvfderiv I (fun y ↦ (e ⟨y, σ y⟩).2) x v + A x ![v] (e ⟨x, σ x⟩).2) := by
  simp [covariantDerivativeOfConnectionForm]

/-- Every endomorphism-valued one-form is the connection form of a covariant derivative. -/
theorem hasLocalConnectionForm_covariantDerivativeOfConnectionForm
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (A : RoughForm I M (F →L[ℝ] F) 1) :
    e.HasLocalConnectionForm (e.covariantDerivativeOfConnectionForm A) A e.baseSet := by
  refine ⟨subset_rfl, fun σ x hx _ v ↦ ?_⟩
  rw [covariantDerivativeOfConnectionForm_apply, e.symmL_apply (R := ℝ) hx, e.apply_mk_symm hx]

/-- Outside the base set of `e` the value of `covariantDerivativeOfConnectionForm` is zero. -/
@[simp]
theorem covariantDerivativeOfConnectionForm_of_notMem (A : RoughForm I M (F →L[ℝ] F) 1)
    (σ : Π x : M, V x) (hx : x ∉ e.baseSet) :
    e.covariantDerivativeOfConnectionForm A σ x = 0 := by
  ext v
  rw [covariantDerivativeOfConnectionForm_apply, e.symmL_apply_of_notMem hx, _root_.zero_apply]

/-! ### Existence for finite-dimensional fibres -/

/-- **Existence of the local connection form.** If the fibre is finite-dimensional, then every
covariant derivative over a subset of the base set of a trivialization has a local connection form
there. -/
theorem _root_.IsCovariantDerivativeOn.exists_hasLocalConnectionForm
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]
    (hD : IsCovariantDerivativeOn F D u) (hu : u ⊆ e.baseSet) :
    ∃ A : RoughForm I M (F →L[ℝ] F) 1, e.HasLocalConnectionForm D A u := by
  -- The form is the difference from the derivative with zero form, read in the fibre coordinates.
  have h₀ := (e.hasLocalConnectionForm_covariantDerivativeOfConnectionForm (I := I) 0).mono hu
  let B (x : M) : F →L[ℝ] E →L[ℝ] F :=
    ContinuousLinearMap.postcomp E (e.continuousLinearMapAt ℝ x) ∘L
      hD.difference h₀.isCovariantDerivativeOn x ∘L e.symmL ℝ x
  let A : RoughForm I M (F →L[ℝ] F) 1 := fun x ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ E (F →L[ℝ] F) (0 : Fin 1) (B x).flip
  have hA (x : M) (v : TangentSpace I x) (s : F) : A x ![v] s = B x s v := by
    -- `simp` computes the value on `w : E`. The tangent vector `v` has type `E` only after
    -- unfolding `TangentSpace I x`, which `simp` does not do, so the last step is `exact`.
    have h (w : E) : ContinuousAlternatingMap.ofSubsingleton ℝ E (F →L[ℝ] F) (0 : Fin 1)
        (B x).flip ![w] s = B x s w := by simp
    exact h v
  refine ⟨A, hu, fun σ x hx hσ v ↦ ?_⟩
  have hxe := hu hx
  have hs : e.symmL ℝ x (e ⟨x, σ x⟩).2 = σ x := by
    rw [e.symmL_apply (R := ℝ) hxe, e.symm_apply_apply_mk hxe]
  have hB : B x (e ⟨x, σ x⟩).2 v =
      (e ⟨x, D σ x v - e.covariantDerivativeOfConnectionForm 0 σ x v⟩).2 := by
    -- Unfold the composition defining `B`, whose tangent argument is typed in the model space `E`.
    change e.continuousLinearMapAt ℝ x
      (hD.difference h₀.isCovariantDerivativeOn x (e.symmL ℝ x (e ⟨x, σ x⟩).2) v) = _
    rw [hs, IsCovariantDerivativeOn.difference_apply hD h₀.isCovariantDerivativeOn hx hσ,
      e.continuousLinearMapAt_apply_of_mem ℝ hxe, _root_.sub_apply]
  rw [hA, hB, (e.linear ℝ hxe).map_sub, h₀.apply_eq hx hσ]
  simp

end Bundle.Trivialization
