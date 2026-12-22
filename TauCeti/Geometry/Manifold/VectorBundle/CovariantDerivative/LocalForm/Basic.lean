/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# The connection form of a covariant derivative in a trivialization

In a trivialization `e` of a vector bundle with fibre `F`, a covariant derivative has the form
`D = d + A`, where `A` is a one-form with values in the continuous endomorphisms of `F`. The base
and the fibre may be infinite-dimensional. When `F` is infinite-dimensional, the sum and Leibniz
rules alone do not force this shape: if `T` is a discontinuous linear endomorphism of `F` and `l` a
nonzero covector field, then `s ↦ ds + l ⊗ T s` satisfies both rules. So the shape is stated as a
predicate; for finite-dimensional `F` it is a theorem.

## Main definitions and results

* `TauCeti.HasLocalConnectionForm`: the operation `D` is `d + A` on a set `u` in `e`.
* `TauCeti.HasLocalConnectionForm.isCovariantDerivativeOn`: then `D` is a covariant derivative.
* `TauCeti.HasLocalConnectionForm.eqOn`: the form `A` is unique on `u`.
* `TauCeti.HasLocalConnectionForm.apply_eq_conj_sub`: the change of trivialization
  `A' = g A g⁻¹ - dg g⁻¹`.
* `TauCeti.ofLocalConnectionForm`: the covariant derivative `d + A` of a given one-form.
* `IsCovariantDerivativeOn.exists_hasLocalConnectionForm`: existence of `A` for finite-dimensional
  fibres.
-/

public section

open Bundle Filter FiberBundle Module Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

namespace TauCeti

/-- The operation `D` on sections has **local connection form** `A` on `u` in the trivialization
`e`: on `u`, which lies in the base set of `e`, the coordinates of `D σ` are `ds + A s`, where `s`
are the coordinates of the section `σ`. -/
structure HasLocalConnectionForm
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (A : RoughForm I M (F →L[ℝ] F) 1) (u : Set M) : Prop where
  /-- The set lies in the domain of the trivialization. -/
  subset_baseSet : u ⊆ e.baseSet
  /-- The coordinate formula `D σ = ds + A s`. -/
  apply_eq ⦃σ : Π x : M, V x⦄ ⦃x : M⦄ (hx : x ∈ u) (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    (e ⟨x, D σ x v⟩).2 =
      mvfderiv I (fun y ↦ (e ⟨y, σ y⟩).2) x v + A x ![v] (e ⟨x, σ x⟩).2

variable {e e' : Trivialization F (TotalSpace.proj : TotalSpace F V → M)}
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']
  {D D' : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {A A' : RoughForm I M (F →L[ℝ] F) 1} {u u' : Set M} {x : M}

section Coordinates

variable [VectorBundle ℝ F V]

/-- Two fibre vectors with the same coordinates in a trivialization are equal. -/
private theorem eq_of_trivialization_snd_eq (hx : x ∈ e.baseSet) {v w : V x}
    (h : (e ⟨x, v⟩).2 = (e ⟨x, w⟩).2) : v = w :=
  (e.continuousLinearEquivAt ℝ x hx).injective (by simpa using h)

omit [NormedSpace ℝ F] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [MemTrivializationAtlas e] [VectorBundle ℝ F V] in
/-- The section with constant coordinates `w` has coordinates `w` near a point of the base set. -/
private theorem eventually_snd_symm_eq (hx : x ∈ e.baseSet) (w : F) :
    (fun y ↦ (e ⟨y, e.symm y w⟩).2) =ᶠ[𝓝 x] fun _ ↦ w :=
  eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ by simp [e.apply_mk_symm hy]

end Coordinates

namespace HasLocalConnectionForm

omit [MemTrivializationAtlas e] in
/-- A local connection form restricts to smaller sets. -/
theorem mono (h : HasLocalConnectionForm e D A u) (hu : u' ⊆ u) :
    HasLocalConnectionForm e D A u' :=
  ⟨hu.trans h.subset_baseSet, fun _ _ hx ↦ h.apply_eq (hu hx)⟩

omit [MemTrivializationAtlas e] in
/-- Only the values of the form on `u` matter. -/
theorem congr (h : HasLocalConnectionForm e D A u) (hA : ∀ x ∈ u, A x = A' x) :
    HasLocalConnectionForm e D A' u :=
  ⟨h.subset_baseSet, fun _ _ hx hσ v ↦ hA _ hx ▸ h.apply_eq hx hσ v⟩

variable [VectorBundle ℝ F V]

/-- An operation on sections with a local connection form satisfies the sum and Leibniz rules. -/
theorem isCovariantDerivativeOn [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle 1 F V I]
    (h : HasLocalConnectionForm e D A u) : IsCovariantDerivativeOn F D u where
  add {σ σ' x} hσ hσ' hx := by
    have hxe := h.subset_baseSet hx
    ext v
    refine eq_of_trivialization_snd_eq hxe ?_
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
    refine eq_of_trivialization_snd_eq hxe ?_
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
theorem apply_symm [ContMDiffVectorBundle 1 F V I] (h : HasLocalConnectionForm e D A u)
    (hx : x ∈ u) (v : TangentSpace I x) (w : F) :
    (e ⟨x, D (fun y ↦ e.symm y w) x v⟩).2 = A x ![v] w := by
  have hxe := h.subset_baseSet hx
  have hw := eventually_snd_symm_eq (V := V) hxe w
  have hσ : MDiffAt (T% (fun y ↦ e.symm y w)) x :=
    (e.mdifferentiableAt_section_iff I _ hxe).2 (mdifferentiableAt_const.congr_of_eventuallyEq hw)
  rw [h.apply_eq hx hσ, hw.mvfderiv_eq, hw.eq_of_nhds, mvfderiv_const]
  simp

/-- **Uniqueness of the local connection form.** -/
theorem eqOn [ContMDiffVectorBundle 1 F V I] (h : HasLocalConnectionForm e D A u)
    (h' : HasLocalConnectionForm e D A' u) : ∀ x ∈ u, A x = A' x := by
  intro x hx
  ext m w
  have hm : m = ![m 0] := by ext i; fin_cases i; rfl
  rw [hm, ← h.apply_symm hx, ← h'.apply_symm hx]

/-- **Change of trivialization.** If `g` is the coordinate change from `e` to `e'`, then the local
connection forms `A` in `e` and `A'` in `e'` are related by `A' = g A g⁻¹ - dg g⁻¹`. -/
theorem apply_eq_conj_sub [ContMDiffVectorBundle 1 F V I] (h : HasLocalConnectionForm e D A u)
    (h' : HasLocalConnectionForm e' D A' u) (hx : x ∈ u) (v : TangentSpace I x) :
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
  have hw := eventually_snd_symm_eq (V := V) hxe w
  have hσ : MDiffAt (T% (fun y ↦ e.symm y w)) x :=
    (e.mdifferentiableAt_section_iff I _ hxe).2 (mdifferentiableAt_const.congr_of_eventuallyEq hw)
  have hw' : (fun y ↦ (e' ⟨y, e.symm y w⟩).2) =ᶠ[𝓝 x]
      fun y ↦ (e.coordChangeL ℝ e' y : F →L[ℝ] F) w :=
    eventually_of_mem ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hxe, hxe'⟩) fun y hy ↦
      (e.coordChangeL_apply e' hy w).symm
  have hg := mdifferentiableAt_coordChangeL (𝕜 := ℝ) (IB := I) hxe hxe'
  have hval : (e' ⟨x, D (fun y ↦ e.symm y w) x v⟩).2 = e.coordChangeL ℝ e' x (A x ![v] w) := by
    rw [e.coordChangeL_apply e' ⟨hxe, hxe'⟩, ← h.apply_symm hx, e.symm_apply_apply_mk hxe]
  have hD := h'.apply_eq hx hσ v
  rw [hval, hw'.mvfderiv_eq, mvfderiv_clm_apply_const hg, hw'.eq_of_nhds] at hD
  rw [hD]
  simp

end HasLocalConnectionForm

variable [VectorBundle ℝ F V]

/-- The covariant derivative over the base set of the trivialization `e` with connection form `A`:
the coordinates of `D σ` are `ds + A s`, where `s` are those of `σ`. Outside the base set of `e`
its value is zero. -/
def ofLocalConnectionForm (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (A : RoughForm I M (F →L[ℝ] F) 1) (σ : Π x : M, V x) (x : M) :
    TangentSpace I x →L[ℝ] V x :=
  letI Γ : TangentSpace I x →L[ℝ] F :=
    ((ContinuousAlternatingMap.ofSubsingleton ℝ E (F →L[ℝ] F) (0 : Fin 1)).symm (A x)).flip
      (e ⟨x, σ x⟩).2
  (e.symmL ℝ x) ∘L (mvfderiv I (fun y ↦ (e ⟨y, σ y⟩).2) x + Γ)

/-- Every endomorphism-valued one-form is the connection form of a covariant derivative. -/
theorem hasLocalConnectionForm_ofLocalConnectionForm
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (A : RoughForm I M (F →L[ℝ] F) 1) :
    HasLocalConnectionForm e (ofLocalConnectionForm e A) A e.baseSet := by
  refine ⟨subset_rfl, fun σ x hx _ v ↦ ?_⟩
  have hv : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
  rw [ofLocalConnectionForm, ContinuousLinearMap.comp_apply, e.symmL_apply (R := ℝ) hx,
    e.apply_mk_symm hx, ← hv]
  -- `ofSubsingleton.symm` evaluates the form on the constant tuple.
  rfl

/-- Outside the base set of `e` the value of `ofLocalConnectionForm` is zero. -/
theorem ofLocalConnectionForm_of_notMem (A : RoughForm I M (F →L[ℝ] F) 1) (σ : Π x : M, V x)
    (hx : x ∉ e.baseSet) : ofLocalConnectionForm e A σ x = 0 := by
  ext v
  rw [ofLocalConnectionForm, ContinuousLinearMap.comp_apply, e.symmL_apply_of_notMem hx,
    _root_.zero_apply]

/-! ### Existence for finite-dimensional fibres -/

/-- **Existence of the local connection form.** If the fibre is finite-dimensional, then every
covariant derivative over the base set of a trivialization has a local connection form there. -/
theorem _root_.IsCovariantDerivativeOn.exists_hasLocalConnectionForm
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]
    (hD : IsCovariantDerivativeOn F D e.baseSet) :
    ∃ A : RoughForm I M (F →L[ℝ] F) 1, HasLocalConnectionForm e D A e.baseSet := by
  let eT (x : M) := trivializationAt E (TangentSpace I : M → Type _) x
  let Γ (x : M) : E →L[ℝ] F →L[ℝ] F :=
    (Manifold.bundleChristoffelMap (finBasis ℝ F) (eT x) hD x).flip ∘L
      ((eT x).continuousLinearMapAt ℝ x : E →L[ℝ] E)
  refine ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E (F →L[ℝ] F) (0 : Fin 1) (Γ x),
    subset_rfl, fun σ x hx hσ v ↦ ?_⟩
  have hxT : x ∈ (eT x).baseSet := mem_baseSet_trivializationAt' x
  have hs := (e.mdifferentiableAt_section_iff I _ hx).1 hσ
  have hev : ∀ᶠ y in 𝓝 x, σ y = e.symm y (e ⟨y, σ y⟩).2 :=
    eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ (e.symm_apply_apply_mk hy _).symm
  have hσ' : MDiffAt (T% (fun y ↦ e.symm y (e ⟨y, σ y⟩).2)) x :=
    hσ.congr_of_eventuallyEq (hev.mono fun y hy ↦ by simp [← hy])
  have hv : (eT x).symm x ((eT x).continuousLinearMapAt ℝ x v) = v := by
    rw [← (eT x).symmL_apply (R := ℝ) hxT, (eT x).symmL_continuousLinearMapAt hxT]
  have key := Manifold.covariantDerivative_symm_comp_apply_symm_bundle (finBasis ℝ F) (eT x) hD hx
    hxT hs ((eT x).continuousLinearMapAt ℝ x v)
  rw [hv, ← hD.congr_of_eventuallyEq hσ hσ' (e.open_baseSet.mem_nhds hx) hev] at key
  rw [key, e.apply_mk_symm hx]
  -- The chosen form evaluates to the Christoffel map by the definition of `ofSubsingleton`.
  rfl

end TauCeti
