/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Fibrewise bilinear pairings of sections

Let `E` and `E'` be complex vector bundles over a real manifold `M`, and let
`β x : E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ` be a complex-bilinear pairing of their fibres, smooth in the sense
that `x ↦ β x (s x) (s' x)` is a smooth complex-valued function for all smooth sections `s` of `E`
and `s'` of `E'`. A typical example is the evaluation pairing of a bundle with its dual. Such
pairings are how transposes of operators between bundles are defined: `Q : Γ(F') → Γ(E')` is a
transpose of `P : Γ(E) → Γ(F)`, for pairings `βE` of `E` with `E'` and `βF` of `F` with `F'`, when
`∫ βF (P u) v = ∫ βE u (Q v)`.

This file records four facts about such pairings.

* Pairing with a fixed smooth section `s'` of `E'` is a complex-linear map
  `TauCeti.sectionPairing β hβ s'` from the smooth sections of `E` to the smooth complex-valued
  functions, `s ↦ (x ↦ β x (s x) (s' x))`, linear over the smooth functions
  (`TauCeti.sectionPairing_smul_function`). The pairing of two sections has compact support as
  soon as one of them does (`TauCeti.hasCompactSupport_pairing`,
  `TauCeti.hasCompactSupport_sectionPairing`).
* If the pairing is nondegenerate, in the sense that `β x` is a bijection of `E x` onto the
  algebraic dual of `E' x` at every `x`, then every smooth field of functionals on `E'` is
  represented by a smooth section of `E`: if `x ↦ φ x (s' x)` is smooth for every smooth section
  `s'`, there is a smooth section `s` of `E` with `β x (s x) = φ x` for every `x`
  (`TauCeti.exists_section_forall_pairing_eq`). Near a point the coordinates of `s` in a
  trivialization solve a linear system whose matrix is that of `β` in trivializations of `E` and
  `E'`; this matrix is injective and depends smoothly on the point, so the solution is smooth
  (`ContMDiffAt.of_clm_apply`). In particular every cut-off frame coefficient of the sections of
  `E'` is the pairing with one smooth section of `E`
  (`TauCeti.exists_section_forall_cutoffFrameCoeff_eq`).
* A nondegenerate pairing has dual frames over every compact set `K`: there are finitely many
  smooth sections `r k` of `E` and `e k` of `E'` such that, at every `x ∈ K`, every `y' ∈ E' x` and
  every `y ∈ E x` expand as `y' = ∑ₖ β x (r k x) y' • e k x` and `y = ∑ₖ β x y (e k x) • r k x`
  (`IsCompact.exists_sum_pairing_smul_eq`).
* The real part `(v, w) ↦ Re β(w, v)` of the pairing is, at each point, a continuous real bilinear
  form pairing `E'` with `E` (`TauCeti.rePairingCLM`), and these forms make up a smooth field of
  bilinear forms (`TauCeti.contMDiff_rePairingCLM`): a section of the bundle of bilinear forms is
  smooth as soon as it pairs smooth sections to smooth functions
  (`TauCeti.Manifold.contMDiff_hom_iff`). This is how a section of `E'` is read as a real
  dual-density test of `E` (`TauCeti.BundleTest.pairingDensityCLM`).
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-! ### Matrices of pairings of model spaces -/

section Matrix

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']

/-- The pairing of `V` with `V'` with a given matrix in the bases `Module.finBasis`. -/
private def bilinOfMatrix (c : Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V') → ℂ) :
    V →L[ℂ] (V' →L[ℂ] ℂ) :=
  ∑ k, ∑ a, c k a • ((Module.finBasis ℂ V).coord k).toContinuousLinearMap.smulRight
    ((Module.finBasis ℂ V').coord a).toContinuousLinearMap

private theorem bilinOfMatrix_apply (c : Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V') → ℂ)
    (v : V) (w : V') :
    bilinOfMatrix c v w = ∑ k, ∑ a, c k a *
      ((Module.finBasis ℂ V).repr v k * (Module.finBasis ℂ V').repr w a) := by
  simp [bilinOfMatrix]

private theorem contDiff_bilinOfMatrix : ContDiff ℝ ∞ (bilinOfMatrix (V := V) (V' := V')) :=
  ContDiff.sum fun k _ ↦ ContDiff.sum fun a _ ↦
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) _).contDiff.comp
      (contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) k a)

/-- The functional on `V'` with given coordinates in the basis `Module.finBasis`. -/
private def dualOfVector (d : Fin (Module.finrank ℂ V') → ℂ) : V' →L[ℂ] ℂ :=
  ∑ a, d a • ((Module.finBasis ℂ V').coord a).toContinuousLinearMap

private theorem dualOfVector_apply (d : Fin (Module.finrank ℂ V') → ℂ) (w : V') :
    dualOfVector d w = ∑ a, d a * (Module.finBasis ℂ V').repr w a := by
  simp [dualOfVector]

private theorem contDiff_dualOfVector : ContDiff ℝ ∞ (dualOfVector (V' := V')) :=
  ContDiff.sum fun a _ ↦
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) _).contDiff.comp
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ ↦ ℂ) a)

/-- If the matrices `c x` of a family of pairings of `V` with `V'` are smooth at `x₀` and injective
near `x₀`, then the solution `u x` of `c x (u x) = d x` is smooth at `x₀` for smooth `d`
(`ContMDiffAt.of_clm_apply`). -/
private theorem contMDiffAt_of_bilinOfMatrix_apply_eq {x₀ : M}
    {c : M → Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V') → ℂ}
    {d : M → Fin (Module.finrank ℂ V') → ℂ}
    (hc : ∀ k a, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x ↦ c x k a) x₀)
    (hd : ∀ a, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x ↦ d x a) x₀) {u : M → V}
    (hu : ∀ᶠ x in 𝓝 x₀, Function.Injective (bilinOfMatrix (c x)) ∧
      bilinOfMatrix (c x) (u x) = dualOfVector (d x)) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ u x₀ :=
  ContMDiffAt.of_clm_apply
    ((contDiff_dualOfVector.contDiffAt.comp_contMDiffAt (f := d)
      (contMDiffAt_pi_module_iff.2 hd)).congr_of_eventuallyEq (hu.mono fun _ hx ↦ hx.2))
    (contDiff_bilinOfMatrix.contDiffAt.comp_contMDiffAt (f := c)
      (contMDiffAt_pi_module_iff.2 fun k ↦ contMDiffAt_pi_module_iff.2 fun a ↦ hc k a))
    (.of_injective_of_finiteDimensional hu.self_of_nhds.1)

end Matrix

open Bundle Set

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle V' E']

/-- The function `x ↦ β x (s x) (s' x)` as a smooth complex-valued function. -/
private def sectionPairingFun (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    (hβ : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
    (s' : Cₛ^∞⟮I; V', E'⟯) (s : Cₛ^∞⟮I; V, E⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ β x (s x) (s' x), hβ s s'⟩

private theorem sectionPairingFun_apply (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    (hβ : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
    (s' : Cₛ^∞⟮I; V', E'⟯) (s : Cₛ^∞⟮I; V, E⟯) (x : M) :
    sectionPairingFun β hβ s' s x = β x (s x) (s' x) :=
  (rfl)

variable [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I]

/-- The **pairing with a section** `s'` of `E'`: for a fibrewise complex-bilinear pairing `β` of
`E` with `E'` that is smooth on smooth sections, the complex-linear map sending a smooth section
`s` of `E` to the smooth function `x ↦ β x (s x) (s' x)`. -/
def sectionPairing (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    (hβ : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
    (s' : Cₛ^∞⟮I; V', E'⟯) : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := sectionPairingFun β hβ s'
  map_add' s r := by
    ext x
    simp [sectionPairingFun_apply]
  map_smul' c s := by
    ext x
    simp [sectionPairingFun_apply, ContMDiffMap.complex_smul_apply]

variable {β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
  {hβ : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x)}

omit [ContMDiffVectorBundle ∞ V E I] in
@[simp]
theorem sectionPairing_apply (s' : Cₛ^∞⟮I; V', E'⟯) (s : Cₛ^∞⟮I; V, E⟯) (x : M) :
    sectionPairing β hβ s' s x = β x (s x) (s' x) :=
  (rfl)


omit [ContMDiffVectorBundle ∞ V E I] in
/-- Pairing with a section is linear over the smooth complex-valued functions:
`β (f s) s' = f β s s'`. -/
theorem sectionPairing_smul_function (s' : Cₛ^∞⟮I; V', E'⟯) (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (s : Cₛ^∞⟮I; V, E⟯) : sectionPairing β hβ s' (f • s) = f * sectionPairing β hβ s' s := by
  ext x
  simp [ContMDiffSection.smul_apply_of_normedAlgebra]

omit [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I] in
/-- The pairing `x ↦ β x (s x) (s' x)` of two sections, one of which has compact support, has
compact support. -/
theorem hasCompactSupport_pairing {s : Cₛ^∞⟮I; V, E⟯} {s' : Cₛ^∞⟮I; V', E'⟯}
    (h : IsCompact s.tsupport ∨ IsCompact s'.tsupport) :
    HasCompactSupport fun x ↦ β x (s x) (s' x) := by
  rcases h with h | h
  · exact .intro' h s.isClosed_tsupport fun x hx ↦ by simp [s.eq_zero_of_notMem_tsupport hx]
  · exact .intro' h s'.isClosed_tsupport fun x hx ↦ by simp [s'.eq_zero_of_notMem_tsupport hx]

omit [ContMDiffVectorBundle ∞ V E I] in
/-- The pairing `sectionPairing β hβ s' s` of two sections, one of which has compact support, has
compact support. -/
theorem hasCompactSupport_sectionPairing {s : Cₛ^∞⟮I; V, E⟯} {s' : Cₛ^∞⟮I; V', E'⟯}
    (h : IsCompact s.tsupport ∨ IsCompact s'.tsupport) :
    HasCompactSupport (sectionPairing β hβ s' s) :=
  hasCompactSupport_pairing h

/-! ### Representing smooth fields of functionals -/

section Represent

variable [FiniteDimensional ℝ EM] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ V'] [∀ x, Module ℝ (E' x)] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' I]

variable (hβ) in
include hβ in
/-- A field `s` of vectors of `E` whose pairings `β x (s x)` form a smooth field `φ` of functionals
on `E'` is a smooth section near every point. Near `x₀`, in trivializations `t` of `E` and `t'` of
`E'`, the coordinates of `s x` solve `B x (t s x) = Λ x`, where `B x` is the matrix of `β x` and
`Λ x` that of `φ x`; both are smooth since their entries are pairings of cut-off frame sections. -/
private theorem contMDiffAt_of_forall_apply_eq (hβb : ∀ x, Function.Bijective (β x))
    {φ : ∀ x, E' x →ₗ[ℂ] ℂ}
    (hφ : ∀ s' : Cₛ^∞⟮I; V', E'⟯, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ φ x (s' x))
    {s : ∀ x, E x} (hs : ∀ x, β x (s x) = φ x) (x₀ : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, V)) ∞ (fun x ↦ TotalSpace.mk' V x (s x)) x₀ := by
  set t := trivializationAt V E x₀
  set t' := trivializationAt V' E' x₀
  have hx₀ : x₀ ∈ t.baseSet ∩ t'.baseSet :=
    ⟨FiberBundle.mem_baseSet_trivializationAt V E x₀,
      FiberBundle.mem_baseSet_trivializationAt V' E' x₀⟩
  obtain ⟨ρ, hρ, hρ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I) (n := ∞)
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhds hx₀)
  have hmem {x : M} (hx : ρ x = 1) : x ∈ t.baseSet ∩ t'.baseSet :=
    hρ (subset_tsupport _ (by simp [hx]))
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ V'
  set f := fun k ↦ t.cutoffFrameSection ρ (hρ.trans inter_subset_left) (b k)
  set g := fun a ↦ t'.cutoffFrameSection ρ (hρ.trans inter_subset_right) (b' a)
  -- Where `ρ = 1`, the pairing read in the trivializations is the matrix of pairings of the
  -- frame sections `f k` and `g a`.
  have hBx {x : M} (hx : ρ x = 1) (v : V) (w : V') :
      β x (t.symmL ℂ x v) (t'.symmL ℂ x w) =
        ∑ k, ∑ a, β x (f k x) (g a x) * (b.repr v k * b'.repr w a) := by
    conv_lhs => rw [← b.sum_repr v, ← b'.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    simp only [f, g, Trivialization.cutoffFrameSection_apply, hx, one_smul,
      t.symmL_apply (R := ℂ) (hmem hx).1, t'.symmL_apply (R := ℂ) (hmem hx).2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hΛx {x : M} (hx : ρ x = 1) (w : V') :
      φ x (t'.symmL ℂ x w) = ∑ a, φ x (g a x) * b'.repr w a := by
    conv_lhs => rw [← b'.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [g, Trivialization.cutoffFrameSection_apply, hx, one_smul,
      t'.symmL_apply (R := ℂ) (hmem hx).2]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [contMDiffAt_section_iff]
  refine contMDiffAt_of_bilinOfMatrix_apply_eq (c := fun x k a ↦ β x (f k x) (g a x))
    (d := fun x a ↦ φ x (g a x)) (fun k a ↦ hβ (f k) (g a) x₀) (fun a ↦ hφ (g a) x₀) ?_
  filter_upwards [hρ1] with x hx
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, ContinuousLinearMap.ext fun w ↦ ?_⟩
  · -- `v` pairs to zero with every frame vector of `E'`, so `t⁻¹ₓ v` pairs to zero with `E' x`.
    have h0 : β x (t.symmL ℂ x v) = 0 := by
      refine LinearMap.ext fun y ↦ ?_
      rw [← t'.symmL_continuousLinearMapAt (R := ℂ) (hmem hx).2 y, hBx hx, ← bilinOfMatrix_apply,
        hv, zero_apply, LinearMap.zero_apply]
    rw [← map_zero (β x), (hβb x).injective.eq_iff] at h0
    rw [← t.continuousLinearMapAt_symmL (R := ℂ) (hmem hx).1 v, h0, map_zero]
  · rw [bilinOfMatrix_apply, dualOfVector_apply, ← hBx hx, ← hΛx hx,
      ← t.continuousLinearMapAt_apply_of_mem ℂ (hmem hx).1,
      t.symmL_continuousLinearMapAt (R := ℂ) (hmem hx).1, hs]

variable (hβ) in
include hβ in
/-- **Representing smooth fields of functionals by sections.** Let `β` be a fibrewise
complex-bilinear pairing of `E` with `E'`, smooth on smooth sections, and nondegenerate in the
sense that every `β x` is a bijection of `E x` onto the functionals on `E' x`. If `φ` is a field of
functionals on the fibres of `E'` that is smooth on smooth sections, then there is a smooth section
`s` of `E` representing it: `β x (s x) = φ x` for every `x`. -/
theorem exists_section_forall_pairing_eq (hβb : ∀ x, Function.Bijective (β x))
    (φ : ∀ x, E' x →ₗ[ℂ] ℂ)
    (hφ : ∀ s' : Cₛ^∞⟮I; V', E'⟯, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ φ x (s' x)) :
    ∃ s : Cₛ^∞⟮I; V, E⟯, ∀ x, β x (s x) = φ x := by
  have hs (x : M) : β x ((Equiv.ofBijective _ (hβb x)).symm (φ x)) = φ x :=
    (Equiv.ofBijective _ (hβb x)).apply_symm_apply (φ x)
  exact ⟨⟨_, fun x₀ ↦ contMDiffAt_of_forall_apply_eq hβ hβb hφ hs x₀⟩, hs⟩

variable (hβ) in
include hβ in
/-- **Cut-off frame coefficients are pairings with sections.** For a nondegenerate pairing `β` of
`E` with `E'`, smooth on smooth sections, every cut-off frame coefficient `x ↦ ρ(x) ℓ(tₓ (h x))` of
the sections `h` of `E'` (`Bundle.Trivialization.cutoffFrameCoeff`) is the pairing
`x ↦ β x (r x) (h x)` with one smooth section `r` of `E`, the same for every `h`. -/
theorem exists_section_forall_cutoffFrameCoeff_eq (hβb : ∀ x, Function.Bijective (β x))
    (t : Trivialization V' (π V' E')) [MemTrivializationAtlas t] (ρ : C^∞⟮I, M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V' →L[ℂ] ℂ) :
    ∃ r : Cₛ^∞⟮I; V, E⟯, ∀ (h : Cₛ^∞⟮I; V', E'⟯) (x : M),
      t.cutoffFrameCoeff ρ hρ ℓ h x = β x (r x) (h x) := by
  have hφ (h : Cₛ^∞⟮I; V', E'⟯) (x : M) : t.cutoffFrameCoeff ρ hρ ℓ h x =
      ((ρ x : ℂ) • ℓ.comp (t.continuousLinearMapAt ℂ x) : E' x →L[ℂ] ℂ) (h x) := by
    simp [Trivialization.cutoffFrameCoeff_apply, Complex.real_smul]
  obtain ⟨r, hr⟩ := exists_section_forall_pairing_eq hβ hβb
    (fun x ↦ ((ρ x : ℂ) • ℓ.comp (t.continuousLinearMapAt ℂ x) : E' x →L[ℂ] ℂ))
    fun s' ↦ (t.cutoffFrameCoeff ρ hρ ℓ s').contMDiff.congr fun x ↦ (hφ s' x).symm
  exact ⟨r, fun h x ↦ by rw [hr, hφ, ContinuousLinearMap.coe_coe]⟩

variable (hβ) in
include hβ in
/-- **Dual frames of a nondegenerate pairing over a compact set.** Let `β` be a fibrewise
complex-bilinear pairing of `E` with `E'`, smooth on smooth sections, with every `β x` a bijection
of `E x` onto the functionals on `E' x`. Over a compact set `K` there are finitely many smooth
sections `r k` of `E` and `e k` of `E'` such that, at every `x ∈ K`, every `y' ∈ E' x` and every
`y ∈ E x` expand as

`y' = ∑ₖ β x (r k x) y' • e k x` and `y = ∑ₖ β x y (e k x) • r k x`. -/
theorem _root_.IsCompact.exists_sum_pairing_smul_eq (hβb : ∀ x, Function.Bijective (β x))
    {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (r : Fin N → Cₛ^∞⟮I; V, E⟯) (e : Fin N → Cₛ^∞⟮I; V', E'⟯),
      (∀ x ∈ K, ∀ y' : E' x, ∑ k, β x (r k x) y' • e k x = y') ∧
        ∀ x ∈ K, ∀ y : E x, ∑ k, β x y (e k x) • r k x = y := by
  -- A cut-off frame expansion of the sections of `E'` over `K`, whose coefficients are pairings
  -- with sections `r i j` of `E`.
  set b := Module.finBasis ℂ V'
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hsum⟩ :=
    hK.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply (I := I) (F := E') b
  choose r hr using fun i j ↦ exists_section_forall_cutoffFrameCoeff_eq hβ hβb
    (trivializationAt V' E' (c i)) (ρ i) (hρ i) (b.coord j).toContinuousLinearMap
  set e : ι × Fin (Module.finrank ℂ V') → Cₛ^∞⟮I; V', E'⟯ := fun p ↦
    (trivializationAt V' E' (c p.1)).cutoffFrameSection (ψ p.1) (hψ p.1) (b p.2)
  have h₁ (x : M) (hx : x ∈ K) (y' : E' x) : ∑ p, β x (r p.1 p.2 x) y' • e p x = y' := by
    obtain ⟨h, rfl, -, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
      (I := I) (F := V') (n := ∞) x y' Filter.univ_mem
    conv_rhs => rw [← hsum h x hx]
    simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra, hr, Fintype.sum_prod_type, e]
  set eqv := Fintype.equivFin (ι × Fin (Module.finrank ℂ V'))
  refine ⟨_, fun k ↦ r (eqv.symm k).1 (eqv.symm k).2, fun k ↦ e (eqv.symm k), fun x hx y' ↦ ?_,
    fun x hx y ↦ ?_⟩
  · rw [eqv.symm.sum_comp fun p ↦ β x (r p.1 p.2 x) y' • e p x]
    exact h₁ x hx y'
  · -- Both sides have the same pairing with every `y' ∈ E' x`, by the first expansion.
    rw [eqv.symm.sum_comp fun p ↦ β x y (e p x) • r p.1 p.2 x]
    refine (hβb x).injective (LinearMap.ext fun y' ↦ ?_)
    conv_rhs => rw [← h₁ x hx y']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

end Represent

/-! ### The real part of a pairing -/

section RePairing

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiniteDimensional ℂ V]
  [∀ x, Module ℝ (E' x)] [∀ x, IsScalarTower ℝ ℂ (E' x)]
  [∀ x, IsTopologicalAddGroup (E' x)] [∀ x, ContinuousSMul ℝ (E' x)] [VectorBundle ℝ V' E']
  [FiniteDimensional ℂ V']

/-- The linear map underlying `TauCeti.rePairingCLM`. -/
private def rePairingLinearMap (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ) (x : M) :
    E' x →ₗ[ℝ] E x →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ V := .complexToReal V
  have := VectorBundle.finiteDimensional ℝ V E x
  have := FiberBundle.t2Space V E x
  { toFun v := LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ ((β x).flip v).restrictScalars ℝ)
    map_add' v w := ContinuousLinearMap.ext fun u ↦ by simp
    map_smul' c v := ContinuousLinearMap.ext fun u ↦ by
      simp [← algebraMap_smul ℂ c v, Algebra.algebraMap_eq_smul_one] }

/-- **The real part of a pairing.** A complex-bilinear pairing `β` of `E` with `E'` gives, at each
point, the continuous real bilinear form `(v, w) ↦ Re β(w, v)` pairing `E'` with `E`. Its
continuity comes from the finite dimension of the fibres. The model fibres `V` of `E` and `V'` of
`E'` are not determined by the arguments; when the expected type does not fix them, supply them as
named arguments `(V := V) (V' := V')`. -/
def rePairingCLM (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ) (x : M) : E' x →L[ℝ] E x →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ V' := .complexToReal V'
  have := VectorBundle.finiteDimensional ℝ V' E' x
  have := FiberBundle.t2Space V' E' x
  LinearMap.toContinuousLinearMap (rePairingLinearMap (V := V) β x)

omit [VectorBundle ℂ V E] in
@[simp]
theorem rePairingCLM_apply_apply (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ) (x : M) (v : E' x)
    (w : E x) : rePairingCLM (V := V) (V' := V') β x v w = (β x w v).re := by
  simp [rePairingCLM, rePairingLinearMap]

variable [FiniteDimensional ℝ EM] [T2Space M] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ V' E' I]

omit [VectorBundle ℂ V E] in
variable (hβ) in
include hβ in
/-- The real part of a pairing smooth on smooth sections is a smooth field of bilinear forms. -/
theorem contMDiff_rePairingCLM :
    ContMDiff I (I.prod 𝓘(ℝ, V' →L[ℝ] V →L[ℝ] ℝ)) ∞ fun x ↦
      TotalSpace.mk' (V' →L[ℝ] V →L[ℝ] ℝ) (E := fun y ↦ E' y →L[ℝ] E y →L[ℝ] ℝ) x
        (rePairingCLM (V := V) (V' := V') β x) := by
  refine (Manifold.contMDiff_hom_iff _).2 fun s' hs' ↦
    (Manifold.contMDiff_hom_iff (W := Bundle.Trivial M ℝ) _).2 fun s hs ↦
      Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  simpa [Function.comp_def] using Complex.reCLM.contDiff.comp_contMDiff (hβ ⟨s, hs⟩ ⟨s', hs'⟩)

end RePairing

end TauCeti
