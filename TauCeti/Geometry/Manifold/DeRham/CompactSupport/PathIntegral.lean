/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.PathIntegral

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Line integrals detect compactly supported primitives of one-forms

Let `M` be a connected boundaryless finite-dimensional manifold and `L ⊆ M` a compact set all of
whose complementary components have noncompact closure, as provided around every compact set by
`TauCeti.exists_isCompact_finite_connectedComponents_compl`. A compactly supported closed one-form
`φ` vanishing outside `L` has a compactly supported primitive, that is, its class in `H¹_c(M)`
vanishes, exactly when its line integrals vanish along every smooth loop and along every smooth
curve with both endpoints outside `L`
(`TauCeti.compactlySupportedDeRhamCohomology.mk_eq_zero_iff_forall_pathIntegral_eq_zero`).

Indeed, a compactly supported primitive `g` of `φ` is constant on every component of `M \ L`, where
its differential vanishes, and it vanishes somewhere on that component, whose closure is not
contained in the compact support of `g`: so `g = 0` outside `L`, and the integral of `φ = dg` along
a curve with endpoints outside `L` is `g(γ 1) - g(γ 0) = 0`. Conversely, vanishing integrals along
loops give a primitive `g` of `φ`, and vanishing integrals along curves joining points outside `L`
make `g` constant outside the compact set `L`, so `g` minus that constant is a compactly supported
primitive. On the cylinder `ℝ × S¹`, with `L = [-R, R] × S¹`, the curves of the second kind detect
the class of `f(r) dr` with `∫ f ≠ 0`, while every loop integral of it vanishes.

When `H¹_c(M)` is finite-dimensional, finitely many such curves suffice: every linear functional
`f` on `H¹_c(M)`, read on the forms vanishing outside `L`, is a finite linear combination of their
line integrals (`TauCeti.compactlySupportedDeRhamCohomology.exists_apply_mk_eq_sum_pathIntegral`).
So the coordinates in `H¹_c(M)` of a family of compactly supported closed forms, all vanishing
outside one compact set, depend smoothly on a parameter as soon as their line integrals along smooth
curves do. This is the compactly supported counterpart of
`TauCeti.deRhamCohomology.exists_apply_mk_eq_sum_pathIntegral`, where loops alone suffice.

Along a `C¹` loop the integral of a compactly supported exact form vanishes, as it does for every
exact form, so the loop integral descends to a linear functional on `H¹_c(M)`
(`TauCeti.compactlySupportedDeRhamCohomology.loopIntegral`), defined over any manifold.

## Main definitions

* `TauCeti.compactlySupportedForms.pathIntegralₗ`: the line integral along a `C¹` curve, as a
  linear functional on compactly supported one-forms.
* `TauCeti.compactlySupportedDeRhamCohomology.loopIntegral`: the integral along a `C¹` loop, as a
  linear functional on `H¹_c(M)`.

## Main results

* `TauCeti.compactlySupportedDeRhamCohomology.mk_eq_zero_iff_forall_pathIntegral_eq_zero`: a
  compactly supported closed one-form vanishing outside `L` has a compactly supported primitive
  exactly when its integrals along smooth loops and along smooth curves joining points outside `L`
  vanish.
* `TauCeti.compactlySupportedDeRhamCohomology.exists_apply_mk_eq_sum_pathIntegral`: when
  `H¹_c(M)` is finite-dimensional, every linear functional on it is, on the forms vanishing outside
  `L`, a finite linear combination of such line integrals.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82, 1982, §1
  (compactly supported cohomology of the line and of products with the line).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section *Conservative
  Covector Fields*.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

section LineIntegral

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace compactlySupportedForms

/-- The line integral along a `C¹` curve over `[a, b]`, as a linear functional on compactly
supported one-forms. -/
@[expose]
def pathIntegralₗ {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    compactlySupportedForms I M 1 →ₗ[ℝ] ℝ where
  toFun φ := pathIntegral ((φ : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ a b
  map_add' φ ψ := pathIntegral_add
    (φ.val.isSmoothForm.of_le (by simp) |>.intervalIntegrable_apply_curveVelocity hγ a b)
    (ψ.val.isSmoothForm.of_le (by simp) |>.intervalIntegrable_apply_curveVelocity hγ a b)
  map_smul' c φ := pathIntegral_smul c _ γ a b

/-- The functional `pathIntegralₗ hγ a b` is the line integral along `γ` over `[a, b]`. -/
@[simp]
theorem pathIntegralₗ_apply {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ)
    (φ : compactlySupportedForms I M 1) :
    pathIntegralₗ hγ a b φ = pathIntegral ((φ : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ a b :=
  (rfl)

end compactlySupportedForms

namespace compactlySupportedDeRhamCohomology

/-- **The integral along a loop, as a linear functional on `H¹_c(M)`.** For a `C¹` loop
`γ : [0, 1] → M`, the line integral `∫_γ φ` of a compactly supported closed one-form only depends
on the class `[φ] ∈ H¹_c(M)`, since compactly supported exact forms are exact, so integrate to zero
along loops. -/
def loopIntegral {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hloop : γ 0 = γ 1) :
    compactlySupportedDeRhamCohomology I M 1 →ₗ[ℝ] ℝ :=
  LinearMap.liftOfSurjective (R := ℝ) (M := compactlySupportedClosedForms I M 1)
    (M₂ := compactlySupportedDeRhamCohomology I M 1) (M₃ := ℝ) (f := mk I (M := M) 1)
    (mk_surjective I 1)
    ⟨compactlySupportedForms.pathIntegralₗ hγ 0 1 ∘ₗ
      Submodule.inclusion (compactlySupportedClosedForms_le_compactlySupportedForms I 1),
      fun φ hφ ↦ by
      rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
      exact LinearMap.mem_ker.2 (pathIntegral_eq_zero_of_mem_exactForms
        (exactCompactlySupportedForms_le_exactForms I 1 hφ) hγ hloop)⟩

/-- The loop integral of the class of a compactly supported closed one-form is its line integral
along the loop. -/
@[simp]
theorem loopIntegral_mk {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hloop : γ 0 = γ 1)
    (φ : compactlySupportedClosedForms I M 1) :
    loopIntegral hγ hloop (mk I 1 φ) =
      pathIntegral ((φ.val : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ 0 1 :=
  LinearMap.equivOfSurjective_apply _ _

end compactlySupportedDeRhamCohomology

end LineIntegral

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

namespace compactlySupportedDeRhamCohomology

/-- **Line integrals detect compactly supported primitives.** On a connected manifold, let `L` be
a compact set all of whose complementary components have noncompact closure. A compactly
supported closed one-form `φ` vanishing outside `L` is the differential of a compactly supported
function exactly when its integral vanishes along every smooth loop and along every smooth curve
with both endpoints outside `L`. -/
theorem mk_eq_zero_iff_forall_pathIntegral_eq_zero [PreconnectedSpace M] {L : Set M}
    (hL : IsCompact L) (hLc : ∀ x ∈ Lᶜ, ¬IsCompact (closure (connectedComponentIn Lᶜ x)))
    (φ : compactlySupportedClosedForms I M 1) (hφL : ∀ x ∉ L, φ.val.val x = 0) :
    mk I 1 φ = 0 ↔ ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → (γ 0 = γ 1 ∨ γ 0 ∉ L ∧ γ 1 ∉ L) →
      pathIntegral ((φ : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ 0 1 = 0 := by
  rw [mk_eq_zero_iff]
  constructor
  · -- A compactly supported primitive `g` vanishes outside `L`, and the integral of `dg` along `γ`
    -- is `g (γ 1) - g (γ 0)`.
    intro hφ γ hγ hγL
    obtain ⟨g, hg, hgc, hdg⟩ :=
      exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I hφ
    have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
    have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
    have hg0 {x : M} (hx : x ∉ L) : g x = 0 :=
      (hg.mdifferentiable (by simp)).eqOn_zero_compl_of_hasCompactSupport hgc hL.isClosed hLc
        (fun y hy ↦ mextDeriv_ofFunction_apply_eq_zero_iff.1
          ((congrFun hdg y).trans (hφL y hy))) hx
    rw [← hdg, pathIntegral_mextDeriv_ofFunction (hg.of_le (by simp)) (hγ.of_le (by simp))]
    rcases hγL with h | ⟨h₀, h₁⟩
    · rw [h, sub_self]
    · rw [hg0 h₀, hg0 h₁, sub_self]
  · -- Vanishing loop integrals give a primitive `g`; vanishing integrals along curves joining
    -- points outside `L` make `g` constant outside `L`.
    intro h
    obtain ⟨ψ, hψ, hdψ⟩ :=
      exists_mextDeriv_eq_of_forall_loop_pathIntegral_eq_zero (r := ⊤) le_top φ.val.isSmoothForm
        ((mem_closedForms I _).mp ((mem_compactlySupportedClosedForms I).mp φ.property).2)
        fun γ hγ h₀₁ ↦ h γ hγ (.inl h₀₁)
    let g : SmoothForm I M ℝ 0 := ⟨ψ, hψ.mem_smoothBundleForms⟩
    have hgφ : mextDerivₗ I 0 g = φ.val := Subtype.ext ((mextDerivₗ_apply I 0 _).trans hdψ)
    rw [← hgφ]
    by_cases hLM : ∃ y₀, y₀ ∉ L
    · obtain ⟨y₀, hy₀⟩ := hLM
      refine mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const I hL hL.isClosed
        (c := g.val y₀ 0) fun y hy ↦ ?_
      obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := exists_contMDiff_curve (I := I) (n := ⊤) y₀ y
      have hint := h γ hγ (.inr ⟨(hγ₀ 0 le_rfl).symm ▸ hy₀, (hγ₁ 1 le_rfl).symm ▸ hy⟩)
      rw [← hgφ, mextDerivₗ_apply, pathIntegral_mextDeriv (g.isSmoothForm.of_le (by simp))
        (hγ.of_le (by simp)), hγ₀ 0 le_rfl, hγ₁ 1 le_rfl] at hint
      exact sub_eq_zero.1 hint
    · simp only [not_exists, not_not] at hLM
      exact mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const I hL hL.isClosed (c := 0)
        fun y hy ↦ absurd (hLM y) hy

/-- The compactly supported closed one-forms vanishing outside a set `L`. -/
private def vanishingOutside (L : Set M) : Submodule ℝ (SmoothForm I M ℝ 1) :=
  compactlySupportedClosedForms I M 1 ⊓
    { carrier := {φ | ∀ x ∉ L, φ.val x = 0}
      add_mem' {φ ψ} hφ hψ x hx := by
        -- The value of a sum of forms is the sum of their values, by definition.
        change φ.val x + ψ.val x = 0
        rw [hφ x hx, hψ x hx, add_zero]
      zero_mem' _ _ := rfl
      smul_mem' c φ hφ x hx := by
        -- The value of a multiple of a form is the multiple of its value, by definition.
        change c • φ.val x = 0
        rw [hφ x hx, smul_zero] }

/-- The line integral along a `C¹` curve, as a linear functional on compactly supported closed
one-forms vanishing outside `L`. -/
private def pathIntegralₗ (L : Set M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    vanishingOutside (I := I) L →ₗ[ℝ] ℝ :=
  compactlySupportedForms.pathIntegralₗ hγ 0 1 ∘ₗ Submodule.inclusion
    (inf_le_left.trans (compactlySupportedClosedForms_le_compactlySupportedForms I 1))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The functional `pathIntegralₗ L hγ` is the line integral along `γ`. -/
private theorem pathIntegralₗ_apply (L : Set M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (φ : vanishingOutside (I := I) L) :
    pathIntegralₗ L hγ φ = pathIntegral ((φ.val : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ 0 1 :=
  rfl

/-- **Line integrals span the dual of a finite-dimensional `H¹_c`.** On a connected manifold whose
first compactly supported de Rham cohomology is finite-dimensional, let `L` be a compact set all of
whose complementary components have noncompact closure. Every linear functional `f` on `H¹_c(M)`
is, on the compactly supported closed one-forms vanishing outside `L`, a finite linear combination
of line integrals along smooth curves `γ j`, each a loop or a curve with both endpoints outside `L`:
`f [φ] = ∑ j, c j ∫_{γ j} φ`. -/
theorem exists_apply_mk_eq_sum_pathIntegral [PreconnectedSpace M]
    [FiniteDimensional ℝ (compactlySupportedDeRhamCohomology I M 1)] {L : Set M}
    (hL : IsCompact L) (hLc : ∀ x ∈ Lᶜ, ¬IsCompact (closure (connectedComponentIn Lᶜ x)))
    (f : Module.Dual ℝ (compactlySupportedDeRhamCohomology I M 1)) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M) (c : Fin n → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j) ∧ (γ j 0 = γ j 1 ∨ γ j 0 ∉ L ∧ γ j 1 ∉ L)) ∧
      ∀ φ : compactlySupportedClosedForms I M 1, (∀ x ∉ L, φ.val.val x = 0) →
        f (mk I 1 φ) =
          ∑ j, c j * pathIntegral ((φ : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) (γ j) 0 1 := by
  -- The class map on the forms vanishing outside `L`, and its finite-dimensional coimage `Q`.
  let Z := vanishingOutside (I := I) L
  have hZ : Z ≤ compactlySupportedClosedForms I M 1 := inf_le_left
  let cl : Z →ₗ[ℝ] compactlySupportedDeRhamCohomology I M 1 := mk I 1 ∘ₗ Submodule.inclusion hZ
  -- Instance search for the quotient below times out through the nested subtypes of forms, so
  -- the group structure of `Z` is supplied directly.
  let : AddCommGroup Z := Z.addCommGroup
  let Q := Z ⧸ LinearMap.ker cl
  have : FiniteDimensional ℝ Q := Module.Finite.equiv cl.quotKerEquivRange.symm
  -- The admissible curves, and their line integrals, which descend to `Q`.
  let P := {γ : ℝ → M // ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ (γ 0 = γ 1 ∨ γ 0 ∉ L ∧ γ 1 ∉ L)}
  have hker (γ : P) : LinearMap.ker cl ≤ LinearMap.ker (pathIntegralₗ L (γ.property.1.of_le
      (by simp))) := fun φ hφ ↦
    (mk_eq_zero_iff_forall_pathIntegral_eq_zero hL hLc (Submodule.inclusion hZ φ)
      φ.property.2).1 hφ γ.val γ.property.1 γ.property.2
  let ℓ (γ : P) : Module.Dual ℝ Q :=
    (LinearMap.ker cl).liftQ (pathIntegralₗ L (γ.property.1.of_le (by simp))) (hker γ)
  -- `Submodule.liftQ_apply` is applied with `exact`: `simp` does not match it against the quotient
  -- built with the group structure of `Z` supplied above.
  have hℓ (γ : P) (φ : Z) : ℓ γ (Submodule.Quotient.mk φ) =
      pathIntegral ((φ.val : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ.val 0 1 := by
    exact (Submodule.liftQ_apply _ _ _).trans (pathIntegralₗ_apply _ _ _)
  let f' : Module.Dual ℝ Q := (LinearMap.ker cl).liftQ (f ∘ₗ cl) fun φ hφ ↦ by
    rw [LinearMap.mem_ker] at hφ ⊢
    rw [LinearMap.comp_apply, hφ, map_zero]
  have hf' (φ : Z) : f' (Submodule.Quotient.mk φ) = f (mk I 1 (Submodule.inclusion hZ φ)) := by
    exact Submodule.liftQ_apply _ _ _
  -- A class in `Q` on which all these line integrals vanish is zero, so `f'` is a combination of
  -- them.
  obtain ⟨n, p, c, hf⟩ := Module.Dual.exists_eq_sum_smul_of_iInf_ker_le_ker ℓ (f := f')
    fun z hz ↦ by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hz
      obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ z
      suffices hφ : φ ∈ LinearMap.ker cl by
        rw [LinearMap.mem_ker, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hφ,
          map_zero]
      refine (mk_eq_zero_iff_forall_pathIntegral_eq_zero hL hLc (Submodule.inclusion hZ φ)
        φ.property.2).2 fun γ hγ hγL ↦ ?_
      rw [Submodule.coe_inclusion, ← hℓ ⟨γ, hγ, hγL⟩, ← Submodule.mkQ_apply]
      exact hz _
  refine ⟨n, fun j ↦ (p j).val, c, fun j ↦ (p j).property, fun φ hφ ↦ ?_⟩
  let z : Z := ⟨φ.val, φ.property, hφ⟩
  have hz : Submodule.inclusion hZ z = φ := Subtype.ext (Submodule.coe_inclusion hZ z)
  rw [← hz, ← hf', hf]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hℓ, Submodule.coe_inclusion]

end compactlySupportedDeRhamCohomology

end TauCeti
