/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ParabolicExpansion
public import TauCeti.RepresentationTheory.Automorphic.PartialRegularization
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Parabolic splitting of a product of Arthur families

In Arthur's (17.8) each parabolic `Q` containing the fixed Levi `M` contributes the
product of the partial regularization `c_M^Q` with the smooth coefficient `d'_Q`
of (17.9). We index `Q` by the distinct closed faces of the dual chambers.
The normal space of a face is the span of the coroots for its vanishing
coordinates. All presentations of this face use the same Haar measure on that
space, with the lattice covolume computed separately for each presentation.

`TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_mul_eq_sum_of_isCorootExpansion`
allows any given simultaneous expansion. For chambers with disjoint interiors,
`TauCeti.ArthurFamily.IsCorootFamily.exists_parabolic_splitting` produces the
coefficients from the second family alone. They work for every first family
and at every parameter, including zero. The order of the two factors is fixed,
so both families can take values in an algebra of operators.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.4, (17.8)–(17.9), pp. 97–98.
-/

public section

open Finset MeasureTheory Module Submodule
open scoped ContDiff

attribute [local instance] Module.Finite.span_range

namespace TauCeti.ArthurFamily.IsCorootFamily

variable {E F P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Submodule ℝ E} [FiniteDimensional ℝ V]
  [Fintype P] {ι : P → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}
  [NormedRing F] [NormedAlgebra ℂ F] {c d : P → StrongDual ℝ E → F}
  (hc : IsCorootFamily b τ c) (hd : IsCorootFamily b τ d)
  (μ : ∀ U : Submodule ℝ E, Measure U)
  [hμ : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], (μ U).IsAddHaarMeasure]

local notation "N" D:max =>
  Submodule.map (Submodule.subtype V) (Submodule.dualCoannihilator (span ℝ D))

open scoped Classical in
/-- **Parabolic splitting (17.8)** for given common coefficients of the second family.
The sum counts each closed face once. Its first factor retains the full parameter
while the second factors through orthogonal projection away from the normal
coroots, retaining any central directions. -/
theorem regularizedSum_mul_eq_sum_of_isCorootExpansion :
    let face := fun u : Σ p, Finset (ι p) ↦ (b u.1).dualFace ↑(u.2ᶜ)
    let Q := Set.rangeFactorization face
    ∀ {q : Set.range face → E → F}, (∀ p,
      (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
        (fun x ↦ d p (innerSL ℝ x)) (fun t ↦ q (Q ⟨p, t⟩))) → ∀ x : E,
      (hc.mul hd).regularizedSum (μ V) (innerSL ℝ x) = ∑ D : Set.range face,
        (hc.restrict_dualFace D.val).regularizedSum (μ (N D.val)) (innerSL ℝ x) * q D x := by
  intro face Q q hq x
  let C := fun (D : Set.range face) (y : E) ↦
    (hc.restrict_dualFace D.val).regularizedSum (μ (N D.val)) (innerSL ℝ y)
  have hC (D) : Continuous (C D) :=
    ((hc.restrict_dualFace D.val).contDiff_regularizedSum _).continuous.comp (innerSL ℝ).continuous
  have hℓ (p) (i) : innerSL ℝ (b p i : E) ≠ 0 := by
    intro hz
    exact (b p).ne_zero i (Subtype.ext (innerSL_inj.mp (hz.trans (map_zero _).symm)))
  have hg := ((hc.mul hd).contDiff_regularizedSum (μ V)).continuous.comp (innerSL ℝ).continuous
  let A := fun p (s : Finset (ι p)) ↦
    ((b p).linearIndependent_coe_basis.comp (Subtype.val : ↥s → ι p)
      Subtype.val_injective).arthurNormalization (μ _)
  refine congrFun ((IsChamberExpansion.eq_sum_iff_of_continuous Q (a := fun p t ↦ A p tᶜ)
    hq (ContinuousLinearMap.mul ℂ F) hℓ (fun p y ↦ c p (innerSL ℝ y)) hC ?_ hg).mpr ?_) x
  · intro D y hy
    unfold C
    rw [hc.regularizedSum_restrict_dualFace_innerSL_eq D.val μ
      (hμ := fun _ ↦ inferInstance) y (fun u i _ ↦ hy u.val.1 i)]
    let e : Basis.DualFaceFiber b D.val ≃ {u // Q u = D} :=
      Equiv.subtypeEquivRight fun u ↦ (Set.rangeFactorization_eq_iff u D).symm
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro y hy
    rw [Function.comp_apply, (hc.mul hd).regularizedSum_innerSL_eq μ
      (hμ := fun _ ↦ inferInstance) y hy]
    simp only [compl_empty, A, ContinuousLinearMap.mul_apply']

open scoped Classical in
/-- **Arthur's parabolic splitting formula.** For chambers with pairwise disjoint
interiors the second family has a single smooth coefficient per face, determined by
the chamber expansions (17.9). These split the regularized product for every first
family on the same chambers, even on intersections of walls. -/
theorem exists_parabolic_splitting
    (hsep : Pairwise fun p q ↦ Disjoint {y : Dual ℝ V | ∀ i, 0 < y (b p i)}
      {y : Dual ℝ V | ∀ j, 0 < y (b q j)}) :
    let face := fun u : Σ p, Finset (ι p) ↦ (b u.1).dualFace ↑(u.2ᶜ)
    let Q := Set.rangeFactorization face
    ∃ q : Set.range face → E → F, (∀ D, ContDiff ℝ ∞ (q D)) ∧
      (∀ p, (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
        (fun x ↦ d p (innerSL ℝ x)) (fun t ↦ q (Q ⟨p, t⟩))) ∧
      ∀ {c : P → StrongDual ℝ E → F} (hc : IsCorootFamily b τ c) (x : E),
        (hc.mul hd).regularizedSum (μ V) (innerSL ℝ x) = ∑ D : Set.range face,
          (hc.restrict_dualFace D.val).regularizedSum (μ (N D.val)) (innerSL ℝ x) * q D x := by
  intro face Q
  obtain ⟨q, hs, hq, -⟩ := exists_contDiff_isCorootExpansion_of_wall b
    (fun p i ↦ (τ ⟨p, i⟩).1)
    (fun p i ↦ ⟨(τ ⟨p, i⟩).2, (hd.facet ⟨p, i⟩).subset, hd.neg ⟨p, i⟩⟩)
    (fun _ _ _ hp hr ↦ Classical.byContradiction fun h ↦ Set.disjoint_left.mp (hsep h) hp hr)
    (d := fun p x ↦ d p (innerSL ℝ x))
    (fun p i x hx ↦ hd.wall ⟨p, i⟩ (innerSL ℝ x) (by
      rw [innerSL_apply_apply, real_inner_comm]
      exact hx))
    μ (hμ := hμ) (fun p ↦ (hd.smooth p).comp (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).contDiff)
  exact ⟨q, hs, hq, fun hc ↦
    hc.regularizedSum_mul_eq_sum_of_isCorootExpansion hd μ (hμ := hμ) hq⟩

end TauCeti.ArthurFamily.IsCorootFamily
