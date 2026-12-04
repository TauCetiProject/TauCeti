/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RootPairing
public import TauCeti.Algebra.Lie.IndefiniteUnitary.Cartan
public import TauCeti.Algebra.Lie.IndefiniteUnitary.RankOne

/-!
# The restricted root system of `𝔰𝔲(1, n)` has type `BC₁`

On `𝔰𝔲(1, r + 1) = TauCeti.specialIndefiniteUnitaryLieAlgebra Unit (Option r)`, with the Cartan
involution `θ X = -Xᴴ` and the maximal abelian subspace `𝔞 = ℝH` of `𝔭`
(`TauCeti.isMaximalAbelianInP_rankOneSuCartan`), the restricted roots are `±λ, ±2λ` for nonempty
`r` (`TauCeti.restrictedRoots_rankOneSuCartan`). This file reads off the restricted root pairing
`LieEquiv.IsCartanInvolution.restrictedRootPairing` of this example:

* the indivisible restricted roots, those `μ` with `μ / 2` not a restricted root, are `±λ`
  (`TauCeti.isIndivisible_rankOneSuRestrictedRootPairing_iff`), so the indivisible subsystem
  is `{±λ}`, of type `A₁` (`TauCeti.image_setOf_isIndivisible_rankOneSuRestrictedRootPairing`);
* `2λ` is not indivisible, so the restricted root system is not reduced
  (`TauCeti.not_isReduced_rankOneSuRestrictedRootPairing`): it has type `BC₁`.

The multiplicities are `m_{±λ} = 2 · card r`
(`TauCeti.finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one`) and `m_{±2λ} = 1`
(`TauCeti.finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Module Submodule Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {r : Type*} [Fintype r] [DecidableEq r]

variable (r) in
/-- **The restricted root pairing of `𝔰𝔲(1, r + 1)`**, for the Cartan involution `X ↦ -Xᴴ` and
`𝔞 = ℝH`. -/
noncomputable abbrev rankOneSuRestrictedRootPairing :
    RootPairing (rankOneSuCartan r).restrictedRoots ℝ (Dual ℝ (rankOneSuCartan r))
      (rankOneSuCartan r) :=
  (isCartanInvolution_restrictNegConjTranspose_specialIndefiniteUnitaryLieAlgebra
    (p := Unit) (q := Option r)).restrictedRootPairing isMaximalAbelianInP_rankOneSuCartan

/-- A functional on `𝔞` is `±λ` exactly when its value at `H` is `±1`. -/
private theorem eq_or_eq_neg_rankOneSuRestrictedRoot_iff (μ : Dual ℝ (rankOneSuCartan r)) :
    (μ = rankOneSuRestrictedRoot r ∨ μ = -rankOneSuRestrictedRoot r) ↔
      μ rankOneSuCartanElement = 1 ∨ μ rankOneSuCartanElement = -1 := by
  have hneg : (-1 : ℝ) • rankOneSuRestrictedRoot r = -rankOneSuRestrictedRoot r :=
    LinearMap.ext fun x ↦ by simp
  rw [← eq_smul_rankOneSuRestrictedRoot_iff, ← eq_smul_rankOneSuRestrictedRoot_iff, one_smul,
    hneg]

/-- **The indivisible restricted roots of `𝔰𝔲(1, r + 1)` are `±λ`**: a restricted root `μ` has
`μ / 2` not a restricted root exactly when `μ = ±λ`. -/
theorem isIndivisible_rankOneSuRestrictedRootPairing_iff [Nonempty r]
    (μ : (rankOneSuCartan r).restrictedRoots) :
    (rankOneSuRestrictedRootPairing r).IsIndivisible μ ↔
      (μ : Dual ℝ (rankOneSuCartan r)) = rankOneSuRestrictedRoot r ∨
        (μ : Dual ℝ (rankOneSuCartan r)) = -rankOneSuRestrictedRoot r := by
  rw [LieEquiv.IsCartanInvolution.isIndivisible_restrictedRootPairing_iff,
    mem_restrictedRoots_rankOneSuCartan_iff, eq_or_eq_neg_rankOneSuRestrictedRoot_iff,
    LinearMap.smul_apply, smul_eq_mul]
  have hμ := mem_restrictedRoots_rankOneSuCartan_iff.mp μ.property
  set a := (μ : Dual ℝ (rankOneSuCartan r)) rankOneSuCartanElement
  constructor
  · intro h
    rcases hμ with h1 | h4
    · rcases mul_self_eq_one_iff.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact absurd (Or.inl (by nlinarith)) h
  · rintro (h | h) (h' | h') <;> rw [h] at h' <;> norm_num at h'

/-- **The indivisible subsystem of `𝔰𝔲(1, r + 1)` is `{±λ}`**, of type `A₁`. -/
theorem image_setOf_isIndivisible_rankOneSuRestrictedRootPairing [Nonempty r] :
    Subtype.val '' {μ | (rankOneSuRestrictedRootPairing r).IsIndivisible μ} =
      {rankOneSuRestrictedRoot r, -rankOneSuRestrictedRoot r} := by
  ext μ
  simp only [mem_image, mem_ofPred_eq, isIndivisible_rankOneSuRestrictedRootPairing_iff,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hν, hνμ⟩ ↦ hνμ ▸ hν, fun hμ ↦ ⟨⟨μ, ?_⟩, hμ, rfl⟩⟩
  rw [restrictedRoots_rankOneSuCartan]
  rcases hμ with rfl | rfl <;> simp

/-- **The restricted root system of `𝔰𝔲(1, r + 1)` is not reduced**: `λ` and `2λ` are both
restricted roots, so `2λ` is not indivisible. Together with `restrictedRoots_rankOneSuCartan`,
it has type `BC₁`. -/
theorem not_isReduced_rankOneSuRestrictedRootPairing [Nonempty r] :
    ¬ (rankOneSuRestrictedRootPairing r).IsReduced := by
  intro hred
  have hroot : rankOneSuRestrictedRoot r ∈ (rankOneSuCartan r).restrictedRoots := by
    rw [restrictedRoots_rankOneSuCartan]
    simp
  have h2 : (2 : ℝ) • rankOneSuRestrictedRoot r ∈ (rankOneSuCartan r).restrictedRoots := by
    rw [restrictedRoots_rankOneSuCartan]
    simp
  have hlin : ¬ LinearIndependent ℝ ![(rankOneSuRestrictedRootPairing r).root ⟨_, h2⟩,
      (rankOneSuRestrictedRootPairing r).root ⟨_, hroot⟩] := by
    rw [LinearIndependent.pair_iff]
    push Not
    refine ⟨1, -2, ?_, by norm_num⟩
    simp only [LieEquiv.IsCartanInvolution.restrictedRootPairing_root]
    module
  rcases hred.eq_or_eq_neg _ _ hlin with h | h <;>
  · have h' := congrArg (fun f : Dual ℝ (rankOneSuCartan r) ↦ f rankOneSuCartanElement) h
    simp only [LieEquiv.IsCartanInvolution.restrictedRootPairing_root, LinearMap.smul_apply,
      LinearMap.neg_apply, rankOneSuRestrictedRoot_rankOneSuCartanElement, smul_eq_mul] at h'
    norm_num at h'

end TauCeti
