/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.GroupTheory.DoubleCoset.Pi
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Class integrals of jointly invariant sums at free product levels

Let `Γ i` and `K i` be subgroups of groups `G i`, for finitely many `i`. For a finite family of
functions `f a` on `∀ i, G i`, each left invariant under `∏ Γ i` and fixed by right translation
by a subgroup of finite index in `∏ K i`, the class integrals `I_{∏ Γ i, ∏ K i}(f a)` add up to the
class integral of `∑ a, f a` (`TauCeti.classIntegral_finsetSum`). If that sum is right invariant
under `∏ K i` itself, it can be evaluated at one tuple of representatives per tuple of classes,
even when none of the `f a` can.
If moreover the levels `K i` are free, that is every stabilizer `Γ i ∩ g K i g⁻¹` is trivial, no
class carries a weight: the sum of the class integrals is the plain sum over the tuples of classes
of `Γ i \ G i / K i` (`TauCeti.sum_classIntegral_pi_eq_finsum`). So it is a sum of
`∏ i, #(Γ i \ G i / K i)` values of `∑ a, f a` (`TauCeti.sum_classIntegral_pi_mem_nsmul`).

This is the form needed to evaluate a jointly invariant combination of chains of theta lifts at
free levels as a sum over tuples of classes, without denominators, once the iterated lifts of each
chain are written as one class integral over the tuple of stages (not done here).

## Main results

* `TauCeti.sum_classIntegral_pi_eq_finsum`: at free product levels, a sum of class integrals
  whose integrands have a right invariant sum is an unweighted sum over tuples of classes.
* `TauCeti.sum_classIntegral_pi_mem_nsmul`: such a sum is a sum of `∏ i, #(Γ i \ G i / K i)`
  elements of any set that contains the values of the summed integrand at the representatives.

## Provenance

The denominator-free evaluation is that of
`New.IsJointlyInvariant.sum_chain_eq_sum_kernelProduct` and its consequence
`New.IsJointlyInvariant.sum_chain_mem_nsmul` in
[`New/UpperBound/Objects/LiftChains.lean` of lsernau/grh-lean][short-proof] (Apache 2.0,
Copyright 2026 Anthropic, PBC). The formalization is adapted from
TauCetiProject/TauCeti#49177 by sqrt-of-2, here without topology: finitely many classes and
finite relative indices suffice.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

open scoped Pointwise

namespace TauCeti

section Pi

variable {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
  {W : Type*} [AddCommGroup W] [Module ℚ W] {Γ K : ∀ i, Subgroup (G i)}
  [∀ i, Finite (DoubleCoset.Quotient (Γ i : Set (G i)) (K i))]

/-- **Jointly invariant class integrals at free levels.** For finitely many `i`, let
`Γ i \ G i / K i` be finite and let the levels `K i` be free: every stabilizer `Γ i ∩ g K i g⁻¹` is
trivial. Let each `f a`, `a ∈ s`, be left invariant under `∏ Γ i` and fixed by right translation
by a subgroup of finite index in `∏ K i`, and let the sum `∑ a ∈ s, f a` be right invariant under
`∏ K i`. Then the sum of the class integrals `I_{∏ Γ i, ∏ K i}(f a)` is the unweighted sum, over
the tuples `q` of classes in `Γ i \ G i / K i`, of `∑ a ∈ s, f a` at the tuple of chosen
representatives `c i (q i)`. -/
theorem sum_classIntegral_pi_eq_finsum (hfree : ∀ i g, mackeySubgroup g (K i) (Γ i) = ⊥)
    {α : Type*} (s : Finset α) {f : α → (∀ i, G i) → W}
    (hl : ∀ a ∈ s, ∀ γ ∈ Subgroup.pi Set.univ Γ, ∀ g, f a (γ * g) = f a g)
    (hf : ∀ a ∈ s, (rightTranslationStabilizer (f a)).IsFiniteRelIndex (Subgroup.pi Set.univ K))
    (hr : ∀ k ∈ Subgroup.pi Set.univ K, ∀ g, ∑ a ∈ s, f a (g * k) = ∑ a ∈ s, f a g)
    (c : ∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i) → G i)
    (hc : ∀ i q, DoubleCoset.mk (Γ i) (K i) (c i q) = q) :
    ∑ a ∈ s, classIntegral (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) (f a) =
      ∑ᶠ q : ∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i),
        ∑ a ∈ s, f a fun i ↦ c i (q i) := by
  let e := DoubleCoset.quotientPiEquiv Γ K
  have := Finite.of_equiv _ e.symm
  have hr_sum : ∀ k ∈ Subgroup.pi Set.univ K, ∀ g,
      (∑ a ∈ s, f a) (g * k) = (∑ a ∈ s, f a) g := fun k hk g ↦ by
    simpa only [Finset.sum_apply] using hr k hk g
  -- The product class of the representatives of the tuple `e q` is `q`.
  have hc' (q : DoubleCoset.Quotient (Subgroup.pi Set.univ Γ : Set (∀ i, G i))
      (Subgroup.pi Set.univ K)) :
      DoubleCoset.mk (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K)
        (fun i ↦ c i (e q i)) = q :=
    e.injective (by simp only [e, DoubleCoset.quotientPiEquiv_mk, hc])
  have hbot (g : ∀ i, G i) :
      mackeySubgroup g (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ Γ) = ⊥ := by
    simp only [mackeySubgroup_pi, hfree, Subgroup.pi_bot]
  rw [← classIntegral_finsetSum s hl hf,
    classIntegral_eq_doubleCosetClassSum fun k hk ↦ mem_rightTranslationStabilizer.2 (hr_sum k hk),
    doubleCosetClassSum_eq_finsum (finsetSum_apply_mul_left hl) hr_sum _ hc',
    ← finsum_comp_equiv e.symm]
  simp only [hbot, Subgroup.mem_bot, Nat.card_unique, Nat.cast_one, inv_one, one_smul,
    Equiv.apply_symm_apply, Finset.sum_apply]

/-- **A jointly invariant sum of class integrals at free levels is a sum of class-many values.**
Under the hypotheses of `TauCeti.sum_classIntegral_pi_eq_finsum`, if `A` contains the value of
`∑ a ∈ s, f a` at the representatives of every tuple of classes, then the sum of the class
integrals is a sum of `∏ i, #(Γ i \ G i / K i)` elements of `A`, this number being the number of
tuples of classes (`Nat.card_pi`). -/
theorem sum_classIntegral_pi_mem_nsmul (hfree : ∀ i g, mackeySubgroup g (K i) (Γ i) = ⊥)
    {α : Type*} (s : Finset α) {f : α → (∀ i, G i) → W}
    (hl : ∀ a ∈ s, ∀ γ ∈ Subgroup.pi Set.univ Γ, ∀ g, f a (γ * g) = f a g)
    (hf : ∀ a ∈ s, (rightTranslationStabilizer (f a)).IsFiniteRelIndex (Subgroup.pi Set.univ K))
    (hr : ∀ k ∈ Subgroup.pi Set.univ K, ∀ g, ∑ a ∈ s, f a (g * k) = ∑ a ∈ s, f a g)
    (c : ∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i) → G i)
    (hc : ∀ i q, DoubleCoset.mk (Γ i) (K i) (c i q) = q) {A : Set W}
    (hA : ∀ q : ∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i),
      ∑ a ∈ s, f a (fun i ↦ c i (q i)) ∈ A) :
    ∑ a ∈ s, classIntegral (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) (f a) ∈
      Nat.card (∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i)) • A := by
  have := Fintype.ofFinite (∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i))
  rw [sum_classIntegral_pi_eq_finsum hfree s hl hf hr c hc, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  exact Set.finsetSum_mem_finsetSum _ _ _ fun q _ ↦ hA q

end Pi

end TauCeti
