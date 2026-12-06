/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum

/-!
# Class integrals on products

Double cosets for product subgroups are tuples of double cosets. If a sum of integrands is
invariant at the product level, its class integral can be evaluated at that level even when
none of the individual integrands can. At free levels this gives an unweighted sum over
one tuple of representatives per product class.

This is the denominator-free summation step used in `New.IsJointlyInvariant.sum_chain_mem_nsmul`
in [lsernau/grh-lean][short-proof], `New/UpperBound/Objects/LiftChains.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

namespace DoubleCoset

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Taking double cosets by two full product subgroups commutes with indexed products. -/
noncomputable def quotientPiEquiv (Γ K : ∀ i, Subgroup (G i)) :
    Quotient (Subgroup.pi Set.univ Γ : Set (∀ i, G i)) (Subgroup.pi Set.univ K) ≃
      (∀ i, Quotient (Γ i : Set (G i)) (K i)) :=
  (Quotient.congrRight fun x y ↦ by
    simp only [Setoid.piSetoid_apply, ← eq'', eq, Subgroup.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩ i
      exact ⟨a i, ha i, b i, hb i, congrFun h i⟩
    · intro h
      choose a ha b hb he using h
      exact ⟨a, ha, b, hb, funext he⟩).trans (Setoid.piQuotientEquiv _).symm

/-- The product equivalence sends the class of a tuple to its coordinate classes. -/
@[simp] theorem quotientPiEquiv_mk (Γ K : ∀ i, Subgroup (G i)) (g : ∀ i, G i) :
    quotientPiEquiv Γ K (mk (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) g) =
      fun i ↦ mk (Γ i) (K i) (g i) := (rfl)

end DoubleCoset

namespace TauCeti

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- The arithmetic stabilizer of a tuple at a product level is the product of its stabilizers. -/
theorem mackeySubgroup_pi (Γ K : ∀ i, Subgroup (G i)) (g : ∀ i, G i) :
    mackeySubgroup g (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ Γ) =
      Subgroup.pi Set.univ (fun i ↦ mackeySubgroup (g i) (K i) (Γ i)) := by
  ext x
  simp only [mem_mackeySubgroup_iff, Subgroup.mem_pi, Set.mem_univ, true_implies,
    Pi.mul_apply, Pi.inv_apply, forall_and]

variable [Finite ι] [∀ i, TopologicalSpace (G i)]

/-- Finitely many pairs of finite type give a pair of finite type in the product group. -/
theorem HasFiniteType.pi {Γ K : ∀ i, Subgroup (G i)} (h : ∀ i, HasFiniteType (Γ i) (K i)) :
    HasFiniteType (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) where
  isOpen := isOpen_set_pi (Set.toFinite _) fun i _ ↦ (h i).isOpen
  isCompact := isCompact_univ_pi fun i ↦ (h i).isCompact
  finite_doubleCoset := by
    let : ∀ i, Finite (DoubleCoset.Quotient (Γ i : Set (G i)) (K i)) :=
      fun i ↦ (h i).finite_doubleCoset
    exact Finite.of_equiv _ (DoubleCoset.quotientPiEquiv Γ K).symm
  finite_mackeySubgroup g := by
    rw [mackeySubgroup_pi]
    let : ∀ i, Finite (mackeySubgroup (g i) (K i) (Γ i)) :=
      fun i ↦ (h i).finite_mackeySubgroup (g i)
    exact Finite.of_equiv _ (Equiv.Set.univPi _).symm

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A joint sum of left-invariant integrands can be evaluated on one tuple of representatives
per class if the sum is right invariant at the product level and the component levels are free.
The individual integrands need only have open right stabilizers. -/
theorem sum_classIntegral_eq_sum_doubleCoset_pi [∀ i, IsTopologicalGroup (G i)]
    {Γ K : ∀ i, Subgroup (G i)} (h : ∀ i, HasFiniteType (Γ i) (K i))
    (hfree : ∀ i g, mackeySubgroup g (K i) (Γ i) = ⊥)
    {α : Type*} (s : Finset α) (f : α → (∀ i, G i) → W)
    (hl : ∀ a ∈ s, ∀ γ ∈ Subgroup.pi Set.univ Γ, ∀ g, f a (γ * g) = f a g)
    (hf : ∀ a ∈ s, IsOpen (rightTranslationStabilizer (f a) : Set (∀ i, G i)))
    (hr : ∀ k ∈ Subgroup.pi Set.univ K, ∀ g, ∑ a ∈ s, f a (g * k) = ∑ a ∈ s, f a g)
    (c : ∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i) → G i)
    (hc : ∀ i q, DoubleCoset.mk (Γ i) (K i) (c i q) = q) :
    (∑ a ∈ s, classIntegral (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) (f a)) =
      ∑ᶠ q : (∀ i, DoubleCoset.Quotient (Γ i : Set (G i)) (K i)),
        ∑ a ∈ s, f a (fun i ↦ c i (q i)) := by
  let e := DoubleCoset.quotientPiEquiv Γ K
  let F := ∑ a ∈ s, f a
  have hleft : ∀ γ ∈ Subgroup.pi Set.univ Γ, ∀ g, F (γ * g) = F g := by
    intro γ hγ g
    simp only [F, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha ↦ hl a ha γ hγ g
  have hright : ∀ k ∈ Subgroup.pi Set.univ K, ∀ g, F (g * k) = F g := by
    intro k hk g
    simpa only [F, Finset.sum_apply] using hr k hk g
  have hclass := doubleCosetClassSum_eq_finsum hleft hright
    (fun q i ↦ c i (e q i)) (fun q ↦ e.injective (by
      rw [DoubleCoset.quotientPiEquiv_mk]
      exact funext fun i ↦ hc i (e q i)))
  rw [← classIntegral_finset_sum (HasFiniteType.pi h) s f hl hf,
    classIntegral_eq_doubleCosetClassSum (fun k hk ↦ mem_rightTranslationStabilizer.mpr
      (hright k hk)), hclass, ← finsum_comp_equiv e.symm]
  have hbot (g : ∀ i, G i) :
      mackeySubgroup g (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ Γ) = ⊥ := by
    ext x
    simp [mackeySubgroup_pi, Subgroup.mem_pi, hfree, funext_iff]
  simp [hbot, F, Finset.sum_apply]

end TauCeti
