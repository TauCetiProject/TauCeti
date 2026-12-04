/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# Double cosets and double transitivity on cosets

Let `H` be a subgroup of a group `G`. The orbits of the stabilizer `H` of the coset `H` on `G ⧸ H`
are the images of the double cosets `H g H`, so `G` is doubly transitive on `G ⧸ H` exactly when
the elements outside `H` form a single double coset: any two `g, g' ∉ H` satisfy
`g' = h₁ * g * h₂` with `h₁, h₂ ∈ H`, or equivalently `G = H ∪ H g H` for every `g ∉ H`. The
action of `G` on `G ⧸ H` is faithful exactly when the normal core of `H` is trivial.

This is how the doubly transitive actions of the groups of Lie rank one (`SL₂(q)`, the unitary
groups `SU₃(q)`, the Suzuki and the Ree groups) are recognised from their Bruhat decompositions.
Tits's rank-one criterion refines it. Let `U ≤ B` be subgroups and `n ∉ B` an element with
`G = B ∪ U n B`. Then `G` is doubly transitive on `G ⧸ B`, and `U` is transitive on the cosets
other than `B`: they form the `U`-orbit of the coset `n B`. If moreover the factor `u` of a
product `u * n * b` with `u ∈ U`, `b ∈ B` is unique, then `U` is regular on these cosets, and
`G ⧸ B` has `1 + Nat.card U` elements when `U` is finite.

## Main results

* `Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot`: `G` acts faithfully on `G ⧸ H` if and
  only if the normal core of `H` is trivial.
* `Subgroup.isMultiplyPretransitive_two_quotient_iff`: `G` is doubly transitive on `G ⧸ H` if and
  only if any two elements outside `H` lie in one double coset of `H`.
* `Subgroup.isMultiplyPretransitive_two_quotient_iff_union_doubleCoset_eq_univ`: the same, as
  `G = H ∪ H g H` for every `g ∉ H`.
* `Subgroup.isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset`: a decomposition
  `G = B ∪ U n B` with `U ≤ B` makes `G` doubly transitive on `G ⧸ B`.
* `Subgroup.orbit_mk_eq_compl_of_mem_or_mem_doubleCoset`: the cosets other than `B` form the
  `U`-orbit of `n B`.
* `Subgroup.existsUnique_smul_eq_of_mem_or_mem_doubleCoset`: with unique factors `u`, the group
  `U` is regular on the cosets other than `B`.
* `Subgroup.natCard_quotient_eq_one_add_natCard_of_mem_or_mem_doubleCoset`: in that case
  `Nat.card (G ⧸ B) = 1 + Nat.card U` for finite `U`.
* `Subgroup.mem_or_mem_doubleCoset_inv_of_mem_or_mem_doubleCoset`: a decomposition
  `G = B ∪ B n U` gives `G = B ∪ U n⁻¹ B`.

## References

* J. Tits, *Les groupes simples de Suzuki et de Ree*, Séminaire Bourbaki 210 (1960), §2, after
  Théorème 3.
-/

public section

open MulAction

namespace Subgroup

variable {G : Type*} [Group G]

/-- `G` acts faithfully on the left cosets of `H` if and only if the normal core of `H`, the
kernel of this action, is trivial. -/
theorem faithfulSMul_quotient_iff_normalCore_eq_bot (H : Subgroup G) :
    FaithfulSMul G (G ⧸ H) ↔ H.normalCore = ⊥ := by
  rw [faithfulSMul_iff, normalCore_eq_ker, eq_bot_iff_forall]
  simp [Equiv.Perm.ext_iff]

/-- **The double coset criterion.** `G` is doubly transitive on the left cosets of `H` if and
only if any two elements `g, g'` outside `H` lie in the same double coset of `H`, that is,
`g' = h₁ * g * h₂` for some `h₁, h₂ ∈ H`. -/
theorem isMultiplyPretransitive_two_quotient_iff (H : Subgroup G) :
    IsMultiplyPretransitive G (G ⧸ H) 2 ↔
      ∀ g g' : G, g ∉ H → g' ∉ H → ∃ h₁ ∈ H, ∃ h₂ ∈ H, g' = h₁ * g * h₂ := by
  rw [is_two_pretransitive_iff]
  constructor
  · intro h2 g g' hg hg'
    -- Carry the pair of cosets `(H, g H)` to `(H, g' H)`.
    have hne : ((1 : G) : G ⧸ H) ≠ (g : G ⧸ H) := by
      simpa [eq_comm, QuotientGroup.eq] using hg
    have hne' : ((1 : G) : G ⧸ H) ≠ (g' : G ⧸ H) := by
      simpa [eq_comm, QuotientGroup.eq] using hg'
    obtain ⟨x, hx₁, hx₂⟩ := h2 hne hne'
    rw [Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at hx₁
    rw [Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hx₂
    exact ⟨x, hx₁, (x * g)⁻¹ * g', hx₂, by group⟩
  · intro hH a b c d hab hcd
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    induction c using QuotientGroup.induction_on with | H z => ?_
    induction d using QuotientGroup.induction_on with | H w => ?_
    rw [Ne, QuotientGroup.eq] at hab hcd
    obtain ⟨h₁, hh₁, h₂, hh₂, he⟩ := hH _ _ hab hcd
    -- The element `z h₁ x⁻¹` carries `x H` to `z H` and `y H` to `z (z⁻¹ w) H = w H`.
    refine ⟨z * h₁ * x⁻¹, ?_, ?_⟩
    · rw [Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
      simpa [mul_assoc] using hh₁
    · rw [Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
      have hw : w = z * (h₁ * (x⁻¹ * y) * h₂) := by rw [← he]; group
      rw [hw]
      simpa [mul_assoc] using hh₂

/-- **The double coset criterion**, in terms of double cosets: `G` is doubly transitive on the left
cosets of `H` if and only if `G = H ∪ H g H` for every `g ∉ H`. -/
theorem isMultiplyPretransitive_two_quotient_iff_union_doubleCoset_eq_univ (H : Subgroup G) :
    IsMultiplyPretransitive G (G ⧸ H) 2 ↔
      ∀ g ∉ H, (H : Set G) ∪ DoubleCoset.doubleCoset g (H : Set G) H = Set.univ := by
  simp only [isMultiplyPretransitive_two_quotient_iff, Set.eq_univ_iff_forall, Set.mem_union,
    SetLike.mem_coe, DoubleCoset.mem_doubleCoset]
  exact ⟨fun h g hg g' ↦ (em (g' ∈ H)).imp_right (h g g' hg),
    fun h g g' hg hg' ↦ (h g hg g').resolve_left hg'⟩

variable {B U : Subgroup G} {n : G}

/-- **Tits's rank-one criterion, transitivity.** If `U ≤ B` and every element of `G` lies in `B`
or in `U n B`, then `G` is doubly transitive on the left cosets of `B`. -/
theorem isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset (hUB : U ≤ B)
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B) :
    IsMultiplyPretransitive G (G ⧸ B) 2 := by
  rw [isMultiplyPretransitive_two_quotient_iff]
  intro g g' hg hg'
  obtain ⟨u, hu, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp ((h g).resolve_left hg)
  obtain ⟨u', hu', b', hb', rfl⟩ := DoubleCoset.mem_doubleCoset.mp ((h g').resolve_left hg')
  exact ⟨u' * u⁻¹, mul_mem (hUB hu') (inv_mem (hUB hu)), b⁻¹ * b', mul_mem (inv_mem hb) hb',
    by group⟩

/-- **Tits's rank-one criterion, the orbit of `U`.** If `U ≤ B`, `n ∉ B` and every element of `G`
lies in `B` or in `U n B`, then the cosets other than `B` form the `U`-orbit of `n B`. -/
theorem orbit_mk_eq_compl_of_mem_or_mem_doubleCoset (hUB : U ≤ B) (hn : n ∉ B)
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B) :
    orbit U (n : G ⧸ B) = {((1 : G) : G ⧸ B)}ᶜ := by
  ext x
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [Set.mem_compl_singleton_iff, Ne, QuotientGroup.eq, mul_one, inv_mem_iff,
    ← TauCeti.mem_doubleCoset_iff_mk_mem_orbit]
  refine ⟨fun hg hgB ↦ hn ?_, (h g).resolve_left⟩
  obtain ⟨u, hu, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  simpa [mul_assoc] using mul_mem (inv_mem (hUB hu)) (mul_mem hgB (inv_mem hb))

/-- If the factor `u` of a product `u * n * b` with `u ∈ U`, `b ∈ B` is unique, then `U` acts
freely on the coset `n B`. -/
private theorem injective_smul_mk_of_unique_factor
    (huniq : ∀ u ∈ U, ∀ u' ∈ U, ∀ b ∈ B, ∀ b' ∈ B, u * n * b = u' * n * b' → u = u') :
    Function.Injective fun u : U ↦ u • (n : G ⧸ B) := by
  intro u u' huu'
  simp only [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at huu'
  refine Subtype.ext (huniq _ u.property _ u'.property _ huu' 1 B.one_mem ?_)
  group

/-- **Tits's rank-one criterion, regularity.** Suppose that `U ≤ B`, `n ∉ B`, every element of `G`
lies in `B` or in `U n B`, and the factor `u` of a product `u * n * b` with `u ∈ U`, `b ∈ B` is
unique. Then `U` is regular on the cosets other than `B`. -/
theorem existsUnique_smul_eq_of_mem_or_mem_doubleCoset (hUB : U ≤ B) (hn : n ∉ B)
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B)
    (huniq : ∀ u ∈ U, ∀ u' ∈ U, ∀ b ∈ B, ∀ b' ∈ B, u * n * b = u' * n * b' → u = u')
    {x y : G ⧸ B} (hx : x ≠ ((1 : G) : G ⧸ B)) (hy : y ≠ ((1 : G) : G ⧸ B)) :
    ∃! u : U, u • x = y := by
  have horbit := orbit_mk_eq_compl_of_mem_or_mem_doubleCoset hUB hn h
  obtain ⟨v, rfl⟩ : x ∈ orbit U (n : G ⧸ B) := horbit ▸ hx
  obtain ⟨w, rfl⟩ : y ∈ orbit U (n : G ⧸ B) := horbit ▸ hy
  refine ⟨w * v⁻¹, by simp [mul_smul], fun u hu ↦ ?_⟩
  dsimp only at hu
  rw [← mul_smul] at hu
  simpa using congrArg (· * v⁻¹) (injective_smul_mk_of_unique_factor huniq hu)

/-- **Tits's rank-one criterion, the number of points.** Suppose that `U ≤ B`, `n ∉ B`, every
element of `G` lies in `B` or in `U n B`, and the factor `u` of a product `u * n * b` with `u ∈ U`,
`b ∈ B` is unique. If `U` is finite, then `G ⧸ B` has `1 + Nat.card U` elements. -/
theorem natCard_quotient_eq_one_add_natCard_of_mem_or_mem_doubleCoset [Finite U] (hUB : U ≤ B)
    (hn : n ∉ B) (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (U : Set G) B)
    (huniq : ∀ u ∈ U, ∀ u' ∈ U, ∀ b ∈ B, ∀ b' ∈ B, u * n * b = u' * n * b' → u = u') :
    Nat.card (G ⧸ B) = 1 + Nat.card U := by
  classical
  have horbit := orbit_mk_eq_compl_of_mem_or_mem_doubleCoset hUB hn h
  -- `u ↦ u n B` is a bijection from `U` onto the cosets other than `B`.
  let e : U ≃ {x : G ⧸ B // x ≠ ((1 : G) : G ⧸ B)} :=
    Equiv.ofBijective (fun u ↦ ⟨u • (n : G ⧸ B), by
        rw [← Set.mem_compl_singleton_iff, ← horbit]
        exact mem_orbit (n : G ⧸ B) u⟩)
      ⟨fun u u' huu' ↦ injective_smul_mk_of_unique_factor huniq (congrArg Subtype.val huu'),
        fun ⟨x, hx⟩ ↦ by
          obtain ⟨u, rfl⟩ : x ∈ orbit U (n : G ⧸ B) := horbit ▸ hx
          exact ⟨u, rfl⟩⟩
  have : Finite {x : G ⧸ B // x ≠ ((1 : G) : G ⧸ B)} := Finite.of_equiv U e
  rw [← Nat.card_congr (Equiv.optionSubtypeNe ((1 : G) : G ⧸ B)), Finite.card_option,
    ← Nat.card_congr e, add_comm]

/-- A decomposition `G = B ∪ B n U` gives `G = B ∪ U n⁻¹ B`, by inversion. This turns a Bruhat
decomposition with the factor from `U` on the right into the form used by the rank-one
criterion. -/
theorem mem_or_mem_doubleCoset_inv_of_mem_or_mem_doubleCoset
    (h : ∀ g : G, g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n (B : Set G) U) (g : G) :
    g ∈ B ∨ g ∈ DoubleCoset.doubleCoset n⁻¹ (U : Set G) B := by
  rw [← DoubleCoset.inv_mem_doubleCoset_inv_iff, inv_inv]
  simpa using h g⁻¹

end Subgroup
