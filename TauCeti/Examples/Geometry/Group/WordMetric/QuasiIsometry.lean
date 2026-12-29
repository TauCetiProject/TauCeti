/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.QuasiIsometric
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic

/-!
# Examples of quasi-isometric and distorted groups

In the Baumslag–Solitar group `⟨a, t ∣ t a t⁻¹ = a ^ m⟩` with `m ≠ 0, ±1`, the element `a` has
infinite order, but `n ↦ a ^ n` is not a quasi-isometric embedding of `ℤ`. So a homomorphism with
trivial kernel need not be a quasi-isometric embedding. For `m = 2` the element `a ^ 2 ^ k` has
length at most `2 * k + 1` in the generators `a` and `t`.

The word metric of the family of all elements of a group is bounded. For an infinite group it is
therefore not quasi-isometric to the word metric of a finite generating family, so the comparison of
word metrics needs both families to be finite.
-/

public section

namespace TauCeti

open Group GraphOfGroups Metric

/-! ### Baumslag–Solitar groups -/

/-- The generators `a = false` and `t = true` of the Baumslag–Solitar group. -/
def baumslagSolitarGenerators (m n : ℤ) :
    Generators (PresentedGroup {baumslagSolitarRelator m n}) Bool where
  val := PresentedGroup.of
  closure_eq_top := PresentedGroup.closure_range_of _

/-- The generating family consists of the images of the two free generators. -/
@[simp]
theorem baumslagSolitarGenerators_val (m n : ℤ) (b : Bool) :
    (baumslagSolitarGenerators m n).val b = PresentedGroup.of b :=
  (rfl)

/-- In `⟨a, t ∣ t a t⁻¹ = a ^ m⟩` the element `a ^ m ^ k` has length at most `2 * k + 1`. -/
theorem wordLength_baumslagSolitarGenerators_zpow_pow_le (m : ℤ) (k : ℕ) :
    (baumslagSolitarGenerators m 1).wordLength (PresentedGroup.of false ^ m ^ k) ≤ 2 * k + 1 := by
  have h := (baumslagSolitarGenerators m 1).wordLength_zpow_pow_le_of_conj_eq_zpow
    (by simpa using baumslagSolitarRelator_relation m 1) k
  have ha := (baumslagSolitarGenerators m 1).wordLength_val_le_one false
  have ht := (baumslagSolitarGenerators m 1).wordLength_val_le_one true
  rw [baumslagSolitarGenerators_val] at ha ht
  exact h.trans (add_le_add (mul_le_of_le_one_right' ht) ha)

/-- In `⟨a, t ∣ t a t⁻¹ = a ^ m⟩` with `m ≠ ±1`, the map `n ↦ a ^ n` is not a quasi-isometric
embedding of `ℤ` into the word metric of any generating family. -/
theorem not_quasiIsometricEmbeddingWith_zpow_baumslagSolitar {m : ℤ} (hm : m.natAbs ≠ 1)
    {ι : Type*} (P : Generators (PresentedGroup {baumslagSolitarRelator m 1}) ι) (L C : ℝ) :
    ¬ QuasiIsometricEmbeddingWith L C
      fun n : ℤ ↦ P.toWithWordMetric (PresentedGroup.of false ^ n) :=
  P.not_quasiIsometricEmbeddingWith_zpow hm (by simpa using baumslagSolitarRelator_relation m 1) L C

/-- In `⟨a, t ∣ t a t⁻¹ = a ^ 2⟩` the map `n ↦ a ^ n` is injective but not a quasi-isometric
embedding. -/
example (L C : ℝ) :
    Function.Injective (fun n : ℤ ↦
        (PresentedGroup.of false ^ n : PresentedGroup {baumslagSolitarRelator 2 1})) ∧
      ¬ QuasiIsometricEmbeddingWith L C fun n : ℤ ↦
        (baumslagSolitarGenerators 2 1).toWithWordMetric (PresentedGroup.of false ^ n) :=
  ⟨injective_zpow_iff_not_isOfFinOrder.2
      (not_isOfFinOrder_baumslagSolitar_of_false 2 1 two_ne_zero one_ne_zero),
    not_quasiIsometricEmbeddingWith_zpow_baumslagSolitar (by decide) _ L C⟩

/-! ### The family of all elements -/

/-- For the family of all elements of a group, all word lengths are at most one. -/
theorem wordLength_ofSet_univ_le_one {G : Type*} [Group G] (g : G) :
    (Generators.ofSet (Subgroup.closure_univ (G := G))).wordLength g ≤ 1 := by
  simpa only [Generators.ofSet_val] using
    (Generators.ofSet Subgroup.closure_univ).wordLength_val_le_one ⟨g, Set.mem_univ g⟩

/-- For an infinite group, the word metric of the family of all elements is not quasi-isometric to
that of a finite generating family. -/
theorem _root_.Group.Generators.not_quasiIsometric_ofSet_univ {G ι : Type*} [Group G] [Infinite G]
    [Finite ι] (P : Generators G ι) :
    ¬ Metric.QuasiIsometric (Generators.ofSet (Subgroup.closure_univ (G := G))).WithWordMetric
      P.WithWordMetric := by
  intro h
  have : BoundedSpace (Generators.ofSet (Subgroup.closure_univ (G := G))).WithWordMetric :=
    boundedSpace_iff.2 ⟨1, fun x y ↦ by
      rw [Generators.dist_eq_wordLength]
      exact_mod_cast wordLength_ofSet_univ_le_one _⟩
  exact not_finite_iff_infinite.2 ‹_›
    (P.boundedSpace_withWordMetric_iff.1 (h.boundedSpace_iff.1 this))

/-! ### Finite groups and the trivial group -/

/-- A finite group is quasi-isometric to the trivial group. -/
example {G : Type*} [Group G] [Finite G] : Group.QuasiIsometric G PUnit := by
  simpa

/-- The infinite cyclic group is not quasi-isometric to the trivial group. -/
example : ¬ AddGroup.QuasiIsometric ℤ PUnit := fun h ↦
  not_finite_iff_infinite.2 inferInstance (AddGroup.quasiIsometric_iff_finite.1 h)

end TauCeti
