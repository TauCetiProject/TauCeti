/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.MetricSpace.Coarse.Embedding
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Homomorphisms as coarse maps of word metrics

For finite generating families, a homomorphism with finite kernel is a coarse embedding of word
metrics. It is Lipschitz, and the elements whose images have bounded word length form finitely many
cosets of the kernel, so they have bounded word length. If moreover the image has finite index, then
every element of the target lies within a bounded distance of the image, and the homomorphism is a
coarse equivalence.

## Main statements

* `Group.Generators.isCoarseEmbedding_map_iff`: a homomorphism is a coarse embedding if and only if
  bounds on word lengths of elements and of their images imply each other.
* `Group.Generators.isCoarseEmbedding_map`: homomorphisms with finite kernel are coarse embeddings.
* `Group.Generators.isCoarseEquivalence_map`: homomorphisms with finite kernel and image of finite
  index are coarse equivalences.
* `Group.Generators.isCoarseEquivalence_toWithWordMetric`: a proper discrete left-invariant metric
  on a group is coarsely equivalent to the word metric of any finite generating family.
-/

public section

open Function Metric

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι)

/-- The distance between the images of two points under a homomorphism, read in the word
metrics, is the target word length of the image of the quotient of their preimages. -/
@[to_additive /-- The distance between the images of two points under an additive homomorphism,
read in the word metrics, is the target word length of the image of the difference of their
preimages. -/]
private theorem dist_map (Q : Generators H κ) (f : G →* H) (x y : P.WithWordMetric) :
    dist ((Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) x)
        ((Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) y) =
      Q.wordLength (f ((P.toWithWordMetric.symm x)⁻¹ * P.toWithWordMetric.symm y)) := by
  simp only [comp_apply, Q.dist_toWithWordMetric, map_mul, map_inv]

/-- A homomorphism is a coarse embedding of word metrics if and only if bounds on the word
lengths of elements give bounds on the word lengths of their images, and conversely. -/
@[to_additive /-- An additive homomorphism is a coarse embedding of word metrics if and only if
bounds on the word lengths of elements give bounds on the word lengths of their images, and
conversely. -/]
theorem isCoarseEmbedding_map_iff (Q : Generators H κ) (f : G →* H) :
    IsCoarseEmbedding (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) ↔
      (∀ R : ℝ, ∃ S : ℝ, ∀ g, (P.wordLength g : ℝ) ≤ R → (Q.wordLength (f g) : ℝ) ≤ S) ∧
        ∀ S : ℝ, ∃ R : ℝ, ∀ g, (Q.wordLength (f g) : ℝ) ≤ S → (P.wordLength g : ℝ) ≤ R := by
  have hP (g : G) : P.toWithWordMetric.symm (P.toWithWordMetric g) = g := by simp
  rw [isCoarseEmbedding_iff, bornologous_iff]
  refine and_congr
    (forall_congr' fun R ↦ exists_congr fun S ↦ ⟨fun h g hg ↦ ?_, fun h x y hxy ↦ ?_⟩)
    (forall_congr' fun S ↦ exists_congr fun R ↦ ⟨fun h g hg ↦ ?_, fun h x y hxy ↦ ?_⟩)
  · simpa [P.dist_map, hP] using
      h (P.toWithWordMetric 1) (P.toWithWordMetric g) (by simpa [P.dist_toWithWordMetric] using hg)
  · rw [P.dist_map]
    exact h _ (by rwa [← P.dist_eq_wordLength])
  · simpa [P.dist_toWithWordMetric] using
      h (P.toWithWordMetric 1) (P.toWithWordMetric g) (by simpa [P.dist_map, hP] using hg)
  · rw [P.dist_eq_wordLength]
    exact h _ (by rwa [← P.dist_map])

/-- **Homomorphisms with finite kernel are coarse embeddings.** For finite generating families,
a homomorphism with finite kernel is a coarse embedding of the word metrics. -/
@[to_additive /-- **Additive homomorphisms with finite kernel are coarse embeddings.** For finite
generating families, an additive homomorphism with finite kernel is a coarse embedding of the word
metrics. -/]
theorem isCoarseEmbedding_map [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hf : Finite f.ker) : IsCoarseEmbedding (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) := by
  refine (P.isCoarseEmbedding_map_iff Q f).2 ⟨fun R ↦ ?_, fun S ↦ ?_⟩
  · -- The homomorphism multiplies word lengths by at most the longest image of a generator.
    let M := ⨆ i, Q.wordLength (f (P.val i))
    refine ⟨M * R, fun g hg ↦ ?_⟩
    have h := P.wordLength_map_le_mul Q f
      (fun i ↦ Finite.le_ciSup (fun i ↦ Q.wordLength (f (P.val i))) i) g
    calc (Q.wordLength (f g) : ℝ) ≤ M * P.wordLength g := by exact_mod_cast h
      _ ≤ M * R := by gcongr
  · -- The elements whose images are short lie in finitely many cosets of the kernel.
    have hfin : {g | Q.wordLength (f g) ≤ ⌈S⌉₊}.Finite :=
      (Q.finite_setOf_wordLength_le ⌈S⌉₊).preimage' fun h _ ↦
        Set.finite_coe_iff.1 (f.finite_fiber h)
    obtain ⟨R, hR⟩ := (hfin.image P.wordLength).bddAbove
    exact ⟨R, fun g hg ↦ by exact_mod_cast hR ⟨g, Nat.cast_le.1 (hg.trans (Nat.le_ceil S)), rfl⟩⟩

/-- For finite generating families, a homomorphism with finite kernel and image of finite index is a
coarse equivalence of the word metrics. -/
@[to_additive /-- For finite generating families, an additive homomorphism with finite kernel and
image of finite index is a coarse equivalence of the word metrics. -/]
theorem isCoarseEquivalence_map [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hf : Finite f.ker) [f.range.FiniteIndex] :
    IsCoarseEquivalence (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) := by
  refine isCoarseEquivalence_iff.2 ⟨P.isCoarseEmbedding_map Q hf,
    ((⨆ q : H ⧸ f.range, Q.wordLength q.out : ℕ) : ℝ), fun y ↦ ?_⟩
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ :=
    Q.exists_wordLength_le_of_finiteIndex f.range (Q.toWithWordMetric.symm y)
  refine ⟨P.toWithWordMetric g, ?_⟩
  rw [dist_comm, Q.dist_eq_wordLength]
  simpa using (Nat.cast_le (α := ℝ)).2 hg

/-- **Proper discrete left-invariant metrics are coarsely equivalent to word metrics.** If the group
`G` carries a norm for which it is discrete and proper, so that balls are finite, then the
identity of `G` is a coarse equivalence from the metric of the norm to the word metric of any finite
generating family. -/
@[to_additive /-- **Proper discrete left-invariant metrics are coarsely equivalent to word
metrics.** If the additive group `G` carries a norm for which it is discrete and proper, so that
balls are finite, then the identity of `G` is a coarse equivalence from the metric of the norm to
the word metric of any finite generating family. -/]
theorem isCoarseEquivalence_toWithWordMetric {G : Type*} [SeminormedGroup G] [ProperSpace G]
    [DiscreteTopology G] [Finite ι] (P : Generators G ι) :
    IsCoarseEquivalence P.toWithWordMetric := by
  refine isCoarseEquivalence_def.2 ⟨bornologous_iff.2 fun R ↦ ?_, P.toWithWordMetric.symm,
    bornologous_iff.2 fun R ↦ ?_, coarselyClose_iff.2 ⟨0, closeWith_iff.2 fun x ↦ by simp⟩,
    coarselyClose_iff.2 ⟨0, closeWith_iff.2 fun x ↦ by simp⟩⟩
  · -- Finitely many elements have norm at most `R`, so their word lengths are bounded.
    obtain ⟨S, hS⟩ := (((isCompact_closedBall (1 : G) R).finite_of_discrete).image
      fun g ↦ (P.wordLength g : ℝ)).bddAbove
    refine ⟨S, fun x y hxy ↦ ?_⟩
    rw [P.dist_toWithWordMetric]
    exact hS ⟨_, by rwa [mem_closedBall, dist_one_right, ← dist_eq_norm_inv_mul], rfl⟩
  · -- Finitely many elements have word length at most `R`, so their norms are bounded.
    obtain ⟨S, hS⟩ := ((P.finite_setOf_wordLength_le ⌊R⌋₊).image fun g ↦ ‖g‖).bddAbove
    refine ⟨S, fun x y hxy ↦ ?_⟩
    rw [dist_eq_norm_inv_mul]
    rw [P.dist_eq_wordLength] at hxy
    exact hS ⟨_, Nat.le_floor hxy, rfl⟩

end Group.Generators
