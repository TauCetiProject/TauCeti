/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Coarse
public import TauCeti.Geometry.Group.WordMetric.Prod
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Product
public import Mathlib.GroupTheory.Schreier
import TauCeti.Topology.MetricSpace.AsymptoticDimension.NormedSpace

/-!
# The asymptotic dimension of a finitely generated group

The asymptotic dimension of a generating family `P` of a group is the asymptotic dimension of its
word metric, `P.asdim = Metric.asdim P.WithWordMetric`. For finite families it does not depend on
the family, because the change of generators is bi-Lipschitz, so a finitely generated group `G`
has an asymptotic dimension `Group.asdim G : ℕ∞`, computed by any finite generating family
(`Group.asdim_eq`).

The comparisons between groups all come from one fact: for finite generating families, a
homomorphism with finite kernel is a coarse embedding of word metrics
(`Group.Generators.isCoarseEmbedding_map`), and a coarse equivalence if its image has finite index
(`Group.Generators.isCoarseEquivalence_map`). A finitely generated group of asymptotic dimension `0`
is finite because any two points of a word metric are joined by steps of length at most `1`, so that
asymptotic dimension `0` means that the word metric is bounded.

## Main definitions

* `Group.Generators.asdim P`: the asymptotic dimension of the word metric of `P`.
* `Group.asdim G`: the asymptotic dimension of a finitely generated group.

## Main statements

* `Group.Generators.asdim_eq_asdim`: finite generating families give the same asymptotic dimension.
* `Group.asdim_le_of_finite_ker`, `Group.asdim_le_of_injective`, `Subgroup.asdim_le`: a
  homomorphism with finite kernel, in particular an injective one or the inclusion of a finitely
  generated subgroup, does not decrease the asymptotic dimension of the source.
* `Group.asdim_eq_of_finite_ker_of_finiteIndex`: equality along homomorphisms with finite kernel and
  image of finite index. Special cases are `Group.asdim_eq_of_surjective`,
  `Subgroup.asdim_eq_of_finiteIndex`, `QuotientGroup.asdim_eq` and `MulEquiv.asdim_eq`.
* `Group.asdim_eq_of_quasiIsometric`: groups with quasi-isometric word metrics have the same
  asymptotic dimension.
* `Group.asdim_prod_le`: `Group.asdim (G × H) ≤ Group.asdim G + Group.asdim H`.
* `Group.Generators.asdim_eq_zero_iff_boundedSpace`: a generating family, finite or not, has
  asymptotic dimension `0` if and only if its word metric is bounded.
* `Group.asdim_eq_zero_iff`: a finitely generated group has asymptotic dimension `0` if and only if
  it is finite.
* `Group.asdim_eq_metric_asdim`: the asymptotic dimension of a finitely generated group is that of
  any proper discrete left-invariant metric on it.
* `AddGroup.asdim_pi_int`, `Group.asdim_multiplicative_pi_int`: the free abelian group `ℤⁿ` has
  asymptotic dimension `n`.
* `Group.asdim_eq_top_of_forall_exists_injective`,
  `AddGroup.asdim_eq_top_of_forall_exists_injective`: a finitely generated group that contains `ℤⁿ`
  for every `n` has infinite asymptotic dimension.

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017),
  Theorem 11.3 and Exercise 13.
* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
-/

public section

open Function Metric Set

namespace Group

variable {G H ι κ : Type*} [Group G] [Group H]

namespace Generators

variable (P : Generators G ι)

/-! ### The asymptotic dimension of a generating family -/

/-- The asymptotic dimension of the word metric of the generating family `P`. -/
@[to_additive /-- The asymptotic dimension of the additive word metric of the generating family
`P`. -/]
noncomputable def asdim : ℕ∞ :=
  Metric.asdim P.WithWordMetric

/-- Unfolds `Group.Generators.asdim`. -/
@[to_additive /-- Unfolds `AddGroup.Generators.asdim`. -/]
theorem asdim_def : P.asdim = Metric.asdim P.WithWordMetric :=
  (rfl)

/-- A homomorphism with finite kernel does not decrease asymptotic dimension, computed for
finite generating families. -/
@[to_additive /-- An additive homomorphism with finite kernel does not decrease asymptotic
dimension, computed for finite generating families. -/]
theorem asdim_le_of_finite_ker [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hf : Finite f.ker) : P.asdim ≤ Q.asdim :=
  (P.isCoarseEmbedding_map Q hf).asdim_le

/-- A homomorphism with finite kernel and image of finite index preserves asymptotic dimension,
computed for finite generating families. -/
@[to_additive /-- An additive homomorphism with finite kernel and image of finite index preserves
asymptotic dimension, computed for finite generating families. -/]
theorem asdim_eq_of_finite_ker_of_finiteIndex [Finite ι] [Finite κ] (Q : Generators H κ)
    {f : G →* H} (hker : Finite f.ker) [f.range.FiniteIndex] : P.asdim = Q.asdim :=
  (P.isCoarseEquivalence_map Q hker).asdim_eq

/-- A surjective homomorphism with finite kernel preserves asymptotic dimension, computed for
finite generating families. -/
@[to_additive /-- A surjective additive homomorphism with finite kernel preserves asymptotic
dimension, computed for finite generating families. -/]
theorem asdim_eq_of_surjective [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hf : Surjective f) (hker : Finite f.ker) : P.asdim = Q.asdim := by
  have : f.range.FiniteIndex := by rw [f.range_eq_top.2 hf]; infer_instance
  exact P.asdim_eq_of_finite_ker_of_finiteIndex Q hker

/-- **Independence of the generators.** Two finite generating families of a group give the same
asymptotic dimension. -/
@[to_additive /-- **Independence of the generators.** Two finite generating families of an
additive group give the same asymptotic dimension. -/]
theorem asdim_eq_asdim [Finite ι] [Finite κ] (Q : Generators G κ) : P.asdim = Q.asdim :=
  P.asdim_eq_of_surjective Q (f := MonoidHom.id G) surjective_id
    (by rw [MonoidHom.ker_id]; infer_instance)

/-! ### Products -/

/-- The asymptotic dimension of the product family is at most the sum of the asymptotic dimensions
of the two families. -/
@[to_additive asdim_prod_le /-- The asymptotic dimension of the product family is at most the
sum of the asymptotic dimensions of the two families. -/]
theorem asdim_prod_le (Q : Generators H κ) : (P.prod Q).asdim ≤ P.asdim + Q.asdim :=
  (P.isCoarseEquivalence_prod Q).asdim_eq.trans_le Metric.asdim_prod_le

/-! ### Finite groups -/

/-- The asymptotic dimension of a generating family, finite or not, vanishes if and only if its word
metric is bounded. -/
@[to_additive /-- The asymptotic dimension of an additive generating family, finite or not, vanishes
if and only if its word metric is bounded. -/]
theorem asdim_eq_zero_iff_boundedSpace : P.asdim = 0 ↔ BoundedSpace P.WithWordMetric :=
  Metric.asdim_eq_zero_iff_boundedSpace (r := 1) P.reflTransGen_dist_le_one

/-- With a finite generating family, the asymptotic dimension vanishes if and only if the group is
finite. -/
@[to_additive (attr := simp) /-- With a finite generating family, the asymptotic dimension vanishes
if and only if the additive group is finite. -/]
theorem asdim_eq_zero_iff [Finite ι] : P.asdim = 0 ↔ Finite G := by
  rw [P.asdim_eq_zero_iff_boundedSpace, P.toWithWordMetric.toEquiv.finite_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (1 : P.WithWordMetric)).1
    (Bornology.IsBounded.all univ)
  exact finite_univ_iff.1 ((P.finite_closedBall 1 r).subset hr)

end Generators

/-! ### The asymptotic dimension of a finitely generated group -/

/-- The asymptotic dimension of a finitely generated group: the asymptotic dimension of the word
metric of any finite generating family (`Group.asdim_eq`). -/
@[to_additive /-- The asymptotic dimension of a finitely generated additive group: the asymptotic
dimension of the word metric of any finite generating family (`AddGroup.asdim_eq`). -/]
noncomputable def asdim (G : Type*) [Group G] [IsMulFG G] : ℕ∞ :=
  (Classical.choice (fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›).choose_spec).asdim

/-- The asymptotic dimension of a finitely generated group is that of the word metric of any finite
generating family. -/
@[to_additive /-- The asymptotic dimension of a finitely generated additive group is that of the
word metric of any finite generating family. -/]
theorem asdim_eq [IsMulFG G] (P : Generators G ι) [Finite ι] : asdim G = P.asdim :=
  Generators.asdim_eq_asdim _ P

/-- A finitely generated group has asymptotic dimension at most `n` if and only if the word metric
of one, equivalently of every, finite generating family has. -/
@[to_additive /-- A finitely generated additive group has asymptotic dimension at most `n` if and
only if the word metric of one, equivalently of every, finite generating family has. -/]
theorem asdim_le_iff [IsMulFG G] (P : Generators G ι) [Finite ι] {n : ℕ} :
    asdim G ≤ n ↔ AsdimLE P.WithWordMetric n := by
  rw [asdim_eq P, Generators.asdim_def, Metric.asdim_le_iff]

/-- **Monotonicity.** A homomorphism with finite kernel between finitely generated groups does not
decrease asymptotic dimension. -/
@[to_additive /-- **Monotonicity.** An additive homomorphism with finite kernel between finitely
generated additive groups does not decrease asymptotic dimension. -/]
theorem asdim_le_of_finite_ker [IsMulFG G] [IsMulFG H] {f : G →* H} (hf : Finite f.ker) :
    asdim G ≤ asdim H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG H›
  rw [asdim_eq P, asdim_eq Q]
  exact P.asdim_le_of_finite_ker Q hf

/-- An injective homomorphism between finitely generated groups does not decrease asymptotic
dimension. -/
@[to_additive /-- An injective additive homomorphism between finitely generated additive groups
does not decrease asymptotic dimension. -/]
theorem asdim_le_of_injective [IsMulFG G] [IsMulFG H] {f : G →* H} (hf : Injective f) :
    asdim G ≤ asdim H :=
  asdim_le_of_finite_ker (by rw [(MonoidHom.ker_eq_bot_iff f).2 hf]; infer_instance)

/-- A homomorphism with finite kernel and image of finite index between finitely generated groups
preserves asymptotic dimension. -/
@[to_additive /-- An additive homomorphism with finite kernel and image of finite index between
finitely generated additive groups preserves asymptotic dimension. -/]
theorem asdim_eq_of_finite_ker_of_finiteIndex [IsMulFG G] [IsMulFG H] {f : G →* H}
    (hker : Finite f.ker) [f.range.FiniteIndex] : asdim G = asdim H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG H›
  rw [asdim_eq P, asdim_eq Q]
  exact P.asdim_eq_of_finite_ker_of_finiteIndex Q hker

/-- A surjective homomorphism with finite kernel between finitely generated groups preserves
asymptotic dimension. -/
@[to_additive /-- A surjective additive homomorphism with finite kernel between finitely generated
additive groups preserves asymptotic dimension. -/]
theorem asdim_eq_of_surjective [IsMulFG G] [IsMulFG H] {f : G →* H} (hf : Surjective f)
    (hker : Finite f.ker) : asdim G = asdim H := by
  have : f.range.FiniteIndex := by rw [f.range_eq_top.2 hf]; infer_instance
  exact asdim_eq_of_finite_ker_of_finiteIndex hker

/-- **Quasi-isometry invariance.** Finitely generated groups whose word metrics for some finite
generating families are quasi-isometric have the same asymptotic dimension. -/
@[to_additive /-- **Quasi-isometry invariance.** Finitely generated additive groups whose word
metrics for some finite generating families are quasi-isometric have the same asymptotic
dimension. -/]
theorem asdim_eq_of_quasiIsometric [IsMulFG G] [IsMulFG H] (P : Generators G ι)
    (Q : Generators H κ) [Finite ι] [Finite κ]
    (h : QuasiIsometric P.WithWordMetric Q.WithWordMetric) : asdim G = asdim H := by
  rw [asdim_eq P, asdim_eq Q]
  exact h.asdim_eq

/-- **Product theorem.** The asymptotic dimension of a product of finitely generated groups is at
most the sum of the asymptotic dimensions of the factors. -/
@[to_additive asdim_prod_le /-- **Product theorem.** The asymptotic dimension of a product of
finitely generated additive groups is at most the sum of the asymptotic dimensions of the
summands. -/]
theorem asdim_prod_le [IsMulFG G] [IsMulFG H] : asdim (G × H) ≤ asdim G + asdim H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG H›
  rw [asdim_eq P, asdim_eq Q, asdim_eq (P.prod Q)]
  exact P.asdim_prod_le Q

/-- A finitely generated group has asymptotic dimension `0` if and only if it is finite. -/
@[to_additive (attr := simp) /-- A finitely generated additive group has asymptotic dimension `0`
if and only if it is finite. -/]
theorem asdim_eq_zero_iff [IsMulFG G] : asdim G = 0 ↔ Finite G := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  rw [asdim_eq P, P.asdim_eq_zero_iff]

/-- A finite group has asymptotic dimension `0`. -/
@[to_additive (attr := simp) /-- A finite additive group has asymptotic dimension `0`. -/]
theorem asdim_eq_zero_of_finite [Finite G] : asdim G = 0 :=
  asdim_eq_zero_iff.2 ‹_›

/-! ### Free abelian groups -/

/-- The asymptotic dimension of a finitely generated group is that of any norm on the group for
which it is discrete and proper. -/
@[to_additive /-- The asymptotic dimension of a finitely generated additive group is that of any
norm on the group for which it is discrete and proper. -/]
theorem asdim_eq_metric_asdim (G : Type*) [SeminormedGroup G] [ProperSpace G]
    [DiscreteTopology G] [IsMulFG G] : asdim G = Metric.asdim G := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  rw [asdim_eq P, P.asdim_def, P.isCoarseEquivalence_toWithWordMetric.asdim_eq]

/-- **The asymptotic dimension of a free abelian group** is its rank. -/
@[simp]
theorem _root_.AddGroup.asdim_pi_int (ι : Type*) [Finite ι] :
    AddGroup.asdim (ι → ℤ) = Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [AddGroup.asdim_eq_metric_asdim, Metric.asdim_pi_int, Nat.card_eq_fintype_card]

/-- **The asymptotic dimension of a free abelian group**, written multiplicatively, is its rank. -/
@[simp]
theorem asdim_multiplicative_pi_int (ι : Type*) [Finite ι] :
    asdim (Multiplicative (ι → ℤ)) = Nat.card ι := by
  have := Fintype.ofFinite ι
  have h : Isometry (Multiplicative.toAdd : Multiplicative (ι → ℤ) ≃ (ι → ℤ)) := edist_toAdd
  rw [asdim_eq_metric_asdim, (IsometryEquiv.mk _ h).asdim_eq, Metric.asdim_pi_int,
    Nat.card_eq_fintype_card]

/-- A finitely generated group that contains free abelian groups of every finite rank has infinite
asymptotic dimension. -/
theorem asdim_eq_top_of_forall_exists_injective [IsMulFG G]
    (h : ∀ n : ℕ, ∃ f : Multiplicative (Fin n → ℤ) →* G, Injective f) : asdim G = ⊤ :=
  ENat.eq_top_iff_forall_ge.2 fun n ↦ by
    obtain ⟨f, hf⟩ := h n
    simpa using asdim_le_of_injective hf

/-- A finitely generated additive group that contains free abelian groups of every finite rank has
infinite asymptotic dimension. -/
theorem _root_.AddGroup.asdim_eq_top_of_forall_exists_injective {G : Type*} [AddGroup G]
    [IsAddFG G] (h : ∀ n : ℕ, ∃ f : (Fin n → ℤ) →+ G, Injective f) : AddGroup.asdim G = ⊤ :=
  ENat.eq_top_iff_forall_ge.2 fun n ↦ by
    obtain ⟨f, hf⟩ := h n
    simpa using AddGroup.asdim_le_of_injective hf

end Group

/-- Isomorphic finitely generated groups have the same asymptotic dimension. -/
@[to_additive /-- Isomorphic finitely generated additive groups have the same asymptotic
dimension. -/]
theorem MulEquiv.asdim_eq {G H : Type*} [Group G] [Group H] [IsMulFG G] [IsMulFG H]
    (e : G ≃* H) : Group.asdim G = Group.asdim H :=
  Group.asdim_eq_of_surjective (f := e.toMonoidHom) e.surjective
    (by rw [(MonoidHom.ker_eq_bot_iff _).2 e.injective]; infer_instance)

/-- A finitely generated subgroup of a finitely generated group has at most the asymptotic dimension
of the group. -/
@[to_additive /-- A finitely generated additive subgroup of a finitely generated additive group has
at most the asymptotic dimension of the group. -/]
theorem Subgroup.asdim_le {G : Type*} [Group G] [IsMulFG G] (K : Subgroup G) [IsMulFG K] :
    Group.asdim K ≤ Group.asdim G :=
  Group.asdim_le_of_injective K.subtype_injective

/-- A subgroup of finite index of a finitely generated group has the asymptotic dimension of the
group. -/
@[to_additive /-- An additive subgroup of finite index of a finitely generated additive group has
the asymptotic dimension of the group. -/]
theorem Subgroup.asdim_eq_of_finiteIndex {G : Type*} [Group G] [IsMulFG G] (K : Subgroup G)
    [K.FiniteIndex] : Group.asdim K = Group.asdim G := by
  have : K.subtype.range.FiniteIndex := by rwa [K.range_subtype]
  exact Group.asdim_eq_of_finite_ker_of_finiteIndex (f := K.subtype)
    (by rw [K.ker_subtype]; infer_instance)

/-- The quotient of a finitely generated group by a finite normal subgroup has the asymptotic
dimension of the group. -/
@[to_additive /-- The quotient of a finitely generated additive group by a finite normal
additive subgroup has the asymptotic dimension of the group. -/]
theorem QuotientGroup.asdim_eq {G : Type*} [Group G] [IsMulFG G] (N : Subgroup G) [N.Normal]
    [Finite N] : Group.asdim (G ⧸ N) = Group.asdim G :=
  (Group.asdim_eq_of_surjective (QuotientGroup.mk'_surjective N)
    (by rw [QuotientGroup.ker_mk']; infer_instance)).symm
