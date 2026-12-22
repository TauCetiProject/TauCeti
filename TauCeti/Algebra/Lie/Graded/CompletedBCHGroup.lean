/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.BCHGroup
public import TauCeti.Algebra.Lie.Graded.PositiveDegreeHom
public import TauCeti.GroupTheory.CompletedGroup.OrderedProduct

/-!
# Completed BCH groups of positively graded Lie algebras

Let `L` be a Lie algebra over a commutative rational algebra, positively graded by `ℒ` over
positive degree data `d`. Its degree truncations `d.truncatedLie ℒ k` are nilpotent, so they carry
the Baker–Campbell–Hausdorff groups `G≤k = BCHGroup (d.truncatedLie ℒ k)`. The truncation
transitions induce surjective
group homomorphisms `G≤l → G≤k` (`TauCeti.BCHGroup.truncationMap`). This file assembles them into
the tower `TauCeti.PositiveDegrees.bchTower` and defines the completed BCH group
`TauCeti.PositiveDegrees.completedBCHGroup`, the completed group of that tower in the sense of
`TauCeti.completedGroup`. These are the groups of wall labels of scattering diagrams: at each finite
order a label is an element of a nilpotent BCH group, and a label is a compatible family of them.

Commutators add degrees in the degree filtration of the completed group
(`TauCeti.PositiveDegrees.commutator_degreeFiltration_le`). The proof reduces,
at a single finite order, to the vanishing of the bracket of the two transition kernels
(`TauCeti.PositiveDegrees.lie_ker_truncationMap_eq_bot`) and to the fact that BCH commutators of
exponentials of two Lie ideals are exponentials of their bracket
(`LieIdeal.commutator_bchSubgroup_le`).

A graded Lie homomorphism `f` over a positive degree map `T` induces a map of towers,
reindexed along the cutoff modulus of `T`, and hence the homomorphism
`TauCeti.GradedLieHom.completedMap` of completed BCH groups. It is computed levelwise
by `TauCeti.BCHGroup.map` of the rational restrictions of the truncated Lie maps. The two Lie
algebras may live in different universes. The completed map respects identities and composition,
depends only on the underlying Lie homomorphism, and carries the filtration term of order
`T.modulus k + 1` into that of order `k + 1`. It also preserves the ordered products of families
with finite support at each order.

## Main definitions

* `TauCeti.PositiveDegrees.bchTower`: the tower `k ↦ G≤k` of BCH groups of truncations.
* `TauCeti.PositiveDegrees.completedBCHGroup`: its completed group `G`.
* `TauCeti.PositiveDegrees.expToCompletion`: the family of exponentials of the finite classes
  of a Lie algebra element.
* `TauCeti.GradedLieHom.completedMap`: the homomorphism `G → G'` induced by a graded Lie
  homomorphism.

## Main results

* `TauCeti.PositiveDegrees.bchTower_map_surjective`: the transitions of the tower are surjective,
  so every projection of `G` is surjective (`TauCeti.CompletedGroup.projection_surjective`).
* `TauCeti.PositiveDegrees.commutator_degreeFiltration_le`: `⁅F^a G, F^b G⁆ ≤ F^(a+b) G`.
* `TauCeti.GradedLieHom.completedMap_id`, `TauCeti.GradedLieHom.completedMap_comp`: functoriality.
* `TauCeti.GradedLieHom.completedMap_congr`: independence of the cutoff modulus.
* `TauCeti.GradedLieHom.completedMap_mem_degreeFiltration` and
  `TauCeti.GradedLieHom.completedMap_orderedProd`.

The construction follows `Mei/Algebra/Lie/BCH/Completion.lean` and
`Mei/Algebra/Lie/BCH/Filtration.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`f56836f6c1c87320bd0dfea701f6028b78830f91` (Apache 2.0).
The exponential into the completion is adapted from the same completion module at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), §1.1, for the pro-nilpotent group of a positively graded Lie
  algebra as the inverse limit of the groups of its truncations.
-/

public section

open CategoryTheory Opposite
open scoped commutatorElement

universe u

namespace TauCeti

namespace PositiveDegrees

variable {N R : Type*} {L : Type u} [AddCommMonoid N] [DecidableEq N] [CommRing R] [LieRing L]
  [LieAlgebra R L] [LieAlgebra ℚ L] [SMul ℚ R] [IsScalarTower ℚ R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The tower of BCH groups `G≤k = BCHGroup (d.truncatedLie ℒ k)` of the degree truncations of a
positively graded Lie algebra, with the transitions induced by truncation. The body is exposed
so a projection takes values directly in the BCH group of its Lie truncation. -/
@[expose] noncomputable def bchTower : ℕᵒᵖ ⥤ GrpCat.{u} where
  obj k := GrpCat.of (BCHGroup (d.truncatedLie ℒ k.unop))
  map f := GrpCat.ofHom (BCHGroup.truncationMap d ℒ (leOfHom f.unop))
  map_id k := by
    ext a
    simp
  map_comp f g := by
    ext a
    simp

/-- The order-`k` object of the tower is the BCH group of the order-`k` Lie truncation. -/
theorem bchTower_obj (k : ℕᵒᵖ) :
    (d.bchTower ℒ).obj k = GrpCat.of (BCHGroup (d.truncatedLie ℒ k.unop)) := (rfl)

/-- The arrows of the tower are the BCH maps of the Lie truncation transitions. -/
@[simp]
theorem bchTower_map {k l : ℕᵒᵖ} (f : k ⟶ l) :
    (d.bchTower ℒ).map f = GrpCat.ofHom (BCHGroup.truncationMap d ℒ (leOfHom f.unop)) := (rfl)

/-- A transition of the tower acts on an element as the BCH map of the Lie truncation
transition. -/
theorem bchTower_map_apply {k l : ℕᵒᵖ} (f : k ⟶ l) (a : (d.bchTower ℒ).obj k) :
    (d.bchTower ℒ).map f a = BCHGroup.truncationMap d ℒ (leOfHom f.unop) a := (rfl)

/-- The transitions of the BCH tower are surjective. -/
theorem bchTower_map_surjective {k l : ℕᵒᵖ} (f : k ⟶ l) :
    Function.Surjective ((d.bchTower ℒ).map f) :=
  BCHGroup.truncationMap_surjective d ℒ (leOfHom f.unop)

section IsCompatible

variable {d ℒ} {M R' L' : Type*} [AddCommMonoid M] [DecidableEq M] [CommRing R'] [LieRing L']
  [LieAlgebra R' L'] [LieAlgebra ℚ L'] [SMul ℚ R'] [IsScalarTower ℚ R' L']
  {e : PositiveDegrees M} {ℳ : M → Submodule R' L'} [GradedLieAlgebra ℳ] [IsPositiveGrading e ℳ]

/-- A family of homomorphisms from the BCH groups of the truncations at cutoffs `ρ k` of one
graded Lie algebra to those at cutoffs `k` of another is compatible with the two BCH towers
exactly when it commutes with the BCH truncation maps. -/
theorem isCompatible_bchTower_iff {ρ : ℕ →o ℕ}
    {f : ∀ k, BCHGroup (d.truncatedLie ℒ (ρ k)) →* BCHGroup (e.truncatedLie ℳ k)} :
    CompletedGroup.IsCompatible (d.bchTower ℒ) (e.bchTower ℳ) ρ f ↔
      ∀ (k l : ℕ) (h : k ≤ l) (a : BCHGroup (d.truncatedLie ℒ (ρ l))),
        BCHGroup.truncationMap e ℳ h (f l a) =
          f k (BCHGroup.truncationMap d ℒ (ρ.monotone h) a) :=
  CompletedGroup.isCompatible_iff.trans <| forall₄_congr fun _ _ _ _ => by
    rw [bchTower_map_apply, bchTower_map_apply]
    exact Iff.rfl

end IsCompatible

/-- The **completed BCH group** `G` of a positively graded Lie algebra over a rational algebra:
the compatible families in the tower of BCH groups of its degree truncations. -/
noncomputable abbrev completedBCHGroup : Subgroup (∀ k : ℕ, (d.bchTower ℒ).obj (op k)) :=
  completedGroup (d.bchTower ℒ)

/-- The BCH transition from order `l` to order `k` carries the order-`l` projection of an element
of the completed BCH group to its order-`k` projection. -/
@[simp]
theorem _root_.TauCeti.BCHGroup.truncationMap_projection {k l : ℕ} (h : k ≤ l)
    (x : d.completedBCHGroup ℒ) :
    BCHGroup.truncationMap d ℒ h (CompletedGroup.projection l x) =
      CompletedGroup.projection k x :=
  CompletedGroup.map_projection k l h x

/-- The exponential of a Lie algebra element in the completed BCH group, obtained by
exponentiating its class at each order. -/
noncomputable def expToCompletion (x : L) : d.completedBCHGroup ℒ :=
  ⟨fun k => BCHGroup.exp ((d.degreeIdeal ℒ k).mkQ x),
    (mem_completedGroup_iff _ _).mpr fun k l h => by
      rw [bchTower_map]
      exact (BCHGroup.truncationMap_exp d ℒ h _).trans <|
        congrArg BCHGroup.exp (d.truncationMap_mk ℒ h x)⟩

/-- The projection of the completed exponential is the exponential of the finite class. -/
@[simp]
theorem projection_expToCompletion (k : ℕ) (x : L) :
    CompletedGroup.projection k (d.expToCompletion ℒ x) =
      BCHGroup.exp ((d.degreeIdeal ℒ k).mkQ x) := by
  rw [CompletedGroup.projection_apply]
  rfl

/-- The completed exponential sends zero to the identity. -/
@[simp]
theorem expToCompletion_zero : d.expToCompletion ℒ 0 = 1 := by
  refine CompletedGroup.ext fun k => ?_
  rw [projection_expToCompletion, map_zero, map_one]
  exact BCHGroup.exp_zero

/-- The projection of a completed exponential is trivial exactly when its logarithm lies in
the degree ideal at that cutoff. -/
@[simp↓]
theorem projection_expToCompletion_eq_one_iff_mem_degreeIdeal (k : ℕ) (x : L) :
    CompletedGroup.projection k (d.expToCompletion ℒ x) = 1 ↔ x ∈ d.degreeIdeal ℒ k := by
  rw [projection_expToCompletion]
  -- The projection is typed in the categorical tower, while exp_zero uses the BCH group.
  change BCHGroup.exp _ = (1 : BCHGroup (d.truncatedLie ℒ k)) ↔ _
  rw [← BCHGroup.exp_zero, Equiv.apply_eq_iff_eq, LieIdeal.mkQ_eq_zero]

/-- A nonzero homogeneous exponential is invisible precisely below its degree. -/
theorem projection_expToCompletion_eq_one_iff {k : ℕ} {n : N} {x : L}
    (hx : x ∈ ℒ n) (hx₀ : x ≠ 0) :
    CompletedGroup.projection k (d.expToCompletion ℒ x) = 1 ↔ (k : ℤ) < d.degree n := by
  rw [projection_expToCompletion_eq_one_iff_mem_degreeIdeal]
  refine ⟨fun h => ?_, fun h => d.le_degreeIdeal ℒ h hx⟩
  contrapose! hx₀
  simpa only [DirectSum.decompose_of_mem_same ℒ hx] using (d.mem_degreeIdeal_iff ℒ).mp h n hx₀

/-- The completed exponential sends negation to inversion. -/
@[simp]
theorem expToCompletion_neg (x : L) : d.expToCompletion ℒ (-x) = (d.expToCompletion ℒ x)⁻¹ := by
  refine CompletedGroup.ext fun k => ?_
  rw [projection_expToCompletion, map_neg, map_inv, projection_expToCompletion]
  exact BCHGroup.exp_neg _

/-- The completed exponential sends natural multiples to natural powers. -/
@[simp]
theorem expToCompletion_nsmul (n : ℕ) (x : L) :
    d.expToCompletion ℒ (n • x) = d.expToCompletion ℒ x ^ n := by
  refine CompletedGroup.ext fun k => ?_
  rw [projection_expToCompletion, map_nsmul, map_pow, projection_expToCompletion]
  exact BCHGroup.exp_nsmul _ _

/-- The completed exponential sends integer multiples to integer powers. -/
@[simp]
theorem expToCompletion_zsmul (n : ℤ) (x : L) :
    d.expToCompletion ℒ (n • x) = d.expToCompletion ℒ x ^ n := by
  refine CompletedGroup.ext fun k => ?_
  rw [projection_expToCompletion, map_zsmul, map_zpow, projection_expToCompletion]
  exact BCHGroup.exp_zsmul _ _

/-- At order `m ≤ k + l + 1`, the BCH commutator of two elements that become trivial at orders `k`
and `l` is trivial. -/
private theorem commutatorElement_eq_one {k l m : ℕ} (hk : k ≤ m) (hl : l ≤ m)
    (hm : m ≤ k + l + 1) {a b : BCHGroup (d.truncatedLie ℒ m)}
    (ha : BCHGroup.truncationMap d ℒ hk a = 1) (hb : BCHGroup.truncationMap d ℒ hl b = 1) :
    ⁅a, b⁆ = 1 := by
  rw [← MonoidHom.mem_ker, BCHGroup.ker_truncationMap] at ha hb
  have h : ⁅(d.truncationMap ℒ hk).ker.restrictScalars ℚ,
      (d.truncationMap ℒ hl).ker.restrictScalars ℚ⁆ = ⊥ := by
    simpa only [LieSubmodule.lie_eq_bot_iff, LieSubmodule.mem_restrictScalars] using
      d.lie_ker_truncationMap_eq_bot ℒ hk hl hm
  have hab := LieIdeal.commutator_bchSubgroup_le _ _ (Subgroup.commutator_mem_commutator ha hb)
  rw [LieSubalgebra.mem_bchSubgroup, LieIdeal.mem_toLieSubalgebra, h, LieSubmodule.mem_bot] at hab
  rw [← BCHGroup.exp_log ⁅a, b⁆, hab, BCHGroup.exp_zero]

/-- Commutators add degrees in the filtration of the completed BCH group:
`⁅F^a G, F^b G⁆ ≤ F^(a+b) G`. -/
theorem commutator_degreeFiltration_le (a b : ℕ) :
    ⁅CompletedGroup.degreeFiltration (d.bchTower ℒ) a,
        CompletedGroup.degreeFiltration (d.bchTower ℒ) b⁆ ≤
      CompletedGroup.degreeFiltration (d.bchTower ℒ) (a + b) := by
  rcases a with _ | k
  · simpa only [zero_add] using Subgroup.commutator_le_right _ _
  rcases b with _ | l
  · simpa only [add_zero] using Subgroup.commutator_le_left _ _
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [CompletedGroup.degreeFiltration_succ, MonoidHom.mem_ker] at hx hy
  rw [show k + 1 + (l + 1) = k + l + 1 + 1 by omega, CompletedGroup.degreeFiltration_succ,
    MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one d ℒ (by omega) (by omega) le_rfl
    ((BCHGroup.truncationMap_projection d ℒ _ x).trans hx)
    ((BCHGroup.truncationMap_projection d ℒ _ y).trans hy)

end PositiveDegrees

namespace GradedLieHom

variable {N M P R L L' L'' : Type*} [CommRing R] [SMul ℚ R]
  [AddCommMonoid N] [AddCommMonoid M] [AddCommMonoid P] [DecidableEq N] [DecidableEq M]
  [DecidableEq P] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  {d : PositiveDegrees N} {e : PositiveDegrees M} {p : PositiveDegrees P}
  {T : PositiveDegreeMap d e} {U : PositiveDegreeMap e p}
  {ℒ : N → Submodule R L} {ℳ : M → Submodule R L'} {ℋ : P → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading e ℳ] [IsPositiveGrading p ℋ]

/-- Truncated BCH maps commute with the BCH transitions of both towers. -/
private theorem truncationMap_map_truncatedMap (f : GradedLieHom T ℒ ℳ) {k l : ℕ} (h : k ≤ l)
    (a : BCHGroup (d.truncatedLie ℒ (T.modulus l))) :
    BCHGroup.truncationMap e ℳ h (BCHGroup.map ((f.truncatedMap l le_rfl).restrictScalars ℚ) a) =
      BCHGroup.map ((f.truncatedMap k le_rfl).restrictScalars ℚ)
        (BCHGroup.truncationMap d ℒ (T.monotone_modulus h) a) := by
  apply BCHGroup.log.injective
  simp only [BCHGroup.log_truncationMap, BCHGroup.log_map, LieHom.restrictScalars_apply]
  exact LieHom.congr_fun (f.truncationMap_comp_truncatedMap h) _

/-- Raising the source order of a truncated BCH map amounts to precomposing a BCH transition. -/
private theorem map_truncatedMap_truncationMap (f : GradedLieHom T ℒ ℳ) {k a b : ℕ}
    (ha : T.modulus k ≤ a) (hab : a ≤ b) (y : BCHGroup (d.truncatedLie ℒ b)) :
    BCHGroup.map ((f.truncatedMap k ha).restrictScalars ℚ) (BCHGroup.truncationMap d ℒ hab y) =
      BCHGroup.map ((f.truncatedMap k (ha.trans hab)).restrictScalars ℚ) y := by
  apply BCHGroup.log.injective
  simp only [BCHGroup.log_map, LieHom.restrictScalars_apply, BCHGroup.log_truncationMap]
  exact LieHom.congr_fun (f.truncatedMap_comp_truncationMap ha hab) _

/-- The homomorphism of completed BCH groups induced by a graded Lie homomorphism. -/
noncomputable def completedMap (f : GradedLieHom T ℒ ℳ) :
    d.completedBCHGroup ℒ →* e.completedBCHGroup ℳ :=
  let φ (k : ℕ) : BCHGroup (d.truncatedLie ℒ (T.modulus k)) →* BCHGroup (e.truncatedLie ℳ k) :=
    BCHGroup.map ((f.truncatedMap k le_rfl).restrictScalars ℚ)
  CompletedGroup.map (F := d.bchTower ℒ) (G := e.bchTower ℳ) T.modulusHom φ
    (PositiveDegrees.isCompatible_bchTower_iff.2 fun _ _ h a =>
      truncationMap_map_truncatedMap f h a)

/-- The order-`k` projection of `completedMap` is the BCH map of the truncated Lie map applied to
the projection of order `T.modulus k`. -/
@[simp]
theorem projection_completedMap (f : GradedLieHom T ℒ ℳ) (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    CompletedGroup.projection k (f.completedMap x) =
      BCHGroup.map ((f.truncatedMap k le_rfl).restrictScalars ℚ)
        (CompletedGroup.projection (T.modulus k) x) :=
  CompletedGroup.projection_map _ _ _ k x

/-- At each cutoff, taking logarithms of the projected completed map recovers the
induced map of Lie quotients. -/
theorem log_projection_completedMap (f : GradedLieHom T ℒ ℳ) (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    BCHGroup.log (CompletedGroup.projection k (f.completedMap x)) =
      f.truncatedMap k le_rfl (BCHGroup.log (CompletedGroup.projection (T.modulus k) x)) := by
  rw [projection_completedMap]
  exact (BCHGroup.log_map ((f.truncatedMap k le_rfl).restrictScalars ℚ) _).trans
    (LieHom.restrictScalars_apply _ _)

/-- Any source order at least `T.modulus k` computes the order-`k` projection of `completedMap`. -/
theorem projection_completedMap_of_le (f : GradedLieHom T ℒ ℳ) {k a : ℕ} (h : T.modulus k ≤ a)
    (x : d.completedBCHGroup ℒ) :
    CompletedGroup.projection k (f.completedMap x) =
      BCHGroup.map ((f.truncatedMap k h).restrictScalars ℚ) (CompletedGroup.projection a x) := by
  rw [projection_completedMap, ← BCHGroup.truncationMap_projection d ℒ h x]
  exact map_truncatedMap_truncationMap f le_rfl h _

/-- The completed map carries an exponential from the original Lie algebra to the
exponential of its image. -/
@[simp]
theorem completedMap_expToCompletion (f : GradedLieHom T ℒ ℳ) (x : L) :
    f.completedMap (d.expToCompletion ℒ x) = e.expToCompletion ℳ (f x) := by
  refine CompletedGroup.ext fun k => ?_
  rw [projection_completedMap, PositiveDegrees.projection_expToCompletion,
    BCHGroup.map_exp, PositiveDegrees.projection_expToCompletion]
  exact congrArg BCHGroup.exp (by
    simpa only [LieIdeal.mkQ_apply, LieHom.restrictScalars_apply] using
      (f.truncatedMap_mk k le_rfl x))

/-- The completed map depends only on the underlying Lie homomorphism, not on the degree map or its
cutoff modulus. -/
theorem completedMap_congr {T' : PositiveDegreeMap d e} (f : GradedLieHom T ℒ ℳ)
    (f' : GradedLieHom T' ℒ ℳ) (h : ∀ x, f x = f' x) : f.completedMap = f'.completedMap := by
  ext x : 1
  refine CompletedGroup.ext fun k => ?_
  rw [f.projection_completedMap_of_le (le_max_left (T.modulus k) (T'.modulus k)),
    f'.projection_completedMap_of_le (le_max_right (T.modulus k) (T'.modulus k))]
  have hmap : f.truncatedMap k (le_max_left (T.modulus k) (T'.modulus k)) =
      f'.truncatedMap k (le_max_right (T.modulus k) (T'.modulus k)) :=
    (d.degreeIdeal ℒ _).lieHom_qext fun y => by simp [LieIdeal.mkQ_apply, h]
  rw [hmap]

/-- The identity graded Lie homomorphism induces the identity of the completed BCH group. -/
@[simp]
theorem completedMap_id : (id (d := d) ℒ).completedMap = MonoidHom.id (d.completedBCHGroup ℒ) := by
  ext x : 1
  refine CompletedGroup.ext fun k => ?_
  rw [projection_completedMap_of_le _ (PositiveDegreeMap.id_modulus k).le, truncatedMap_id,
    LieHom.restrictScalars_id, BCHGroup.map_id]
  exact MonoidHom.id_apply _ _

/-- A graded endomorphism with identity underlying Lie map acts trivially on the completed
BCH group, independently of its cutoff modulus. -/
theorem completedMap_eq_id_of_toLieHom_eq_id {T : PositiveDegreeMap d d}
    (f : GradedLieHom T ℒ ℒ) (h : f.toLieHom = LieHom.id) :
    f.completedMap = MonoidHom.id (d.completedBCHGroup ℒ) := by
  refine (completedMap_congr f (id (d := d) ℒ) ?_).trans completedMap_id
  intro x
  simpa only [coe_toLieHom, LieHom.id_apply, id_apply] using LieHom.congr_fun h x

/-- The completed map of a composite is the composite of the completed maps. -/
theorem completedMap_comp (g : GradedLieHom U ℳ ℋ) (f : GradedLieHom T ℒ ℳ) :
    (g.comp f).completedMap = g.completedMap.comp f.completedMap := by
  ext x : 1
  refine CompletedGroup.ext fun k => ?_
  rw [(g.comp f).projection_completedMap_of_le (PositiveDegreeMap.comp_modulus U T k).le,
    truncatedMap_comp g f k le_rfl le_rfl, LieHom.restrictScalars_comp, BCHGroup.map_comp,
    MonoidHom.comp_apply]
  exact ((projection_completedMap g k _).trans
    (congrArg _ (projection_completedMap f (U.modulus k) x))).symm

/-- The completed map carries the filtration term of order `T.modulus k + 1` into the filtration
term of order `k + 1`. -/
theorem completedMap_mem_degreeFiltration (f : GradedLieHom T ℒ ℳ) (k : ℕ)
    {x : d.completedBCHGroup ℒ}
    (hx : x ∈ CompletedGroup.degreeFiltration (d.bchTower ℒ) (T.modulus k + 1)) :
    f.completedMap x ∈ CompletedGroup.degreeFiltration (e.bchTower ℳ) (k + 1) :=
  CompletedGroup.map_mem_degreeFiltration T.modulusHom _ _ k hx

/-- The completed map preserves finite support at each order. -/
theorem hasFiniteSupport_completedMap (f : GradedLieHom T ℒ ℳ) {ι : Type*}
    {x : ι → d.completedBCHGroup ℒ} (hx : CompletedGroup.HasFiniteSupport x) :
    CompletedGroup.HasFiniteSupport fun i => f.completedMap (x i) :=
  hx.map T.modulusHom _ _

/-- The completed map preserves ordered products of families with finite support at each
order. -/
theorem completedMap_orderedProd {ι : Type*} [LinearOrder ι] (f : GradedLieHom T ℒ ℳ)
    (x : ι → d.completedBCHGroup ℒ) (hx : CompletedGroup.HasFiniteSupport x) :
    f.completedMap (CompletedGroup.orderedProd x hx) =
      CompletedGroup.orderedProd (fun i => f.completedMap (x i))
        (f.hasFiniteSupport_completedMap hx) :=
  CompletedGroup.map_orderedProd T.modulusHom _ _ x hx

end GradedLieHom

end TauCeti
