/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.GroupTheory.Complement.Local
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Basic

/-!
# Levi decompositions of closed subgroups

Let `P` be a closed subgroup of a finite-type affine group `G` over a field `k`. A *Levi
decomposition* of `P` consists of two closed subgroups `N` and `M` of `P` such that `N` is smooth
and unipotent, `M` is connected and reductive, and, for every commutative `k`-algebra `A`, the group
`N(A)` is normal in `P(A)` and every `p ∈ P(A)` has a unique expression `p = n * m` with `n ∈ N(A)`
and `m ∈ M(A)`. In other words, `P` is the semidirect product `N ⋊ M`.

Closed subgroups are given by Hopf ideals of the coordinate algebra of `G`, so inclusions are
reversed: `N ⊆ P` reads `P ≤ N`. The points are taken in `G(A)`, so `n * m` is a product in `G(A)`
and neither `N` nor `M` has to be regarded as a subgroup of `P`. The comparison with the
scheme-level notion inside `P` is `TauCeti.HopfIdeal.isLeviDecomposition_iff_isComplement`: the
images of the Hopf ideals `N` and `M` in the coordinate algebra of `P` cut out a normal subgroup and
a complement of it.

## Main declarations

* `TauCeti.HopfIdeal.IsLeviDecomposition`: `N` and `M` form a Levi decomposition of `P`.
* `TauCeti.HopfIdeal.isLeviDecomposition_iff_isComplement`: the description by complements in `P`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.isLocalComplement_quotientPointsSubgroup`: on points, `M`
  is a complement of `N` in `P`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.sup_eq_augmentation`: `N` and `M` meet trivially.
* `TauCeti.HopfIdeal.IsLeviDecomposition.left_eq_augmentation_iff` and
  `TauCeti.HopfIdeal.IsLeviDecomposition.right_eq_augmentation_iff`: one part is trivial if and only
  if the other is `P`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.coinvariantsIso`: the isomorphism between `P ⧸ N` and `M`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.conjugate` and
  `TauCeti.HopfIdeal.isLeviDecomposition_conjugate_iff`: Levi decompositions are stable under
  conjugation by rational points.
* `TauCeti.HopfIdeal.isLeviDecomposition_augmentation_self` and
  `TauCeti.HopfIdeal.isLeviDecomposition_self_augmentation`: reductive and unipotent subgroups.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.13, p. 11.
* G. J. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §3.1.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P N M : HopfIdeal k G}

/-- **Levi decompositions.** The closed subgroups cut out by `N` and `M` form a Levi decomposition
of the closed subgroup cut out by `P`: they are contained in it, `N` is smooth and unipotent, `M` is
connected and reductive, and over every commutative algebra `A` the points of `N` are normal in
those of `P`, and every point of `P` is uniquely a product `n * m` of points of `N` and of `M`. -/
structure IsLeviDecomposition (P N M : HopfIdeal k G) : Prop where
  /-- `N` is contained in `P`. -/
  le_left : P ≤ N
  /-- `M` is contained in `P`. -/
  le_right : P ≤ M
  /-- `N` is smooth and unipotent. -/
  smoothUnipotent :
    smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G N)
  /-- `M` is connected and reductive. -/
  reductive : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G M)
  /-- `N(A)` is normal in `P(A)`. -/
  normal (A : CommAlgCat.{u} k) :
    ((CommHopfAlgCat.quotientPointsSubgroup G.obj N A).subgroupOf
      (CommHopfAlgCat.quotientPointsSubgroup G.obj P A)).Normal
  /-- Every point of `P` is in a unique way a product of a point of `N` and a point of `M`. -/
  existsUnique_mul_eq (A : CommAlgCat.{u} k) :
    ∀ p ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj P A,
      ∃! x : HopfAlgebra.points (R := k) (H := G) A × HopfAlgebra.points (R := k) (H := G) A,
        x.1 ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj N A ∧
          x.2 ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj M A ∧ x.1 * x.2 = p

/-- **Levi decompositions as complements.** Two closed subgroups `N` and `M` of `P`, smooth
unipotent and connected reductive, form a Levi decomposition of `P` if and only if, as closed
subgroups of `P`, `N` is normal and `M` is a complement of `N`. -/
theorem isLeviDecomposition_iff_isComplement :
    P.IsLeviDecomposition N M ↔ P ≤ N ∧ P ≤ M ∧
      smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G N) ∧
      reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G M) ∧
      (N.map (CommHopfAlgCat.mkQuotient G.obj P).hom).IsNormal ∧
      (N.map (CommHopfAlgCat.mkQuotient G.obj P).hom).IsComplement
        (M.map (CommHopfAlgCat.mkQuotient G.obj P).hom) := by
  let r := CommHopfAlgCat.mkQuotient G.obj P
  have hr : Function.Surjective r.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  -- Over each `A`, the group `P(A)` is the image of the points of the coordinate algebra of `P`.
  have hinj (A : CommAlgCat.{u} k) := BialgHom.mapDomain_injective_of_surjective (A := A) r.hom hr
  have hrange (A : CommAlgCat.{u} k) : (BialgHom.mapDomain (A := A) r.hom).range =
      CommHopfAlgCat.quotientPointsSubgroup G.obj P A :=
    SetLike.coe_injective (G.obj.range_mapDomain_mkQuotient P)
  have hcomap (I : HopfIdeal k G) (A : CommAlgCat.{u} k) :=
    CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap r I A
  have hle {I : HopfIdeal k G} (hI : P ≤ I) (A : CommAlgCat.{u} k) :
      CommHopfAlgCat.quotientPointsSubgroup G.obj I A ≤
        (BialgHom.mapDomain (A := A) r.hom).range :=
    (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj hI A).trans_eq (hrange A).symm
  have hnormal : (N.map r.hom).IsNormal ↔
      ∀ A : CommAlgCat.{u} k, ((CommHopfAlgCat.quotientPointsSubgroup G.obj N A).subgroupOf
        (CommHopfAlgCat.quotientPointsSubgroup G.obj P A)).Normal := by
    rw [CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
    refine forall_congr' fun A ↦ ?_
    rw [hcomap, ← hrange, ← Subgroup.normal_comap_iff_of_surjective
      (BialgHom.mapDomain (A := A) r.hom).rangeRestrict_surjective, Subgroup.subgroupOf,
      Subgroup.comap_comap, MonoidHom.subtype_comp_rangeRestrict]
  constructor
  · intro h
    refine ⟨h.le_left, h.le_right, h.smoothUnipotent, h.reductive, hnormal.mpr h.normal,
      isComplement_of_isComplement'_quotientPointsSubgroup fun A ↦ ?_⟩
    have := ((Subgroup.isComplement'_comap_iff_existsUnique (hinj A) (hle h.le_left A)
      (hle h.le_right A)).mpr (hrange A ▸ h.existsUnique_mul_eq A)).symm
    rwa [← hcomap, ← hcomap] at this
  · rintro ⟨hPN, hPM, hN, hM, hNn, hNM⟩
    refine ⟨hPN, hPM, hN, hM, hnormal.mp hNn, fun A ↦ ?_⟩
    have := hNM.isComplement'_quotientPointsSubgroup
      (hNn.toIdeal_eq_span_coinvariants_counit_eq_zero) A
    rw [← hrange A]
    refine (Subgroup.isComplement'_comap_iff_existsUnique (hinj A) (hle hPN A) (hle hPM A)).mp
      (Subgroup.IsComplement'.symm ?_)
    rwa [← hcomap, ← hcomap]

namespace IsLeviDecomposition

/-- For a Levi decomposition `P = N ⋊ M`, the group `M(A)` is a complement of `N(A)` in `P(A)`, as
subgroups of `G(A)`. -/
theorem isLocalComplement_quotientPointsSubgroup (h : P.IsLeviDecomposition N M)
    (A : CommAlgCat.{u} k) :
    (CommHopfAlgCat.quotientPointsSubgroup G.obj N A).IsLocalComplement
      (CommHopfAlgCat.quotientPointsSubgroup G.obj M A)
      (CommHopfAlgCat.quotientPointsSubgroup G.obj P A) := by
  have hN := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_left A
  refine ⟨(Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_,
    (sup_le hN (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_right A)).antisymm
      fun p hp ↦ ?_⟩
  · -- `x * 1 = 1 * x` are two factorizations of `x`.
    exact congrArg Prod.fst ((h.existsUnique_mul_eq A x (hN hx.1)).unique (y₁ := (x, 1))
      (y₂ := (1, x)) ⟨hx.1, one_mem _, mul_one x⟩ ⟨one_mem _, hx.2, one_mul x⟩)
  · obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A p hp
    exact Subgroup.mul_mem_sup hn hm

/-- For a Levi decomposition `P = N ⋊ M`, the group `P(A)` normalises `N(A)` in `G(A)`. -/
theorem quotientPointsSubgroup_le_normalizer (h : P.IsLeviDecomposition N M)
    (A : CommAlgCat.{u} k) :
    CommHopfAlgCat.quotientPointsSubgroup G.obj P A ≤ Subgroup.normalizer
      (CommHopfAlgCat.quotientPointsSubgroup G.obj N A : Set (HopfAlgebra.points (R := k) A)) :=
  have := h.normal A
  Subgroup.le_normalizer_of_normal_subgroupOf
    (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_left A)

/-- The unipotent part of a Levi decomposition of `P` is normal in `P`, as a closed subgroup. -/
theorem isNormal_map_mkQuotient (h : P.IsLeviDecomposition N M) :
    (N.map (CommHopfAlgCat.mkQuotient G.obj P).hom).IsNormal :=
  (isLeviDecomposition_iff_isComplement.mp h).2.2.2.2.1

/-- The reductive part of a Levi decomposition of `P` is a complement of the unipotent part in
`P`. -/
theorem isComplement_map_mkQuotient (h : P.IsLeviDecomposition N M) :
    (N.map (CommHopfAlgCat.mkQuotient G.obj P).hom).IsComplement
      (M.map (CommHopfAlgCat.mkQuotient G.obj P).hom) :=
  (isLeviDecomposition_iff_isComplement.mp h).2.2.2.2.2

/-- **The Levi quotient.** For a Levi decomposition `P = N ⋊ M`, the composite `M → P → P ⧸ N` is an
isomorphism of affine groups. This is the isomorphism of coordinate Hopf algebras it induces. -/
noncomputable def coinvariantsIso (h : P.IsLeviDecomposition N M) :
    CommHopfAlgCat.coinvariants h.isNormal_map_mkQuotient ≅ CommHopfAlgCat.quotient G.obj M :=
  h.isComplement_map_mkQuotient.coinvariantsIso h.isNormal_map_mkQuotient ≪≫
    ((CommHopfAlgCat.mkQuotient G.obj P).quotientIsoQuotientQuotient rfl h.le_right).symm

/-- The isomorphism `M ≅ P ⧸ N` is the composite `M → P → P ⧸ N`. -/
@[simp]
theorem coinvariantsIso_hom (h : P.IsLeviDecomposition N M) :
    h.coinvariantsIso.hom = CommHopfAlgCat.coinvariantsι h.isNormal_map_mkQuotient ≫
      CommHopfAlgCat.quotientMapOfLe G.obj h.le_right := by
  rw [coinvariantsIso, Iso.trans_hom, Iso.symm_hom, Iso.comp_inv_eq,
    IsComplement.coinvariantsIso_hom, Category.assoc]
  congr 1
  refine CommHopfAlgCat.mkQuotient_hom_ext ?_
  rw [← Category.assoc, CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe,
    CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoQuotientQuotient_hom]

/-- The composite `P ⧸ N → M → P → P ⧸ N` is the identity: a Levi decomposition gives a section of
the projection `P → P ⧸ N`. -/
@[reassoc (attr := simp)]
theorem coinvariantsι_comp_quotientMapOfLe_comp_coinvariantsIso_inv
    (h : P.IsLeviDecomposition N M) :
    CommHopfAlgCat.coinvariantsι h.isNormal_map_mkQuotient ≫
      CommHopfAlgCat.quotientMapOfLe G.obj h.le_right ≫ h.coinvariantsIso.inv = 𝟙 _ := by
  rw [← Category.assoc, ← h.coinvariantsIso_hom, Iso.hom_inv_id]

/-- The composite `M → P → P ⧸ N → M` is the identity: the reductive part is a retract of `P`. -/
@[reassoc (attr := simp)]
theorem coinvariantsIso_inv_comp_coinvariantsι_comp_quotientMapOfLe
    (h : P.IsLeviDecomposition N M) :
    h.coinvariantsIso.inv ≫ CommHopfAlgCat.coinvariantsι h.isNormal_map_mkQuotient ≫
      CommHopfAlgCat.quotientMapOfLe G.obj h.le_right = 𝟙 _ := by
  rw [← h.coinvariantsIso_hom, Iso.inv_hom_id]

/-- The two parts of a Levi decomposition meet trivially: their Hopf ideals generate the
augmentation ideal. -/
theorem sup_eq_augmentation (h : P.IsLeviDecomposition N M) : N ⊔ M = augmentation k G := by
  have hsup := h.isComplement_map_mkQuotient.sup_eq_augmentation
  rw [← map_sup, CommHopfAlgCat.hom_mkQuotient] at hsup
  refine (comapOfSurjective_map_mkBialgHom (h.le_left.trans le_sup_left)).symm.trans ?_
  rw [hsup, comapOfSurjective_augmentation]

/-- The unipotent part of a Levi decomposition of `P` is trivial if and only if the reductive part
is `P`. -/
theorem left_eq_augmentation_iff (h : P.IsLeviDecomposition N M) :
    N = augmentation k G ↔ M = P := by
  refine ⟨fun hN ↦ h.le_right.antisymm' ?_, fun hM ↦ ?_⟩
  · refine (le_iff_forall_quotientPointsSubgroup_le (H := G.obj) _ _).mpr fun A p hp ↦ ?_
    obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A p hp
    rw [hN] at hn
    rwa [CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj A hn, one_mul]
  · rw [← h.sup_eq_augmentation, hM, sup_eq_left.mpr h.le_left]

/-- The reductive part of a Levi decomposition of `P` is trivial if and only if the unipotent part
is `P`. -/
theorem right_eq_augmentation_iff (h : P.IsLeviDecomposition N M) :
    M = augmentation k G ↔ N = P := by
  refine ⟨fun hM ↦ h.le_left.antisymm' ?_, fun hN ↦ ?_⟩
  · refine (le_iff_forall_quotientPointsSubgroup_le (H := G.obj) _ _).mpr fun A p hp ↦ ?_
    obtain ⟨⟨n, m⟩, ⟨hn, hm, rfl⟩, -⟩ := h.existsUnique_mul_eq A p hp
    rw [hM] at hm
    rwa [CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj A hm, mul_one]
  · rw [← h.sup_eq_augmentation, hN, sup_eq_right.mpr h.le_right]

/-- **Conjugation of Levi decompositions.** If `P = N ⋊ M`, then
`g P g⁻¹ = g N g⁻¹ ⋊ g M g⁻¹` for every rational point `g`. -/
theorem conjugate (h : P.IsLeviDecomposition N M) (g : WithConv (G →ₐ[k] k)) :
    (P.conjugate g).IsLeviDecomposition (N.conjugate g) (M.conjugate g) where
  le_left := conjugate_mono g h.le_left
  le_right := conjugate_mono g h.le_right
  smoothUnipotent := (smoothUnipotentCommHopfAlgProperty k).prop_of_iso
    (N.quotientConjugationIso _ g rfl).symm h.smoothUnipotent
  reductive := (reductiveCommHopfAlgProperty k).prop_of_iso
    (M.quotientConjugationIso _ g rfl).symm h.reductive
  normal A := by
    have hPN := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_left A
    have hn := (Subgroup.normal_subgroupOf_iff hPN).mp (h.normal A)
    refine (Subgroup.normal_subgroupOf_iff (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
      (conjugate_mono g h.le_left) A)).mpr fun n p hn' hp ↦ ?_
    rw [← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate]
      at hn' hp ⊢
    convert hn _ _ hn' hp using 1
    group
  existsUnique_mul_eq A p hp := by
    -- Conjugating by `c`, the image of `g`, matches the factorizations of `p` with those of
    -- `c⁻¹ * p * c`.
    let c := MulAut.conj (HopfAlgebra.extendPoint G.obj A g)⁻¹
    have hmem (I : HopfIdeal k G) (x : HopfAlgebra.points (R := k) (H := G) A) :
        x ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (I.conjugate g) A ↔
          c x ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I A := by
      rw [← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate,
        MulAut.conj_apply, inv_inv]
    refine ((c.toEquiv.prodCongr c.toEquiv).existsUnique_congr fun {x} ↦ ?_).mpr
      (h.existsUnique_mul_eq A (c p) ((hmem P p).mp hp))
    rw [hmem, hmem, ← c.injective.eq_iff (a := x.1 * x.2), map_mul,
      Equiv.prodCongr_apply, Prod.map, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]

end IsLeviDecomposition

/-- Conjugation by a rational point preserves and reflects Levi decompositions. -/
@[simp]
theorem isLeviDecomposition_conjugate_iff (g : WithConv (G →ₐ[k] k)) :
    (P.conjugate g).IsLeviDecomposition (N.conjugate g) (M.conjugate g) ↔
      P.IsLeviDecomposition N M :=
  ⟨fun h ↦ by simpa only [conjugate_inv_conjugate] using h.conjugate g⁻¹, fun h ↦ h.conjugate g⟩

/-- A connected reductive closed subgroup is its own Levi decomposition: the unipotent part is
trivial. -/
theorem isLeviDecomposition_augmentation_self
    (hP : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P)) :
    P.IsLeviDecomposition (augmentation k G) P where
  le_left := le_augmentation k G P
  le_right := le_rfl
  smoothUnipotent := (isUnipotentRadicalCandidate_augmentation G).smoothUnipotent
  reductive := hP
  normal A := by
    refine (Subgroup.normal_subgroupOf_iff
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj (le_augmentation k G P) A)).mpr
        fun n p hn _ ↦ ?_
    rw [CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj A hn, mul_one,
      mul_inv_cancel]
    exact one_mem _
  existsUnique_mul_eq A p hp := by
    refine ⟨(1, p), ⟨one_mem _, hp, one_mul p⟩, ?_⟩
    rintro ⟨n, m⟩ ⟨hn, -, rfl⟩
    obtain rfl := CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj A hn
    rw [one_mul]

/-- A smooth unipotent closed subgroup is its own Levi decomposition: the reductive part is
trivial. -/
theorem isLeviDecomposition_self_augmentation
    (hP : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P)) :
    P.IsLeviDecomposition P (augmentation k G) where
  le_left := le_rfl
  le_right := le_augmentation k G P
  smoothUnipotent := hP
  reductive := (torusCommHopfAlgProperty_quotient_augmentation G).reductive
  normal A := by
    rw [Subgroup.subgroupOf_self]
    infer_instance
  existsUnique_mul_eq A p hp := by
    refine ⟨(p, 1), ⟨hp, one_mem _, mul_one p⟩, ?_⟩
    rintro ⟨n, m⟩ ⟨-, hm, rfl⟩
    obtain rfl := CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj A hm
    rw [mul_one]

end TauCeti.HopfIdeal
