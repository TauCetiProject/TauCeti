/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Characteristic

/-!
# Unipotent radicals of closed subgroups

For a closed subgroup `B` of a finite-type affine group `G` over a field,
`HopfIdeal.unipotentRadical` cuts out the unipotent radical `R_u(B)` as a closed subgroup of `G`:
it is the inverse image in `O(G)` of the defining ideal of the unipotent radical of `O(B)`. Its
quotient coordinate algebra is canonically isomorphic to the coordinate algebra of the unipotent
radical computed inside `B`, so it is connected, smooth and unipotent, and it is contained in `B`.

Conjugating `B` by a rational point `g` conjugates its unipotent radical:
`R_u(gBg⁻¹) = g R_u(B) g⁻¹`, an equality of closed subgroup schemes. This is the form in which the
unipotent radical of a Borel subgroup enters the definition of horospherical subgroups.

## Main declarations

* `TauCeti.HopfIdeal.unipotentRadical`: the unipotent radical of a closed subgroup, as a closed
  subgroup of the ambient group.
* `TauCeti.HopfIdeal.unipotentRadicalQuotientIso`: its coordinate algebra is that of the unipotent
  radical of the subgroup.
* `TauCeti.HopfIdeal.unipotentRadical_eq_self_iff` and
  `TauCeti.HopfIdeal.unipotentRadical_eq_augmentation_iff`: when `R_u(B)` is `B` or trivial.
* `TauCeti.HopfIdeal.normalizer_unipotentRadical_le`: `B` normalises `R_u(B)`.
* `TauCeti.HopfIdeal.unipotentRadical_le_unipotentRadical_iff`: for closed subgroups `P ⊆ Q`, one
  has `R_u(Q) ⊆ R_u(P)` if and only if `R_u(Q) ⊆ P`.
* `TauCeti.HopfIdeal.lie_mem_lieSubalgebra_unipotentRadical`: `[Lie B, Lie R_u(B)] ⊆ Lie R_u(B)`.
* `TauCeti.HopfIdeal.unipotentRadical_conjugate`: `R_u(gBg⁻¹) = g R_u(B) g⁻¹`.
* `TauCeti.HopfIdeal.unipotentRadical_baseChangeHopfIdeal_le`: `R_u(B)_K ⊆ R_u(B_K)` for a field
  extension `K`.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_le_stabilizer_unipotentRadical`: the rational points of
  `B` normalize `R_u(B)` as a closed subgroup.
* `TauCeti.HopfIdeal.unipotentRadicalPoints_eq_bot`: the group of rational points of a trivial
  unipotent radical is trivial.
* `TauCeti.HopfIdeal.normal_unipotentRadicalPoints_subgroupOf` and
  `TauCeti.HopfIdeal.unipotentRadicalPoints_conjugate`: the rational points of `R_u(B)` are normal
  in those of `B`, and compatible with conjugation.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 6.42 and §§6.45--6.46.
* The construction and the conjugation law follow `TauCeti.HopfIdeal.identityComponent` and
  `TauCeti.HopfIdeal.identityComponent_conjugate`; conjugation uses
  `TauCeti.FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal`.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

noncomputable section

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The defining Hopf ideal of the unipotent radical `R_u(B)` of a closed subgroup `B`, viewed as
a closed subgroup of the ambient group: the inverse image in `O(G)` of the defining ideal of the
unipotent radical of the coordinate algebra `O(B)`. -/
def unipotentRadical (B : HopfIdeal k G) : HopfIdeal k G :=
  (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient G B)).comapOfSurjective
      (CommHopfAlgCat.mkQuotient G.obj B).hom (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- The unipotent radical of a closed subgroup `B` is cut out by the inverse image of the defining
ideal of the unipotent radical of `O(B)`. -/
theorem unipotentRadical_def (B : HopfIdeal k G) :
    B.unipotentRadical = (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient G B)).comapOfSurjective
        (CommHopfAlgCat.mkQuotient G.obj B).hom (CommHopfAlgCat.mkQuotient_surjective _ _) :=
  (rfl)

/-- A function vanishes on `R_u(B)` exactly when its restriction to `B` vanishes on the unipotent
radical of `B`. -/
@[simp]
theorem mem_unipotentRadical (B : HopfIdeal k G) (x : G) :
    x ∈ B.unipotentRadical ↔
      (CommHopfAlgCat.mkQuotient G.obj B).hom x ∈
        FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient G B) := by
  rw [unipotentRadical, mem_comapOfSurjective]

/-- The unipotent radical of `B` is contained in `B`. The inequality is reversed on defining
ideals. -/
theorem le_unipotentRadical (B : HopfIdeal k G) : B ≤ B.unipotentRadical := by
  rw [unipotentRadical]
  exact CommHopfAlgCat.le_comapOfSurjective_mkQuotient _

/-- The coordinate algebra of `R_u(B)` computed inside `G` is that of the unipotent radical of the
coordinate algebra of `B`. -/
def unipotentRadicalQuotientIso (B : HopfIdeal k G) :
    FiniteTypeCommHopfAlgCat.quotient G B.unipotentRadical ≅
      FiniteTypeCommHopfAlgCat.unipotentRadical (FiniteTypeCommHopfAlgCat.quotient G B) :=
  ObjectProperty.isoMk _ <|
    (CommHopfAlgCat.mkQuotient G.obj B).quotientIsoOfSurjective
      (CommHopfAlgCat.mkQuotient_surjective _ _)
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G B))

/-- The comparison of the two coordinate algebras of `R_u(B)` respects restriction of functions
from the ambient group. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_unipotentRadicalQuotientIso_hom (B : HopfIdeal k G) :
    FiniteTypeCommHopfAlgCat.mkQuotient G B.unipotentRadical ≫
        B.unipotentRadicalQuotientIso.hom =
      FiniteTypeCommHopfAlgCat.mkQuotient G B ≫
        FiniteTypeCommHopfAlgCat.unipotentRadicalCoordinateMap
          (FiniteTypeCommHopfAlgCat.quotient G B) := by
  rw [FiniteTypeCommHopfAlgCat.unipotentRadicalCoordinateMap_def]
  apply ObjectProperty.hom_ext
  exact (CommHopfAlgCat.mkQuotient G.obj B).mkQuotient_comp_quotientIsoOfSurjective_hom _ _

/-- The unipotent radical of a closed subgroup is geometrically connected. -/
theorem geometricallyConnected_unipotentRadical (B : HopfIdeal k G) :
    geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G B.unipotentRadical).obj :=
  (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
    ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k) (_root_.CommHopfAlgCat.{u} k)).mapIso
      B.unipotentRadicalQuotientIso.symm)
    (FiniteTypeCommHopfAlgCat.geometricallyConnected_unipotentRadical _)

/-- The unipotent radical of a closed subgroup is smooth and geometrically unipotent. -/
theorem smoothUnipotent_unipotentRadical (B : HopfIdeal k G) :
    smoothUnipotentCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G B.unipotentRadical) :=
  (smoothUnipotentCommHopfAlgProperty k).prop_of_iso B.unipotentRadicalQuotientIso.symm
    (FiniteTypeCommHopfAlgCat.smoothUnipotent_unipotentRadical _)

/-- A closed subgroup `B` is its own unipotent radical if and only if it is geometrically connected,
smooth and unipotent. -/
@[simp]
theorem unipotentRadical_eq_self_iff {B : HopfIdeal k G} :
    B.unipotentRadical = B ↔
      geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G B).obj ∧
        smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G B) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · simpa only [h] using B.geometricallyConnected_unipotentRadical
  · simpa only [h] using B.smoothUnipotent_unipotentRadical
  · ext x
    rw [mem_unipotentRadical,
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_bot_iff _).mpr h, mem_bot,
      CommHopfAlgCat.mkQuotient_eq_zero_iff]

/-- The unipotent radical of a closed subgroup `B` is trivial in the ambient group if and only if it
is trivial in `B`. -/
@[simp]
theorem unipotentRadical_eq_augmentation_iff {B : HopfIdeal k G} :
    B.unipotentRadical = augmentation k G ↔
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient G B) =
        augmentation k (FiniteTypeCommHopfAlgCat.quotient G B) := by
  have hr := CommHopfAlgCat.mkQuotient_surjective G.obj B
  rw [unipotentRadical_def, ← comapOfSurjective_augmentation _ hr]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa only [map_comapOfSurjective] using
    congr(HopfIdeal.map $h (CommHopfAlgCat.mkQuotient G.obj B).hom)

/-- The unipotent radical of a closed subgroup is smooth, as an instance on the quotient
coordinate algebra. -/
instance smooth_quotient_unipotentRadical (B : HopfIdeal k G) :
    Algebra.Smooth k (G ⧸ B.unipotentRadical.toIdeal) :=
  ((smoothUnipotentCommHopfAlgProperty_iff k _).mp B.smoothUnipotent_unipotentRadical).1

/-- A closed subgroup `B` normalises its unipotent radical: `B ⊆ N_G(R_u(B))`. The inclusion is
reversed on defining ideals. -/
theorem normalizer_unipotentRadical_le (B : HopfIdeal k G) : B.unipotentRadical.normalizer ≤ B := by
  refine normalizer_le_of_isNormal_map B.le_unipotentRadical ?_
  rw [unipotentRadical_def, map_comapOfSurjective]
  exact FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal _

/-- **Unipotent radicals of nested closed subgroups.** For closed subgroups `P ⊆ Q`, the unipotent
radical of `Q` is contained in that of `P` if and only if it is contained in `P`. Here `I` cuts out
`P` and `J` cuts out `Q`. -/
theorem unipotentRadical_le_unipotentRadical_iff {I J : HopfIdeal k G} (hJI : J ≤ I) :
    I.unipotentRadical ≤ J.unipotentRadical ↔ I ≤ J.unipotentRadical := by
  refine ⟨I.le_unipotentRadical.trans, fun hIR ↦ ?_⟩
  -- `R_u(Q)` is normal in `P` because it is normal in `Q`.
  have hcandidate := IsUnipotentRadicalCandidate.of_isNormal_map_mkQuotient hIR
    (isNormal_map_of_normalizer_le (J.normalizer_unipotentRadical_le.trans hJI))
    J.geometricallyConnected_unipotentRadical J.smoothUnipotent_unipotentRadical
  -- So the unipotent radical of `P` contains it.
  rw [unipotentRadical_def I, ← comapOfSurjective_map_mkBialgHom hIR]
  exact comapOfSurjective_mono _ (CommHopfAlgCat.mkQuotient_surjective _ _)
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le _ _ hcandidate)

/-- The Lie algebra of the unipotent radical of a closed subgroup `B` is stable under brackets
with the Lie algebra of `B`. -/
theorem lie_mem_lieSubalgebra_unipotentRadical {B : HopfIdeal k G}
    {x y : Derivation k G (Bialgebra.CounitAlgebra k G k)} (hx : x ∈ B.lieSubalgebra (B := k))
    (hy : y ∈ B.unipotentRadical.lieSubalgebra (B := k)) :
    ⁅x, y⁆ ∈ B.unipotentRadical.lieSubalgebra (B := k) := by
  rw [unipotentRadical_def] at hy ⊢
  rw [← kerOfSurjective_mkBialgHom B] at hx
  have hN := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient G B)
  exact hN.lie_mem_lieSubalgebra_comapOfSurjective _ _ hx hy

/-- **Unipotent radicals of conjugate subgroups.** Conjugating a closed subgroup `B` by a
rational point `g` conjugates its unipotent radical: `R_u(gBg⁻¹) = g R_u(B) g⁻¹`. -/
@[simp]
theorem unipotentRadical_conjugate (B : HopfIdeal k G) (g : WithConv (G →ₐ[k] k)) :
    (B.conjugate g).unipotentRadical = B.unipotentRadical.conjugate g := by
  ext x
  -- Transport membership along the coordinate isomorphism `O(gBg⁻¹) ≅ O(B)`, which carries
  -- one unipotent radical onto the other.
  rw [mem_unipotentRadical, mem_conjugate, mem_unipotentRadical,
    ← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal
      (B.quotientConjugationIso (B.conjugate g) g rfl),
    mem_comapOfSurjective, quotientConjugationIso_hom_apply]
  simp only [ConcreteCategory.hom_ofHom, Bialgebra.Quotient.mkBialgHom_apply,
    quotientConjugationEquiv_mk]

/-- The base change of the unipotent radical of `B` to a field extension `K` is contained in the
unipotent radical of `B_K`. The inclusion is reversed on defining ideals. -/
theorem unipotentRadical_baseChangeHopfIdeal_le {K : Type u} [Field K] [Algebra k K]
    (B : HopfIdeal k G) :
    unipotentRadical (G := FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) B) ≤
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) B.unipotentRadical := by
  let e : FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) B) ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.quotient G B) :=
    ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) B)
  rw [unipotentRadical_def, unipotentRadical_def,
    CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective,
    ← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal e]
  refine (comapOfSurjective_mono _ _ (comapOfSurjective_mono _ _
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_baseChange_le _))).trans_eq ?_
  ext x
  simp only [mem_comapOfSurjective]
  -- `e` is by definition the isomorphism `quotientBaseChangeIso` of the underlying Hopf algebras
  exact iff_of_eq (congrArg (· ∈ _) (CommHopfAlgCat.quotientBaseChangeIso_hom_apply B x))

/-! ### Rational points -/

/-- The group of rational points of the unipotent radical `R_u(B)` of the closed subgroup `B` cut
out by a Hopf ideal, as a subgroup of the rational points of the ambient group. -/
abbrev unipotentRadicalPoints (B : HopfIdeal k G) :
    Subgroup (WithConv (G →ₐ[k] k)) :=
  CommHopfAlgCat.quotientPointsSubgroup G.obj B.unipotentRadical (CommAlgCat.of k k)

/-- The rational points of `R_u(B)` are rational points of `B`. -/
theorem unipotentRadicalPoints_le (B : HopfIdeal k G) :
    B.unipotentRadicalPoints ≤
      CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k) :=
  CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj B.le_unipotentRadical _

/-- If the unipotent radical of `B` is trivial, for instance because `B` is reductive, then its
group of rational points is trivial. -/
theorem unipotentRadicalPoints_eq_bot {B : HopfIdeal k G}
    (hB : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G B) =
      augmentation k (FiniteTypeCommHopfAlgCat.quotient G B)) :
    B.unipotentRadicalPoints = ⊥ := by
  rw [unipotentRadicalPoints, unipotentRadical_def, hB, comapOfSurjective_augmentation]
  ext g
  rw [Subgroup.mem_bot]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff _ _ g

/-- The rational points of a closed subgroup `B` normalize its unipotent radical `R_u(B)` as a
closed subgroup. -/
theorem quotientPointsSubgroup_le_stabilizer_unipotentRadical (B : HopfIdeal k G) :
    CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k) ≤
      MulAction.stabilizer (WithConv (G →ₐ[k] k)) B.unipotentRadical := fun g hg ↦ by
  rw [mem_stabilizer_iff_conjugate_eq_self, ← unipotentRadical_conjugate,
    conjugate_eq_self_of_mem_quotientPointsSubgroup B hg]

/-- The rational points of a closed subgroup `B` normalize the rational points of its unipotent
radical. -/
theorem quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints (B : HopfIdeal k G) :
    CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k) ≤
      Subgroup.normalizer (B.unipotentRadicalPoints : Set (WithConv (G →ₐ[k] k))) := fun g hg ↦
  mem_normalizer_quotientPointsSubgroup_of_conjugate_eq_self _ g <|
    mem_stabilizer_iff_conjugate_eq_self.mp
      (B.quotientPointsSubgroup_le_stabilizer_unipotentRadical hg)

/-- The rational points of `R_u(B)` form a normal subgroup of the rational points of `B`. -/
instance normal_unipotentRadicalPoints_subgroupOf (B : HopfIdeal k G) :
    (B.unipotentRadicalPoints.subgroupOf
      (CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k))).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer B.unipotentRadicalPoints_le).mpr
    B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints

open scoped Pointwise in
/-- The rational points of `R_u(gBg⁻¹)` are the conjugates by `g` of those of `R_u(B)`. -/
@[simp]
theorem unipotentRadicalPoints_conjugate (B : HopfIdeal k G) (g : WithConv (G →ₐ[k] k)) :
    (B.conjugate g).unipotentRadicalPoints = MulAut.conj g • B.unipotentRadicalPoints := by
  rw [unipotentRadicalPoints, unipotentRadical_conjugate]
  exact (CommHopfAlgCat.quotientPointsSubgroup_conjugate B.unipotentRadical g _).trans
    (by rw [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply])

end

end TauCeti.HopfIdeal
