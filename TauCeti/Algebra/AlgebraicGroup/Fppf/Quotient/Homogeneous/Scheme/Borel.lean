/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup

/-!
# Equivariant morphisms between quotients by overgroups of a Borel subgroup

Let `G` be a finite-type commutative Hopf algebra over an algebraically closed field `k`, with
affine group `Spec G`, also written `G` below. Let `B` be a Borel subgroup of `G` which is its
own normalizer on rational points: a rational point `g` with `g B g⁻¹ = B` lies in `B(k)`. Let
`P` and `Q` be closed subgroups containing `B`, and let `X` and `Y` be schemes representing the
homogeneous quotients `G/P` and `G/Q`, with actions of `G` making the projections from `G`
equivariant.

In the statements, `B`, `P` and `Q` are given by their defining Hopf ideals `B`, `I` and `J`.
The Hopf-ideal order is reversed: `I ≤ B` means `B ⊆ P`, and `J ≤ I` means `P ⊆ Q`.

Every `G`-equivariant morphism `X ⟶ Y` is `xP ↦ xgQ` for a rational point `g` with
`g⁻¹ P g ⊆ Q` (`CommHopfAlgCat.isModHom_iff_exists_eq_representedQuotientRightMul`). Here `B ⊆ P`,
so `g⁻¹ B g ⊆ Q`, and since `B` is self-normalizing this forces `g ∈ Q(k)`
(`HopfIdeal.IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_le`): the only point of
`G/Q` fixed by `B` is the base point `eQ`. Hence:

* an equivariant morphism `X ⟶ Y` exists exactly when `P ⊆ Q`, and it is then unique: the
  projection `fppfHomogeneousQuotientSchemeMap` induced by the inclusion;
* the only equivariant endomorphism of `X` is the identity;
* `X` and `Y` are equivariantly isomorphic exactly when `P = Q`.

The self-normalizing hypothesis holds for connected groups by Chevalley's normalizer theorem.
For reductive groups in characteristic zero it is
`TauCeti.reductiveCommHopfAlgProperty.mem_quotientPointsSubgroup_of_conjugate_eq_self`;
for the upper-triangular subgroup of `GLₙ₊₁` it is
`GeneralLinear.UpperTriangular.conjugate_eq_self_iff`.
No smoothness, reducedness or connectedness of `G`, `P` or `Q` is assumed.

## Main declarations

All declarations below are in the `TauCeti.HopfIdeal.IsBorelOverAlgClosed` namespace.

* `isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap`: the equivariant morphisms
  `X ⟶ Y` are the projections.
* `exists_isModHom_iff_le`: an equivariant morphism `X ⟶ Y` exists exactly when `P ⊆ Q`.
* `isModHom_iff_eq_id`: the identity is the only equivariant endomorphism of `X`.
* `exists_iso_isModHom_iff_eq`: `X` and `Y` are equivariantly isomorphic exactly when
  `P = Q`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 5.22 and Theorem 17.9(b).
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1 and §30.1.
* N. Bourbaki, *Groupes et algèbres de Lie*, Ch. IV, §2, no. 6.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CommHopfAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal.IsBorelOverAlgClosed

universe u

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B I J : HopfIdeal k G} (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
  (hN : ∀ g : WithConv (G →ₐ[k] k), B.conjugate g = B →
    g ∈ quotientPointsSubgroup G.obj B (CommAlgCat.of k k))
  (hIB : I ≤ B) (hJB : J ≤ B)
  {X Y : Over (Spec (CommRingCat.of k))}
  (eI : fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X)
  (eJ : fppfHomogeneousQuotient G.obj J ≅ CommAlgCat.pointsSheaf Y)
  [ModObj ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) X]
  [ModObj ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) Y]
  [IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection G.obj I eI)]
  [IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection G.obj J eJ)]
include hB hN

include hIB hJB in
/-- **Equivariant morphisms are projections.** Let `B` be a Borel subgroup of `G` which is its
own normalizer on rational points, and let `P ⊇ B` and `Q ⊇ B` be the closed subgroups cut out
by `I` and `J`. A morphism `f : G/P ⟶ G/Q` of representing schemes is `G`-equivariant exactly when
`P ⊆ Q` and `f` is the projection induced by this inclusion. In Hopf ideal order `P ⊆ Q` is
`J ≤ I`. -/
theorem isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap {f : X ⟶ Y} :
    IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) f ↔
      ∃ h : J ≤ I, f = fppfHomogeneousQuotientSchemeMap G.obj h eI eJ := by
  rw [isModHom_iff_exists_eq_representedQuotientRightMul eI eJ]
  constructor
  · rintro ⟨g, hg, rfl⟩
    -- The point `gQ` is fixed by `B ⊆ P`, so it is the base point `eQ`.
    obtain ⟨hJI, hgJ⟩ := (hB.conjugate_le_iff hN hIB hJB).mp hg
    refine ⟨hJI, ?_⟩
    rw [← representedQuotientRightMul_one eI eJ (by rwa [HopfIdeal.conjugate_one]),
      representedQuotientRightMul_eq_representedQuotientRightMul_iff, mul_one]
    exact inv_mem hgJ
  · rintro ⟨hJI, rfl⟩
    exact ⟨1, by rwa [HopfIdeal.conjugate_one], (representedQuotientRightMul_one eI eJ _).symm⟩

include hIB hJB eI eJ in
/-- **Existence of equivariant morphisms.** For the closed subgroups `P` and `Q` cut out by `I`
and `J`, both containing a self-normalizing Borel subgroup, there is a `G`-equivariant morphism
`G/P ⟶ G/Q` of representing schemes exactly when `P ⊆ Q`. In Hopf ideal order `P ⊆ Q` is
`J ≤ I`. -/
theorem exists_isModHom_iff_le :
    (∃ f : X ⟶ Y, IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) f) ↔
      J ≤ I := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hJI ↦ ⟨fppfHomogeneousQuotientSchemeMap G.obj hJI eI eJ,
    isModHom_fppfHomogeneousQuotientSchemeMap eI eJ hJI⟩⟩
  exact ((hB.isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap hN hIB hJB eI eJ).mp hf).1

include hIB eI in
/-- **Equivariant endomorphisms are trivial.** For the closed subgroup `P` cut out by `I`,
containing a self-normalizing Borel subgroup, the identity is the only `G`-equivariant
endomorphism of a scheme representing `G/P`. -/
theorem isModHom_iff_eq_id {f : X ⟶ X} :
    IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) f ↔ f = 𝟙 X := by
  rw [hB.isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap hN hIB hIB eI eI,
    exists_prop_of_true le_rfl, fppfHomogeneousQuotientSchemeMap_refl]

include hIB hJB eI eJ in
/-- **Equivariant isomorphisms.** For the closed subgroups `P` and `Q` cut out by `I` and `J`,
both containing a self-normalizing Borel subgroup, schemes representing `G/P` and `G/Q` are
`G`-equivariantly isomorphic exactly when `P = Q`, that is when `I = J`. -/
theorem exists_iso_isModHom_iff_eq :
    (∃ e : X ≅ Y,
        IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) e.hom) ↔
      I = J := by
  refine ⟨fun ⟨e, he⟩ ↦ le_antisymm ?_ ?_, fun hIJ ↦ ?_⟩
  · exact (hB.exists_isModHom_iff_le hN hJB hIB eJ eI).mp ⟨e.inv, inferInstance⟩
  · exact (hB.exists_isModHom_iff_le hN hIB hJB eI eJ).mp ⟨e.hom, he⟩
  · subst hIJ
    refine ⟨representedQuotientIso G.obj I eI eJ, ?_⟩
    rw [representedQuotientIso_hom]
    exact isModHom_fppfHomogeneousQuotientSchemeMap eI eJ le_rfl

end TauCeti.HopfIdeal.IsBorelOverAlgClosed
