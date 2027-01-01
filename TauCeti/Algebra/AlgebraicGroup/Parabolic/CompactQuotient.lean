/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Topology
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Projectivity
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.Topology.Algebra.PointTopology.Scheme.LocalField
import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Space

/-!
# Compactness of `G(K)/P(K)` for a parabolic subgroup

Let `G` be a smooth affine group scheme of finite type over a nonarchimedean local field `K`, and
let `P` be a parabolic subgroup. Then the quotient `G(K)/P(K)` of topological groups is compact.
Neither connectedness nor reductivity of `G` is needed, and `P` need not be minimal.

The proof is geometric. The quotient `G/P` is a projective `K`-scheme, so its `K`-points form a
compact space. As `P` is smooth, `G(K)/P(K)` is a closed subspace of `(G/P)(K)`: it is one of the
orbits of `G(K)`, all of which are open. So no surjectivity of `G(K) → (G/P)(K)` is used, a
statement that for reductive `G` rests on the conjugacy of the minimal parabolic subgroups over `K`.

Compactness of `G(K)/P(K)` makes parabolic induction agree with compact induction, hence exact over
every coefficient ring, and lets it preserve admissibility. It is equivalent to the existence of a
compact subset `C ⊆ G(K)` with `G(K) = C P(K)`
(`QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ`), a qualitative form of the Iwasawa
decomposition.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolic.compactSpace_quotient_of_isNonarchimedeanLocalField`: `G(K)/P(K)`
  is compact for a nonarchimedean local field `K`.
* `TauCeti.HopfIdeal.IsParabolic.compactSpace_quotient`: the same for a topological field `K` such
  that the projective spaces over `K` have compact `K`-points and smooth morphisms induce open maps
  on `K`-points.
* `TauCeti.HopfIdeal.IsParabolic.compactSpace_quotient_parabolic`: the case of a dynamic parabolic
  subgroup `P(λ)` over a nonarchimedean local field.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), Proposition 9.3.
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory*, §3.1.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups*, §3.1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.SymmetricAlgebra TauCeti.SchemePointTopology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.HopfIdeal.IsParabolic

/-- **`G(K)/P(K)` is compact for a parabolic subgroup `P`.** Let `K` be a topological field such
that every `ℙⁿ(K)` is compact and smooth morphisms induce open maps on `K`-points. If `P` is a
parabolic subgroup of a smooth affine group scheme `G` of finite type over `K`, then `G(K)/P(K)` is
compact: it is a closed subspace of the `K`-points of the projective scheme `G/P`. -/
theorem compactSpace_quotient {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K]
    [∀ n : ℕ, CompactSpace (Points (R := K) (projToSpec K (Option (Fin n) → K)))]
    (hK : ∀ ⦃Y Z : Over (Spec (CommRingCat.of K))⦄ (g : Y ⟶ Z) [Smooth g.left],
      IsOpenMap (SchemePointTopology.map (R := K) g.left (Over.w g)))
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} [Algebra.Smooth K G] {P : HopfIdeal K G}
    (hP : IsParabolic K G.obj P) :
    CompactSpace (WithConv (G →ₐ[K] K) ⧸
      CommHopfAlgCat.quotientPointsSubgroup G.obj P (CommAlgCat.of K K)) := by
  -- The quotient `G/P` is represented by an orbit in a projective space, which is closed.
  obtain ⟨M, _, _, _, _, m, hm, ⟨e⟩⟩ :=
    HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints (H := G.obj) P
  let X : Scheme.{u} := Comodule.projectiveOrbitScheme (H := G.obj) m hm
  let : X.Over (Spec (.of K)) := ⟨Comodule.projectiveOrbitToSpec (H := G.obj) m hm⟩
  -- For this structure morphism, `X.asOver (Spec K)` unfolds to
  -- `Over.mk (projectiveOrbitToSpec m hm)`, whose sheaf of points is in
  -- `projectiveOrbitPointsSheaf_eq`.
  let e' : _root_.CommHopfAlgCat.fppfHomogeneousQuotient G.obj P ≅
    CommAlgCat.pointsSheaf (X.asOver (Spec (.of K))) :=
    e ≪≫ eqToIso (Comodule.projectiveOrbitPointsSheaf_eq (H := G.obj) m hm)
  have : X.IsProjectiveOver K := (isProjectiveOver_iff_isParabolic P e' hP.smooth).2 hP
  have : CompactSpace (Points (R := K) (X.asOver (Spec (.of K))).hom) := by
    rw [show (X.asOver (Spec (.of K))).hom = X ↘ Spec (.of K) from OverClass.asOver_hom ..]
    exact compactSpace_of_isProjectiveOver (X := X)
  have : Smooth (CommHopfAlgCat.quotientSpec G.obj P).X.hom :=
    (smoothAffineGroupSchemeProperty_iff _ _).1
      ((algebraSmooth_iff_smooth_hopfSpec K (CommHopfAlgCat.quotient G.obj P)).1 hP.smooth)
  exact (_root_.CommHopfAlgCat.isClosedEmbedding_representedQuotientPointsMap
    G.obj P e' hK).compactSpace

/-- **`G(E)/P(E)` is compact for a parabolic subgroup `P` over a nonarchimedean local field `E`.**
Here `G` is any smooth affine group scheme of finite type over `E`. -/
theorem compactSpace_quotient_of_isNonarchimedeanLocalField {E : Type u} [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {G : FiniteTypeCommHopfAlgCat.{u, u} E} [Algebra.Smooth E G] {P : HopfIdeal E G}
    (hP : IsParabolic E G.obj P) :
    CompactSpace (WithConv (G →ₐ[E] E) ⧸
      CommHopfAlgCat.quotientPointsSubgroup G.obj P (CommAlgCat.of E E)) :=
  hP.compactSpace_quotient fun _ _ g _ ↦
    isOpenMap_map_of_smooth_of_isNonarchimedeanLocalField E g.left (Over.w g)

/-- **`G(E)/P(λ)(E)` is compact** over a nonarchimedean local field `E`, for a cocharacter `λ` of a
smooth affine group scheme `G` of finite type whose dynamic subgroup `P(λ)` is a parabolic
subgroup. -/
theorem compactSpace_quotient_parabolic {E H : Type u} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
    [Algebra.Smooth E H] {l : H →ₐc[E] LaurentPolynomial E}
    (hl : IsParabolic E (.of E H) (Cocharacter.parabolicDefiningHopfIdeal l)) :
    CompactSpace (WithConv (H →ₐ[E] E) ⧸ Cocharacter.parabolic E l) := by
  have := hl.compactSpace_quotient_of_isNonarchimedeanLocalField (G := .of E H)
  rwa [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal l (A := E)]

end TauCeti.HopfIdeal.IsParabolic
