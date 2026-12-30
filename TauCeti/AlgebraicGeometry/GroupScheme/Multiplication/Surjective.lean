/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent.Irreducible
import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Surjective multiplication by integers on group schemes

For a group scheme `X` over a scheme `S`, multiplication by an integer `n` is the morphism
`(𝟙 X ^ n).left`, the `n`-th power of the identity for the group law on points; on an abelian
scheme it is `TauCeti.AlgebraicGeometry.AbelianScheme.mulBy`. No commutativity is assumed.

This file proves that a proper group scheme over `S` has geometrically connected fibres if and
only if multiplication by every integer `n ≠ 0` is surjective, as a morphism of schemes. Since an
abelian scheme (`TauCeti.AlgebraicGeometry.AbelianScheme`) is a group scheme whose structure
morphism is proper, smooth and geometrically connected, a smooth proper group scheme over `S` is
an abelian scheme exactly when multiplication by every integer `n ≠ 0` is surjective.

Over a field `K`, let `G` be a group scheme locally of finite type with finitely many connected
components on which every power map `x ↦ x ^ n`, `n > 0`, is surjective. When `K` is
algebraically closed, a `K`-point lifts along a surjective morphism locally of finite type, so
every `K`-point is an `n`-th power for every `n > 0`, and therefore lies in the identity
component, whose `K`-points have finite index. The identity component is closed and the
`K`-points are dense, so `G` is connected. Over an arbitrary base, surjectivity is stable under
base change, a group scheme of finite type over a field has finitely many connected components,
and a morphism is geometrically connected when its fibres over points valued in algebraically
closed fields are connected. Over an arbitrary field `K`, the connected components of `G` are
quasi-compact, so `G` is quasi-compact, hence geometrically connected over `K`, hence connected.

Conversely, surjectivity of `[n]` is checked at a point `x` of `X` after base change to an
algebraic closure `Ω` of the residue field at the image of `x`. There the reduced subgroup scheme
of the fibre is smooth (`Ω` is perfect), and proper and geometrically connected since its
inclusion into the fibre is a thickening, hence an abelian variety, on which `[n]` is surjective
(`TauCeti.AlgebraicGeometry.AbelianScheme.surjective_mulBy_left`). It has the same underlying
space as the fibre, so `[n]` is surjective on the fibre too.

## Main declarations

* `TauCeti.GroupScheme.geometricallyConnected_of_forall_surjective_pow_id_left`: a group scheme of
  finite type over `S` whose power maps `x ↦ x ^ n`, `n > 0`, are surjective has geometrically
  connected fibres.
* `TauCeti.GroupScheme.connectedSpace_of_forall_surjective_pow_id_left`: over a field, a group
  scheme locally of finite type with finitely many connected components whose power maps
  `x ↦ x ^ n`, `n > 0`, are surjective is connected.
* `TauCeti.GroupScheme.surjective_zpow_id_left`: on a proper group scheme with geometrically
  connected fibres, multiplication by `n ≠ 0` is surjective.
* `TauCeti.GroupScheme.geometricallyConnected_iff_forall_surjective_zpow_id_left`: a proper group
  scheme has geometrically connected fibres if and only if multiplication by every `n ≠ 0` is
  surjective.

## References

* J. S. Milne, *Abelian Varieties* (2008), Theorem 7.2.
* M. Demazure and A. Grothendieck, *Schémas en groupes I* (SGA 3), Exposé VI_A, 1.3.1 (the
  reduced subgroup scheme) and §2 (the identity component).
* The Stacks Project, Proposition 39.7.11, Tag [0B7R](https://stacks.math.columbia.edu/tag/0B7R).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

/-- The algebraically closed case of `connectedSpace_of_forall_surjective_pow_id_left`, from which
`geometricallyConnected_of_forall_surjective_pow_id_left` is derived: a group scheme locally of
finite type over an algebraically closed field, with finitely many connected components and
surjective power maps `x ↦ x ^ n`, `n > 0`, is connected. -/
private theorem connectedSpace_of_forall_surjective_pow_id_left_of_isAlgClosed {K : Type u}
    [Field K] [IsAlgClosed K] (G : Over (Spec (.of K))) [GrpObj G] [LocallyOfFiniteType G.hom]
    [Finite (ConnectedComponents G.left)] (h : ∀ n : ℕ, 0 < n → Surjective (𝟙 G ^ n).left) :
    ConnectedSpace G.left := by
  -- Every rational point is an `n`-th power of a rational point for every `n > 0`, so it lies in
  -- the identity component.
  have hmem (p : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
      Over.pointValue p ∈ connectedComponent (Over.pointValue η[G]) := by
    refine (Grp.mk G).mem_identityComponentPoints_iff_mem_connectedComponent.1
      ((Grp.mk G).mem_identityComponentPoints_of_forall_exists_pow_eq fun n hn ↦ ?_)
    have := h n hn
    have : LocallyOfFiniteType (𝟙 G ^ n).left := by
      have : LocallyOfFiniteType ((𝟙 G ^ n).left ≫ G.hom) := by
        rw [Over.w]; infer_instance
      exact locallyOfFiniteType_of_comp _ G.hom
    obtain ⟨q, hq⟩ := Over.Hom.exists_point_comp_eq_of_surjective (𝟙 G ^ n) p
    exact ⟨q, by rwa [MonObj.comp_pow, Category.comp_id] at hq⟩
  -- The identity component is closed and contains the dense set of rational points.
  refine connectedSpace_iff_connectedComponent.2 ⟨Over.pointValue η[G], ?_⟩
  exact isClosed_connectedComponent.closure_eq.symm.trans
    ((Over.denseRange_pointValue G).mono (Set.range_subset_iff.2 hmem)).closure_eq

/-- **A group scheme of finite type with surjective power maps has geometrically connected
fibres.** Let `G` be a group scheme of finite type over a scheme `S`. If the power map
`x ↦ x ^ n` of `G` is surjective for every `n > 0`, then `G` is geometrically connected over `S`. -/
theorem geometricallyConnected_of_forall_surjective_pow_id_left {S : Scheme.{u}} (G : Over S)
    [GrpObj G] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (h : ∀ n : ℕ, 0 < n → Surjective (𝟙 G ^ n).left) : GeometricallyConnected G.hom := by
  -- It suffices to show that the base change `H` along a point `x` valued in an algebraically
  -- closed field `K` is connected.
  refine geometricallyConnected_iff_forall_connectedSpace_pullback_of_isAlgClosed.2
    fun K _ _ x ↦ ?_
  let H := (Over.pullback x).obj G
  have : LocallyOfFiniteType H.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom x))
  have : QuasiCompact H.hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom x))
  have : IsNoetherian H.left := isNoetherian_of_finiteType H.hom
  -- The power maps of `H` are the base changes of those of `G`.
  exact connectedSpace_of_forall_surjective_pow_id_left_of_isAlgClosed H fun n hn ↦ by
    have := MorphismProperty.overPullbackMap x _ (h n hn)
    rwa [← zpow_natCast, Functor.map_id_zpow, zpow_natCast] at this

/-- **A group scheme locally of finite type over a field, with finitely many connected components
and surjective power maps, is connected.** Let `G` be a group scheme locally of finite type over a
field `K`, with finitely many connected components. If the power map `x ↦ x ^ n` of `G` is
surjective for every `n > 0`, then `G` is connected. -/
theorem connectedSpace_of_forall_surjective_pow_id_left {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] [LocallyOfFiniteType G.hom]
    [Finite (ConnectedComponents G.left)] (h : ∀ n : ℕ, 0 < n → Surjective (𝟙 G ^ n).left) :
    ConnectedSpace G.left := by
  -- The finitely many connected components of `G` are quasi-compact, so `G` is quasi-compact
  -- (`quasiCompact_of_compactSpace`).
  have : CompactSpace G.left := by
    refine ⟨?_⟩
    rw [← Set.preimage_univ (f := ((↑) : G.left → ConnectedComponents G.left)),
      ← Set.iUnion_of_singleton, Set.preimage_iUnion]
    refine isCompact_iUnion fun c ↦ ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact Grp.isCompact_connectedComponent (Grp.mk G) x
  have := geometricallyConnected_of_forall_surjective_pow_id_left G h
  exact GeometricallyConnected.connectedSpace_of_subsingleton (f := G.hom)

/-- **Multiplication by a nonzero integer on a proper group scheme with geometrically connected
fibres is surjective.** For an abelian scheme this is
`TauCeti.AlgebraicGeometry.AbelianScheme.surjective_mulBy_left`; here `X` need not be smooth. -/
theorem surjective_zpow_id_left {S : Scheme.{u}} (X : Over S) [GrpObj X] [IsProper X.hom]
    [GeometricallyConnected X.hom] {n : ℤ} (hn : n ≠ 0) : Surjective (𝟙 X ^ n).left := by
  refine ⟨fun x ↦ ?_⟩
  -- Base change to an algebraic closure `Ω` of the residue field at the image `s` of `x`.
  let s := X.hom x
  let Ω := AlgebraicClosure (S.residueField s)
  let g := Spec.algebraMap (S.residueField s) Ω ≫ S.fromSpecResidueField s
  let G := Grp.mk ((Over.pullback g).obj X)
  have : IsProper G.X.hom := inferInstanceAs (IsProper (pullback.snd X.hom g))
  have : GeometricallyConnected G.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd X.hom g))
  -- The reduced subgroup scheme `R` of `G` is an abelian variety, on which `[n]` is surjective.
  -- Its inclusion `i` is a thickening, so proper and geometrically connected.
  let R := reduced G
  let i := (reducedι G).hom.hom
  have : IsProper R.X.hom := by rw [← Over.w i]; infer_instance
  have : GeometricallyConnected R.X.hom := by
    rw [← Over.w i]; exact (TauCeti.geometricallyConnected_comp_iff i.left G.X.hom).2 ‹_›
  have hR := AbelianScheme.surjective_mulBy_left
    (A := ⟨R.X, inferInstance, inferInstance, inferInstance, inferInstance⟩) (.inl hn)
  rw [AbelianScheme.mulBy_eq_zpow] at hR
  -- The inclusion `i` is a homomorphism, so it commutes with `[n]`, and `[n]` on `G` is
  -- surjective.
  have hcomm : (𝟙 R.X ^ n) ≫ i = i ≫ (𝟙 G.X ^ n) := by
    simp only [GrpObj.zpow_comp, GrpObj.comp_zpow, Category.id_comp, Category.comp_id]
  have hG : Surjective ((Over.pullback g).map (𝟙 X ^ n)).left := by
    have : Surjective (i ≫ (𝟙 G.X ^ n)).left := by rw [← hcomm, Over.comp_left]; infer_instance
    rw [Over.comp_left] at this
    rw [Functor.map_id_zpow]
    exact Surjective.of_comp i.left _
  -- The point `x` lifts to the base change, where it is the image of a point `w` under `[n]`;
  -- the first projection carries `[n]` on the base change to `[n]` on `X`.
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.hom) (g := g) x
    (IsLocalRing.closedPoint Ω) (S.fromSpecResidueField_apply s _).symm
  obtain ⟨w, rfl⟩ := hG.surj z
  refine ⟨pullback.fst X.hom g w, ?_⟩
  rwa [← Scheme.Hom.comp_apply, (Over.isPullback_pullback_map_left g (𝟙 X ^ n)).w] at hz

/-- **A proper group scheme has geometrically connected fibres if and only if multiplication by
every nonzero integer is surjective.** For a smooth proper group scheme `X` over `S`, this says
that `X` with its group law is an abelian scheme (`TauCeti.AlgebraicGeometry.AbelianScheme`, whose
remaining field is `geometricallyConnected`) exactly when `(𝟙 X ^ n).left` is surjective for every
integer `n ≠ 0`. -/
theorem geometricallyConnected_iff_forall_surjective_zpow_id_left {S : Scheme.{u}} (X : Over S)
    [GrpObj X] [IsProper X.hom] :
    GeometricallyConnected X.hom ↔ ∀ n : ℤ, n ≠ 0 → Surjective (𝟙 X ^ n).left := by
  refine ⟨fun _ n hn ↦ surjective_zpow_id_left X hn, fun h ↦ ?_⟩
  refine geometricallyConnected_of_forall_surjective_pow_id_left X fun n hn ↦ ?_
  simpa only [zpow_natCast] using h n (by omega)

end TauCeti.GroupScheme
