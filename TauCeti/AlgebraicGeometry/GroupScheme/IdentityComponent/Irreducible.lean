/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Irreducibility and quasi-compactness of the identity component

Let `G` be a group scheme locally of finite type over a field `k`. This file shows that its
identity component `G⁰` is geometrically irreducible and quasi-compact, and that every connected
component of `G` is irreducible and quasi-compact, so that the connected and the irreducible
components of `G` coincide (SGA 3, Exp. VI_A, 2.4; Milne, Proposition 1.34 and Corollary 1.35).

* Over a perfect field, the reduced subgroup scheme `G_red` is smooth and has the same underlying
  space as `G`. A connected scheme smooth over a field is irreducible, so a connected `G` is
  irreducible.
* Over an arbitrary field `k`, the base change of `G⁰` to an algebraic closure of `k` is the
  identity component of the base change of `G`, hence irreducible, and it maps onto `G⁰`. Applied
  over every field extension of `k`, this shows that `G⁰` is geometrically irreducible.
* A group scheme over a field whose structure morphism is geometrically irreducible is
  quasi-compact, with no finiteness hypothesis: if `U` is a nonempty affine open, every point of
  `G` is the image of a point of `U × U` under multiplication (SGA 3, Exp. VI_A, 0.5).
* A connected component `C` of `G` contains a closed point `y`, whose residue field `κ(y)` is
  finite over `k`. Translation by the tautological point of `G` over `Spec κ(y)` maps
  `G⁰ × Spec κ(y)` onto `C`; the translation is open and, since `κ(y)` is finite over `k`,
  closed. Hence `C` is the image of an irreducible quasi-compact scheme.

## Main declarations

* `CategoryTheory.Grp.geometricallyIrreducible_identityComponent`: the identity component is
  geometrically irreducible.
* `CategoryTheory.Grp.geometricallyIrreducible_of_connectedSpace`: a connected group scheme
  locally of finite type over a field is geometrically irreducible.
* `CategoryTheory.Grp.quasiCompact_of_geometricallyIrreducible`: a geometrically irreducible group
  scheme over a field is quasi-compact; in particular, so is the identity component
  (`CategoryTheory.Grp.quasiCompact_identityComponent`).
* `CategoryTheory.Grp.isIrreducible_connectedComponent` and
  `CategoryTheory.Grp.isCompact_connectedComponent`: every connected component is irreducible
  and quasi-compact.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes I* (SGA 3), Exposé VI_A, 0.5, 2.3 and 2.4.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.34 and Corollary 1.35.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory.Grp

universe u

noncomputable section

variable {k : Type u} [Field k]

section Irreducible

/-- Over a perfect field, a connected group scheme locally of finite type is irreducible: its
reduction is smooth over the field and has the same underlying space. -/
private theorem irreducibleSpace_of_connectedSpace_of_perfectField [PerfectField k]
    (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom] [ConnectedSpace G.X.left] :
    IrreducibleSpace G.X.left := by
  let i := (TauCeti.GroupScheme.reducedι G).hom.hom.left
  have hi : IsHomeomorph i :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, i.surjective⟩
  have : ConnectedSpace (TauCeti.GroupScheme.reduced G).X.left :=
    hi.homeomorph.connectedSpace_iff.mpr ‹_›
  have := TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace
    (TauCeti.GroupScheme.reduced G).X.hom
  exact hi.homeomorph.irreducibleSpace_iff.mp this

variable (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]

/-- The identity component of a group scheme locally of finite type over a field is
irreducible. -/
instance irreducibleSpace_identityComponent : IrreducibleSpace G.identityComponent.X.left := by
  -- Over an algebraic closure, the identity component is irreducible since the field is perfect.
  let φ : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let H := (Over.pullback φ).mapGrp.obj G
  have : LocallyOfFiniteType H.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom φ))
  have := irreducibleSpace_of_connectedSpace_of_perfectField H.identityComponent
  -- It is the base change of the identity component of `G`, which it maps onto.
  let e := (Grp.forget _ ⋙ Over.forget _).mapIso (G.identityComponentBaseChangeIso φ)
  have : IrreducibleSpace ↥(pullback G.identityComponent.X.hom φ) :=
    e.hom.homeomorph.irreducibleSpace_iff.mpr this
  exact (pullback.fst G.identityComponent.X.hom φ).surjective.irreducibleSpace
    (pullback.fst G.identityComponent.X.hom φ).continuous

/-- The identity component of a group scheme locally of finite type over a field is
geometrically irreducible (SGA 3, Exp. VI_A, 2.4). -/
instance geometricallyIrreducible_identityComponent :
    GeometricallyIrreducible G.identityComponent.X.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  -- The base change of `G⁰` to `K` is the identity component of the base change of `G`.
  let H := (Over.pullback x).mapGrp.obj G
  have : LocallyOfFiniteType H.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom x))
  let e := (Grp.forget _ ⋙ Over.forget _).mapIso (G.identityComponentBaseChangeIso x)
  exact e.hom.homeomorph.irreducibleSpace_iff.mpr
    (inferInstanceAs (IrreducibleSpace H.identityComponent.X.left))

/-- A connected group scheme locally of finite type over a field is geometrically irreducible:
it is its own identity component. -/
theorem geometricallyIrreducible_of_connectedSpace [ConnectedSpace G.X.left] :
    GeometricallyIrreducible G.X.hom := by
  have : Surjective G.identityComponentι.hom.hom.left := by
    rw [surjective_iff, ← Set.range_eq_univ, range_identityComponentι,
      PreconnectedSpace.connectedComponent_eq_univ]
  have : GeometricallyIrreducible (G.identityComponentι.hom.hom.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  exact GeometricallyIrreducible.of_comp_of_surjective G.identityComponentι.hom.hom.left G.X.hom

end Irreducible

section QuasiCompact

variable (G : Grp (Over (Spec (.of k)))) [GeometricallyIrreducible G.X.hom]

/-- If `G` is geometrically irreducible over `k`, every point `x` of `G` is the product of two
points of a nonempty open `U`. Over the residue field `κ(x)`, `x` becomes a rational point, and in
the irreducible scheme `G × Spec κ(x)` the nonempty opens where `x * g` and `g⁻¹` lie in `U`
meet. -/
private theorem exists_fst_mem_snd_mem_mul_eq {U : Set G.X.left} (hU : IsOpen U)
    (hne : U.Nonempty) (x : G.X.left) :
    ∃ p : (G.X ⊗ G.X).left, (fst G.X G.X).left p ∈ U ∧ (snd G.X G.X).left p ∈ U ∧
      μ[G.X].left p = x := by
  let T : Over (Spec (.of k)) := Over.mk (G.X.left.fromSpecResidueField x ≫ G.X.hom)
  let σ : T ⟶ G.X := Over.homMk (G.X.left.fromSpecResidueField x)
  have hσ (y : T.left) : σ.left y = x := Scheme.fromSpecResidueField_apply x y
  have : IrreducibleSpace (G.X ⊗ T).left :=
    (geometrically_iff_of_isClosedUnderIsomorphisms.mp
      GeometricallyIrreducible.geometrically_irreducibleSpace) _ T.hom
  have : Surjective T.hom := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have : Surjective (fst G.X T).left := by
    rw [Over.fst_left]
    infer_instance
  -- The two factors `a = σ * g` and `b = g⁻¹` of `σ` are surjective onto `G`.
  let a : G.X ⊗ T ⟶ G.X := (snd G.X T ≫ σ) * fst G.X T
  let b : G.X ⊗ T ⟶ G.X := (fst G.X T)⁻¹
  have ha : Function.Surjective a.left := by
    have : IsIso (TauCeti.leftTranslationProd σ).hom.left := by
      rw [← Over.forget_map]
      infer_instance
    have ha : a = (TauCeti.leftTranslationProd σ).hom ≫ fst G.X T :=
      (TauCeti.leftTranslationProd_hom_fst σ).symm
    rw [ha, Over.comp_left]
    exact Scheme.Hom.surjective _
  have hb : Function.Surjective b.left := by
    have : IsIso (ι[G.X]).left := by
      rw [← Over.forget_map]
      infer_instance
    have hb : b = fst G.X T ≫ ι[G.X] := Hom.inv_def _
    rw [hb, Over.comp_left]
    exact Scheme.Hom.surjective _
  obtain ⟨w, hwa, hwb⟩ := nonempty_preirreducible_inter (hU.preimage a.left.continuous)
    (hU.preimage b.left.continuous) (hne.preimage ha) (hne.preimage hb)
  refine ⟨(lift a b).left w, ?_, ?_, ?_⟩
  · rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
  · rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
  · have : lift a b ≫ μ[G.X] = snd G.X T ≫ σ := by
      rw [← Hom.mul_def]
      simp [a, b, mul_assoc]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, this, Over.comp_left, Scheme.Hom.comp_apply, hσ]

/-- A group scheme over a field whose structure morphism is geometrically irreducible is
quasi-compact (SGA 3, Exp. VI_A, 0.5): it is the image of `U × U` under multiplication for any
nonempty affine open `U`. No finiteness hypothesis is needed. -/
theorem quasiCompact_of_geometricallyIrreducible : QuasiCompact G.X.hom := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (Over.pointValue η[G.X]))
  have : IsAffine U := hU
  -- The affine scheme `U × U` maps onto the open `fst⁻¹ U ∩ snd⁻¹ U` of `G × G`.
  let m := pullback.map (U.ι ≫ G.X.hom) (U.ι ≫ G.X.hom) G.X.hom G.X.hom U.ι U.ι (𝟙 _)
    (by simp) (by simp)
  have hm : Set.range m = (fst G.X G.X).left ⁻¹' U ∩ (snd G.X G.X).left ⁻¹' U := by
    rw [Scheme.Pullback.range_map, Scheme.Opens.range_ι, Over.fst_left, Over.snd_left]
  have : CompactSpace G.X.left := by
    refine ⟨?_⟩
    have : Set.range (m ≫ μ[G.X].left) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨p, h₁, h₂, h₃⟩ := exists_fst_mem_snd_mem_mul_eq G U.isOpen ⟨_, hxU⟩ x
      obtain ⟨q, rfl⟩ : p ∈ Set.range m := hm ▸ ⟨h₁, h₂⟩
      exact ⟨q, h₃⟩
    rw [← this]
    exact isCompact_range (m ≫ μ[G.X].left).continuous
  infer_instance

end QuasiCompact

/-- The identity component of a group scheme locally of finite type over a field is
quasi-compact, hence of finite type over the field (SGA 3, Exp. VI_A, 2.4). -/
instance quasiCompact_identityComponent (G : Grp (Over (Spec (.of k))))
    [LocallyOfFiniteType G.X.hom] : QuasiCompact G.identityComponent.X.hom :=
  quasiCompact_of_geometricallyIrreducible _

section ConnectedComponent

variable (G : Grp (Over (Spec (.of k))))

/-- The image of `G⁰ × T` in `G × T` is the preimage of `G⁰` under the first projection. -/
private theorem range_whiskerRight_identityComponentι [LocallyOfFiniteType G.X.hom]
    (T : Over (Spec (.of k))) :
    Set.range (G.identityComponentι.hom.hom ▷ T).left =
      (fst G.X T).left ⁻¹' connectedComponent (Over.pointValue η[G.X]) := by
  rw [Over.whiskerRight_left, Scheme.Pullback.range_map, Over.fst_left,
    ← range_identityComponentι]
  simp

/-- If `T` is finite over `k`, translation `(g, t) ↦ σ(t) * g` by a `T`-point `σ` of `G` maps clopen
subsets of `G × T` to clopen subsets of `G`: it is the first projection, which is open and finite,
after an automorphism of `G × T`. -/
private theorem isClopen_image_mul_fst {T : Over (Spec (.of k))} [IsFinite T.hom] (σ : T ⟶ G.X)
    {S : Set (G.X ⊗ T).left} (hS : IsClopen S) :
    IsClopen (((snd G.X T ≫ σ) * fst G.X T).left '' S) := by
  refine ⟨?_, isOpenMap_mul_fst σ _ hS.2⟩
  have : IsIso (TauCeti.leftTranslationProd σ).hom.left := by
    rw [← Over.forget_map]
    infer_instance
  have : IsFinite (fst G.X T).left := by
    rw [Over.fst_left]
    infer_instance
  rw [← TauCeti.leftTranslationProd_hom_fst σ, Over.comp_left]
  exact Scheme.Hom.isClosedMap _ _ hS.1

variable [LocallyOfFiniteType G.X.hom]

/-- Every connected component of `G` is the image of an irreducible quasi-compact scheme: the
translate of `G⁰ × Spec κ(y)` by the tautological point at a closed point `y` of the component. -/
private theorem exists_range_eq_connectedComponent (x : G.X.left) :
    ∃ (Y : Scheme.{u}) (_ : IrreducibleSpace Y) (_ : CompactSpace Y) (f : Y ⟶ G.X.left),
      Set.range f = connectedComponent x := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
  -- The connected component of `x` contains a closed point `y`, with residue field finite over `k`.
  obtain ⟨y, hyC, hy⟩ := nonempty_inter_closedPoints ⟨x, mem_connectedComponent⟩
    isOpen_connectedComponent.isLocallyClosed
  rw [connectedComponent_eq hyC]
  have := isClosed_singleton_iff_isClosedImmersion.mp hy
  let T : Over (Spec (.of k)) := Over.mk (G.X.left.fromSpecResidueField y ≫ G.X.hom)
  have : IsFinite (G.X.left.fromSpecResidueField y ≫ G.X.hom) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsFinite T.hom := this
  have : CompactSpace T.left := inferInstanceAs (CompactSpace (Spec (G.X.left.residueField y)))
  let σ : T ⟶ G.X := Over.homMk (G.X.left.fromSpecResidueField y)
  -- The translate `f : (h, t) ↦ σ(t) * h` of `G⁰ × T` has clopen irreducible image containing `y`.
  let f := (G.identityComponentι.hom.hom ▷ T) ≫ ((snd G.X T ≫ σ) * fst G.X T)
  have : IrreducibleSpace (G.identityComponent.X ⊗ T).left :=
    (geometrically_iff_of_isClosedUnderIsomorphisms.mp
      GeometricallyIrreducible.geometrically_irreducibleSpace) _ T.hom
  have : CompactSpace (G.identityComponent.X ⊗ T).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd G.identityComponent.X.hom T.hom)
  refine ⟨_, inferInstance, inferInstance, f.left, ?_⟩
  have hclopen : IsClopen (Set.range f.left) := by
    have : ⇑f.left = ((snd G.X T ≫ σ) * fst G.X T).left ∘ (G.identityComponentι.hom.hom ▷ T).left :=
      funext fun _ ↦ Scheme.Hom.comp_apply _ _ _
    rw [this, Set.range_comp, range_whiskerRight_identityComponentι]
    exact isClopen_image_mul_fst G σ ⟨isClosed_connectedComponent.preimage
      (fst G.X T).left.continuous, isOpen_connectedComponent.preimage (fst G.X T).left.continuous⟩
  -- The point `(1, t)` of `G⁰ × T` is sent to `σ(t) = y`.
  have hy' : y ∈ Set.range f.left := by
    let t : T.left := IsLocalRing.closedPoint (G.X.left.residueField y)
    refine ⟨(lift (toUnit T ≫ η[G.identityComponent.X]) (𝟙 T)).left t, ?_⟩
    have : lift (toUnit T ≫ η[G.identityComponent.X]) (𝟙 T) ≫ f = σ := by
      simp [f, MonObj.comp_mul, ← Hom.one_def]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, this]
    exact Scheme.fromSpecResidueField_apply y _
  have hirr : IsIrreducible (Set.range f.left) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ f.left.continuous.continuousOn
  exact (hirr.isPreirreducible.isPreconnected.subset_connectedComponent hy').antisymm
    (hclopen.connectedComponent_subset hy')

/-- Every connected component of a group scheme locally of finite type over a field is
irreducible (SGA 3, Exp. VI_A, 2.4.1), so the connected and the irreducible components of `G`
coincide. -/
theorem isIrreducible_connectedComponent (x : G.X.left) :
    IsIrreducible (connectedComponent x) := by
  obtain ⟨Y, _, _, f, hf⟩ := exists_range_eq_connectedComponent G x
  rw [← hf, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ f.continuous.continuousOn

/-- Every connected component of a group scheme locally of finite type over a field is
quasi-compact, hence of finite type over the field as an open subscheme (SGA 3, Exp. VI_A,
2.4.1). -/
theorem isCompact_connectedComponent (x : G.X.left) : IsCompact (connectedComponent x) := by
  obtain ⟨Y, _, _, f, hf⟩ := exists_range_eq_connectedComponent G x
  exact hf ▸ isCompact_range f.continuous

end ConnectedComponent

end

end CategoryTheory.Grp
