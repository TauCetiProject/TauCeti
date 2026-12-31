/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.Scheme.ClopenColimit
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Yoneda
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.CategoryTheory.Subfunctor.Basic

/-!
# Filtrations of a functor by affine pieces that are open and closed in each other

Let `G` be a functor from commutative `R`-algebras to types. Suppose that `G` has an increasing
family of subfunctors, indexed by a meet-semilattice `J`, such that every piece is represented by an
affine scheme, a smaller piece is cut out in a larger one by an idempotent, and the intersection of
two pieces is the piece of their infimum. This is a `TauCeti.AffineClopenFiltration`.

The spectra of the coordinate rings then form a diagram of schemes whose transition maps are open
and closed immersions, and this diagram has a colimit, the union of the pieces. For a directed index
set the points of the union are the elements of `G` that lie in some piece, and the pieces are open
and closed in the union. The union is quasi-compact only if one piece contains all the others. If
moreover every index has only finitely many predecessors, then the union is the disjoint union of
affine schemes: the stratum of `j` consists of the points of the piece `j` that lie in no smaller
piece.

An example is the functor of crossed cocycles of a topological group, filtered by the open subgroups
of a pro-`p` subgroup on which a cocycle is required to be trivial
(`TauCeti.CommHopfAlgCat.wildFiltration`).

## Main definitions

* `TauCeti.AffineClopenFiltration`: a filtration by affine pieces, open and closed in each other.
* `TauCeti.AffineClopenFiltration.transition`: the map of coordinate rings for `i ≤ j`.
* `TauCeti.AffineClopenFiltration.union`: the union of the pieces, as a scheme over `Spec R`, with
  the inclusions `TauCeti.AffineClopenFiltration.ι`.
* `TauCeti.AffineClopenFiltration.isColimitUnionCocone`: the union is the colimit of the pieces.
* `TauCeti.AffineClopenFiltration.unionPointsIso`: the functor of points of the union.
* `TauCeti.AffineClopenFiltration.stratum`: the strata.

## Main results

* `TauCeti.AffineClopenFiltration.transition_surjective` and
  `TauCeti.AffineClopenFiltration.ker_transition_eq`: the transition maps of the coordinate rings
  are the quotient maps by the idempotents.
* `TauCeti.AffineClopenFiltration.exists_ι_apply_eq`: the pieces cover the union.
* `TauCeti.AffineClopenFiltration.exists_comp_ι_eq_unionPointsIso_hom_app_iff`: the points of the
  union that factor through the piece `j` are the elements of the piece `j`.
* `TauCeti.AffineClopenFiltration.property_union_hom`: a property of morphisms that is local at the
  source passes from the pieces to the union.
* `TauCeti.AffineClopenFiltration.locallyOfFiniteType_union_hom` and
  `TauCeti.AffineClopenFiltration.locallyOfFinitePresentation_union_hom`: the union is locally of
  finite type if the pieces are of finite type, and locally of finite presentation if the pieces are
  finitely presented.
* `TauCeti.AffineClopenFiltration.ι_mem_smoothLocus_iff`: the smooth locus of the union.
* `TauCeti.AffineClopenFiltration.property_stratum_hom`: a property of morphisms that is local at
  the source passes from the piece `j` to the stratum of `j`.
* `TauCeti.AffineClopenFiltration.compactSpace_union_iff`: the union is quasi-compact exactly when
  one piece contains all the others.
* `TauCeti.AffineClopenFiltration.mem_range_stratumι_iff`: the points of the stratum of `j` are the
  points of the piece `j` that lie in no smaller piece.
* `TauCeti.AffineClopenFiltration.isAffine_stratum` and
  `TauCeti.AffineClopenFiltration.nonempty_isColimit_cofan_stratumι`: the strata are affine, and the
  union is their coproduct.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.CommAlgCat

universe u w

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- A **filtration of `G` by affine pieces that are open and closed in each other**: an increasing
family of corepresentable subfunctors of `G` in which intersections are the pieces of the infima,
and in which a smaller piece is cut out in a larger one by an idempotent of the coordinate ring. The
pieces need not cover `G`. -/
structure AffineClopenFiltration (G : CommAlgCat.{u} R ⥤ Type u) (J : Type w)
    [SemilatticeInf J] where
  /-- The pieces, an increasing family of subfunctors. -/
  piece : J →o Subfunctor G
  /-- The coordinate rings of the pieces. -/
  coordinateRing : J → CommAlgCat.{u} R
  /-- Every piece is corepresented by its coordinate ring. -/
  corepresentableBy (j : J) : (piece j).toFunctor.CorepresentableBy (coordinateRing j)
  /-- The intersection of two pieces is the piece of the infimum. -/
  inf_le_piece (i j : J) : piece i ⊓ piece j ≤ piece (i ⊓ j)
  /-- A smaller piece is cut out in a larger one by an idempotent. -/
  exists_idempotent ⦃i j : J⦄ (h : i ≤ j) : ∃ ε : coordinateRing j, IsIdempotentElem ε ∧
    ∀ ⦃B : CommAlgCat.{u} R⦄ (g : coordinateRing j ⟶ B),
      ((corepresentableBy j).homEquiv g).val ∈ (piece i).obj B ↔ g.hom ε = 0

namespace AffineClopenFiltration

variable {G : CommAlgCat.{u} R ⥤ Type u} {J : Type w} [SemilatticeInf J]
  (E : AffineClopenFiltration G J)

/-- The map of coordinate rings of the inclusion of the piece `i` in the piece `j`. -/
def transition {i j : J} (h : i ≤ j) : E.coordinateRing j ⟶ E.coordinateRing i :=
  (E.corepresentableBy i).homOfNatTrans (E.corepresentableBy j)
    (Subfunctor.homOfLe (E.piece.monotone h))

/-- Precomposition with the transition map does not change the classified element of `G`. Not a
`simp` lemma: `simp` rewrites the type of the element through
`CategoryTheory.Subfunctor.toFunctor_obj`. -/
theorem homEquiv_transition_comp {i j : J} (h : i ≤ j) {B : CommAlgCat.{u} R}
    (g : E.coordinateRing i ⟶ B) :
    ((E.corepresentableBy j).homEquiv (E.transition h ≫ g)).val =
      ((E.corepresentableBy i).homEquiv g).val := by
  rw [transition, Functor.CorepresentableBy.homEquiv_homOfNatTrans_comp, Subfunctor.homOfLe_app,
    TypeCat.ofHom_apply]

/-- A map out of the coordinate ring of the piece `j` factors through that of the piece `i` when it
classifies an element of the piece `i`. -/
theorem exists_transition_comp_eq_iff {i j : J} (h : i ≤ j) {B : CommAlgCat.{u} R}
    (g : E.coordinateRing j ⟶ B) :
    (∃ g', E.transition h ≫ g' = g) ↔
      ((E.corepresentableBy j).homEquiv g).val ∈ (E.piece i).obj B := by
  refine ⟨?_, fun hg ↦ ⟨(E.corepresentableBy i).homEquiv.symm ⟨_, hg⟩, ?_⟩⟩
  · rintro ⟨g', rfl⟩
    rw [homEquiv_transition_comp]
    exact ((E.corepresentableBy i).homEquiv g').property
  · refine (E.corepresentableBy j).homEquiv.injective (Subtype.ext ?_)
    rw [homEquiv_transition_comp, Equiv.apply_symm_apply]

/-- The transition maps are epimorphisms, since the smaller piece is a subfunctor. -/
instance {i j : J} (h : i ≤ j) : Epi (E.transition h) :=
  ⟨fun a b hab ↦ (E.corepresentableBy i).homEquiv.injective <| Subtype.ext <| by
    rw [← E.homEquiv_transition_comp h, hab, E.homEquiv_transition_comp h]⟩

private theorem transition_surjective_and_ker_eq {i j : J} (h : i ≤ j) {ε : E.coordinateRing j}
    (hε : ∀ ⦃B : CommAlgCat.{u} R⦄ (g : E.coordinateRing j ⟶ B),
      ((E.corepresentableBy j).homEquiv g).val ∈ (E.piece i).obj B ↔ g.hom ε = 0) :
    Function.Surjective (E.transition h).hom ∧
      RingHom.ker ((E.transition h).hom : E.coordinateRing j →+* E.coordinateRing i) =
        Ideal.span {ε} :=
  CommAlgCat.surjective_and_ker_eq_of_factors_iff (E.transition h) fun B g ↦ by
    rw [exists_transition_comp_eq_iff, hε, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      RingHom.coe_coe]

/-- The transition maps of the coordinate rings are surjective. -/
theorem transition_surjective {i j : J} (h : i ≤ j) : Function.Surjective (E.transition h).hom :=
  have ⟨_, _, hε⟩ := E.exists_idempotent h
  (E.transition_surjective_and_ker_eq h hε).1

/-- If `ε` cuts out the piece `i` in the piece `j`, then `ε` generates the kernel of the transition
map. -/
theorem ker_transition_eq {i j : J} (h : i ≤ j) {ε : E.coordinateRing j}
    (hε : ∀ ⦃B : CommAlgCat.{u} R⦄ (g : E.coordinateRing j ⟶ B),
      ((E.corepresentableBy j).homEquiv g).val ∈ (E.piece i).obj B ↔ g.hom ε = 0) :
    RingHom.ker ((E.transition h).hom : E.coordinateRing j →+* E.coordinateRing i) =
      Ideal.span {ε} :=
  (E.transition_surjective_and_ker_eq h hε).2

/-- The transition map of a piece to itself is the identity. -/
@[simp]
theorem transition_refl (j : J) : E.transition (le_refl j) = 𝟙 _ :=
  (E.corepresentableBy j).homEquiv.injective <| Subtype.ext <| by
    rw [← Category.comp_id (E.transition _), homEquiv_transition_comp]

/-- Transition maps compose. -/
@[reassoc (attr := simp)]
theorem transition_comp_transition {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) :
    E.transition hjk ≫ E.transition hij = E.transition (hij.trans hjk) := by
  rw [transition, transition, transition, ← Functor.CorepresentableBy.homOfNatTrans_comp,
    Subfunctor.homOfLe_comp_homOfLe]

/-- The spectra of the coordinate rings, as schemes over `Spec R`, with the inclusions of the
pieces as transition maps. -/
@[expose] noncomputable def diagram : J ⥤ Over (Spec (.of R)) where
  obj j := (algSpec (.of R)).obj (op (E.coordinateRing j))
  map f := (algSpec (.of R)).map (E.transition (leOfHom f)).op
  map_id j := by rw [transition_refl, op_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    rw [← (algSpec (.of R)).map_comp, ← op_comp, transition_comp_transition]

/-- The spectra of the coordinate rings, as a diagram of schemes. -/
noncomputable abbrev schemeDiagram : J ⥤ Scheme.{u} := E.diagram ⋙ Over.forget _

/-- The transition maps of the diagram of schemes are the spectra of the transition maps of the
coordinate rings. Not a `simp` lemma, since `simp` unfolds `E.schemeDiagram`. -/
theorem schemeDiagram_map {i j : J} (f : i ⟶ j) :
    E.schemeDiagram.map f =
      Spec.map (CommRingCat.ofHom (E.transition (leOfHom f)).hom) :=
  algSpec_map_left_ofAlgHom R (E.transition (leOfHom f)).hom

/-- A smaller piece is closed in a larger one. -/
instance isClosedImmersion_schemeDiagram_map {i j : J} (f : i ⟶ j) :
    IsClosedImmersion (E.schemeDiagram.map f) := by
  rw [schemeDiagram_map]
  exact .spec_of_surjective _ (E.transition_surjective (leOfHom f))

/-- A smaller piece is open in a larger one. -/
instance isOpenImmersion_schemeDiagram_map {i j : J} (f : i ⟶ j) :
    IsOpenImmersion (E.schemeDiagram.map f) := by
  obtain ⟨ε, hε, hg⟩ := E.exists_idempotent (leOfHom f)
  rw [schemeDiagram_map]
  exact (isOpenImmersion_SpecMap_iff_of_surjective _ (E.transition_surjective _)).2
    ⟨ε, hε, E.ker_transition_eq _ hg⟩

/-- A prime `x` of the coordinate ring of the piece `j` lies in the piece `i` when the element of
`G` over the quotient by `x` lies in the subfunctor `i`. -/
theorem mem_range_schemeDiagram_map_iff {i j : J} (f : i ⟶ j)
    (x : PrimeSpectrum (E.coordinateRing j)) :
    x ∈ Set.range (E.schemeDiagram.map f) ↔
      ((E.corepresentableBy j).homEquiv (CommAlgCat.quotientMk x.asIdeal)).val ∈
        (E.piece i).obj _ := by
  obtain ⟨ε, -, hg⟩ := E.exists_idempotent (leOfHom f)
  rw [schemeDiagram_map, hg]
  -- On points, `Spec.map` is the map of prime spectra.
  refine (Set.ext_iff.1 (range_comap_of_surjective _
    ((E.transition (leOfHom f)).hom : E.coordinateRing j →+* E.coordinateRing i)
      (E.transition_surjective _)) x).trans ?_
  rw [E.ker_transition_eq _ hg]
  simp [PrimeSpectrum.zeroLocus_span, Ideal.Quotient.eq_zero_iff_mem]

/-- Two pieces meet in the piece of their infimum, so the diagram of pieces can be glued. -/
instance isLocallyDirected_schemeDiagram :
    (E.schemeDiagram ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.IsLocallyDirected.isLocallyDirected_of_range_inter_subset _
    fun {i j _} fi fj x ⟨hi, hj⟩ ↦ (E.mem_range_schemeDiagram_map_iff _ x).2 <|
      E.inf_le_piece i j _ ⟨(E.mem_range_schemeDiagram_map_iff fi x).1 hi,
        (E.mem_range_schemeDiagram_map_iff fj x).1 hj⟩

section Union

variable [Small.{u} J]

/-- **The union of the pieces**, as a scheme over `Spec R`: the colimit of the spectra of the
coordinate rings. -/
@[expose] noncomputable def union : Over (Spec (.of R)) :=
  Over.mk (colimit.desc E.schemeDiagram ((Over.forgetCocone _).whisker E.diagram))

/-- The inclusion of a piece in the union. -/
noncomputable def ι (j : J) : (algSpec (.of R)).obj (op (E.coordinateRing j)) ⟶ E.union :=
  Over.homMk (colimit.ι E.schemeDiagram j) (colimit.ι_desc _ _)

/-- The inclusion of a piece in the union is the inclusion in the colimit of schemes. Not a `simp`
lemma, since the results on the pieces are stated for `(E.ι j).left`. -/
theorem ι_left (j : J) : (E.ι j).left = colimit.ι E.schemeDiagram j :=
  (rfl)

/-- The inclusions are compatible with the transition maps. -/
@[reassoc (attr := simp)]
theorem map_transition_ι {i j : J} (h : i ≤ j) :
    (algSpec (.of R)).map (E.transition h).op ≫ E.ι j = E.ι i :=
  Over.OverMorphism.ext <| by
    rw [Over.comp_left, ι_left, ι_left]
    -- `E.schemeDiagram` sends `i ≤ j` to the spectrum of the transition map.
    exact colimit.w E.schemeDiagram (homOfLE h)

/-- The pieces cover the union. -/
theorem exists_ι_apply_eq (y : E.union.left) : ∃ j x, (E.ι j).left x = y :=
  -- The scheme underlying `E.union` is the colimit of `E.schemeDiagram`.
  Scheme.IsLocallyDirected.ι_jointly_surjective E.schemeDiagram y

/-- The union with the inclusions of the pieces, as a cocone on the diagram of the pieces. -/
-- The body is exposed because the lemmas that `simps` generates are proved by `rfl`.
@[expose, simps]
noncomputable def unionCocone : Cocone E.diagram where
  pt := E.union
  ι :=
    { app := E.ι
      naturality _ _ f := (E.map_transition_ι (leOfHom f)).trans (Category.comp_id _).symm }

/-- **The union is the colimit of the pieces**, as a scheme over `Spec R`. -/
noncomputable def isColimitUnionCocone : IsColimit E.unionCocone :=
  -- The image of `E.unionCocone` in schemes is the colimit cocone of `E.schemeDiagram`.
  isColimitOfReflects (Over.forget _) (colimit.isColimit E.schemeDiagram)

/-- The pieces are affine. -/
instance (j : J) : IsAffine (E.schemeDiagram.obj j) :=
  -- `E.schemeDiagram.obj j` is by definition the scheme underlying `algSpec`.
  isAffine_algSpec_obj_left

/-- Every piece is open in the union. -/
instance (j : J) : IsOpenImmersion (E.ι j).left :=
  E.ι_left j ▸ inferInstanceAs (IsOpenImmersion (colimit.ι E.schemeDiagram j))

/-- The inclusions of the pieces are monomorphisms. -/
instance (j : J) : Mono (E.ι j) :=
  (Over.forget _).mono_of_mono_map (by rw [Over.forget_map]; infer_instance)

/-- Every piece is closed in the union. -/
instance [IsDirectedOrder J] (j : J) : IsClosedImmersion (E.ι j).left :=
  E.ι_left j ▸ inferInstanceAs (IsClosedImmersion (colimit.ι E.schemeDiagram j))

/-- A property of morphisms that is Zariski local at the source holds for the structure morphism of
the union if it holds for the structure morphisms of the pieces. -/
theorem property_union_hom (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    (h : ∀ j, P ((algSpec (.of R)).obj (op (E.coordinateRing j))).hom) : P E.union.hom := by
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := P)
    (Scheme.IsLocallyDirected.openCover E.schemeDiagram)).2 fun (j : J) ↦ ?_
  -- The scheme underlying `E.union` is the colimit of `E.schemeDiagram`.
  have hj : (Scheme.IsLocallyDirected.openCover E.schemeDiagram).f j ≫ E.union.hom =
      ((algSpec (.of R)).obj (op (E.coordinateRing j))).hom :=
    (congrArg (· ≫ E.union.hom) ((Scheme.IsLocallyDirected.openCover_f E.schemeDiagram j).trans
      (E.ι_left j).symm)).trans (Over.w (E.ι j))
  exact hj ▸ h j

/-- The union is locally of finite type if the pieces are of finite type. -/
instance locallyOfFiniteType_union_hom [∀ j, Algebra.FiniteType R (E.coordinateRing j)] :
    LocallyOfFiniteType E.union.hom :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  E.property_union_hom @LocallyOfFiniteType fun j ↦
    AlgebraicGeometry.locallyOfFiniteType_algSpec_obj_hom R (E.coordinateRing j)

/-- The union is locally of finite presentation if the pieces are finitely presented. -/
instance locallyOfFinitePresentation_union_hom
    [∀ j, Algebra.FinitePresentation R (E.coordinateRing j)] :
    LocallyOfFinitePresentation E.union.hom :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
  E.property_union_hom @LocallyOfFinitePresentation fun j ↦ by
    rw [algSpec_obj_hom]
    exact locallyOfFinitePresentation_SpecMap_algebraMap R (E.coordinateRing j)

/-- **The smooth locus of the union.** The structure morphism of the union is smooth at a point of
the piece `j` exactly when the coordinate ring of `j` is smooth over `R` at the corresponding
prime. -/
theorem ι_mem_smoothLocus_iff [LocallyOfFinitePresentation E.union.hom] {j : J}
    (x : PrimeSpectrum (E.coordinateRing j)) :
    (E.ι j).left x ∈ E.union.hom.smoothLocus ↔ Algebra.IsSmoothAt R x.asIdeal := by
  -- By definition, the piece is the spectrum of its coordinate ring over `Spec R`.
  have h : (E.ι j).left ≫ E.union.hom = Spec.algebraMap R (E.coordinateRing j) := Over.w (E.ι j)
  have hf : LocallyOfFinitePresentation ((E.ι j).left ≫ E.union.hom) := inferInstance
  have : LocallyOfFinitePresentation (Spec.algebraMap R (E.coordinateRing j)) := h ▸ hf
  have hx := SetLike.ext_iff.1 ((E.ι j).left.preimage_smoothLocus_eq E.union.hom) x
  simp only [h] at hx
  exact hx.trans (Scheme.Hom.mem_smoothLocus_specMap_algebraMap_iff R _ x)

/-- The point of the union with values in `B` given by an element of the piece `j`. -/
private noncomputable def point (j : J) {B : CommAlgCat.{u} R} (x : (E.piece j).toFunctor.obj B) :
    (algSpec (.of R)).obj (op B) ⟶ E.union :=
  (algSpec (.of R)).map ((E.corepresentableBy j).homEquiv.symm x).op ≫ E.ι j

private theorem point_injective (j : J) (B : CommAlgCat.{u} R) :
    Function.Injective (E.point j (B := B)) := fun x y h ↦ by
  rw [point, point, cancel_mono] at h
  exact (E.corepresentableBy j).homEquiv.symm.injective
    (Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective h))

private theorem point_eq_of_le {i j : J} (h : i ≤ j) {B : CommAlgCat.{u} R}
    (x : (E.piece i).toFunctor.obj B) :
    E.point j ⟨x.val, E.piece.monotone h _ x.property⟩ = E.point i x := by
  have hx : (E.corepresentableBy j).homEquiv.symm ⟨x.val, E.piece.monotone h _ x.property⟩ =
      E.transition h ≫ (E.corepresentableBy i).homEquiv.symm x := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (by rw [homEquiv_transition_comp, Equiv.apply_symm_apply])
  rw [point, point, hx, op_comp, Functor.map_comp, Category.assoc, map_transition_ι]

private theorem map_comp_point (j : J) {B B' : CommAlgCat.{u} R} (f : B ⟶ B')
    (x : (E.piece j).toFunctor.obj B) :
    (algSpec (.of R)).map f.op ≫ E.point j x = E.point j ((E.piece j).toFunctor.map f x) := by
  rw [point, point, ← (E.corepresentableBy j).homEquiv_symm_comp, op_comp, Functor.map_comp,
    Category.assoc]

variable [IsDirectedOrder J]

omit [IsDirectedOrder J] in
private theorem exists_point_eq_comp_ι {B : CommAlgCat.{u} R} (j : J)
    (g : (algSpec (.of R)).obj (op B) ⟶ (algSpec (.of R)).obj (op (E.coordinateRing j))) :
    ∃ x, E.point j x = g ≫ E.ι j := by
  refine ⟨(E.corepresentableBy j).homEquiv (algSpec.fullyFaithful.preimage g).unop, ?_⟩
  rw [point, Equiv.symm_apply_apply, Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage]

private theorem exists_point_eq [Nonempty J] {B : CommAlgCat.{u} R}
    (f : (algSpec (.of R)).obj (op B) ⟶ E.union) : ∃ j x, E.point j x = f := by
  -- The object `j` of `E.schemeDiagram` is the scheme underlying `algSpec` of the coordinate ring.
  obtain ⟨j, g, hg⟩ : ∃ (j : J) (g : ((algSpec (.of R)).obj (op B)).left ⟶
      ((algSpec (.of R)).obj (op (E.coordinateRing j))).left), g ≫ (E.ι j).left = f.left :=
    Scheme.IsLocallyDirected.exists_comp_ι_eq E.schemeDiagram f.left
  have hw : g ≫ ((algSpec (.of R)).obj (op (E.coordinateRing j))).hom =
      ((algSpec (.of R)).obj (op B)).hom := by
    rw [← Over.w (E.ι j), ← Category.assoc, hg, Over.w f]
  obtain ⟨x, hx⟩ := E.exists_point_eq_comp_ι j (Over.homMk g hw)
  -- The morphism of schemes underlying `Over.homMk g hw` is `g`.
  exact ⟨j, x, hx.trans (Over.OverMorphism.ext ((Over.comp_left _ _).trans hg))⟩

private theorem point_eq_point_iff {i j : J} {B : CommAlgCat.{u} R}
    (x : (E.piece i).toFunctor.obj B) (y : (E.piece j).toFunctor.obj B) :
    E.point i x = E.point j y ↔ x.val = y.val := by
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  rw [← E.point_eq_of_le hi, ← E.point_eq_of_le hj, (E.point_injective k B).eq_iff,
    Subtype.mk.injEq]

omit [Small.{u} J] [IsDirectedOrder J] in
private theorem exists_mem_piece {B : CommAlgCat.{u} R} (x : (⨆ j, E.piece j).toFunctor.obj B) :
    ∃ j, x.val ∈ (E.piece j).obj B := by
  simpa only [Subfunctor.iSup_obj, Set.mem_iUnion] using x.property

/-- The point of the union given by an element of one of the pieces. -/
private noncomputable def unionPoint {B : CommAlgCat.{u} R}
    (x : (⨆ j, E.piece j).toFunctor.obj B) : (algSpec (.of R)).obj (op B) ⟶ E.union :=
  E.point (E.exists_mem_piece x).choose ⟨x.val, (E.exists_mem_piece x).choose_spec⟩

private theorem unionPoint_eq {B : CommAlgCat.{u} R} (x : (⨆ j, E.piece j).toFunctor.obj B) {j : J}
    (hj : x.val ∈ (E.piece j).obj B) : E.unionPoint x = E.point j ⟨x.val, hj⟩ :=
  (E.point_eq_point_iff _ _).2 rfl

private theorem unionPoint_bijective [Nonempty J] (B : CommAlgCat.{u} R) :
    Function.Bijective (E.unionPoint (B := B)) := by
  refine ⟨fun x y h ↦ Subtype.ext ((E.point_eq_point_iff _ _).1 h), fun f ↦ ?_⟩
  obtain ⟨j, x, rfl⟩ := E.exists_point_eq f
  exact ⟨⟨x.val, le_iSup E.piece j _ x.property⟩, E.unionPoint_eq _ x.property⟩

private theorem map_comp_unionPoint {B B' : CommAlgCat.{u} R} (f : B ⟶ B')
    (x : (⨆ j, E.piece j).toFunctor.obj B) :
    (algSpec (.of R)).map f.op ≫ E.unionPoint x =
      E.unionPoint ((⨆ j, E.piece j).toFunctor.map f x) := by
  obtain ⟨j, hj⟩ := E.exists_mem_piece x
  rw [E.unionPoint_eq x hj, map_comp_point]
  -- The union and the piece `j` both act on morphisms by `G.map f` on the underlying elements.
  exact (E.unionPoint_eq ((⨆ j, E.piece j).toFunctor.map f x) (j := j)
    ((E.piece j).map f hj)).symm

/-- **The points of the union.** A point of the union with values in an `R`-algebra `B` is an
element of `G(B)` that lies in one of the pieces, naturally in `B`. -/
noncomputable def unionPointsIso [Nonempty J] :
    (⨆ j, E.piece j).toFunctor ≅ (algebraPointsFunctor R).obj E.union :=
  -- `algebraPointsFunctor` sends `f` to precomposition with `(algSpec _).map f.op`.
  NatIso.ofComponents (fun B ↦ (Equiv.ofBijective _ (E.unionPoint_bijective B)).toIso)
    fun {_ _} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (E.map_comp_unionPoint f x).symm

/-- The point of the union given by an element `x` of the piece `j` is the morphism that classifies
`x`, followed by the inclusion of the piece. -/
theorem unionPointsIso_hom_app_apply [Nonempty J] {B : CommAlgCat.{u} R}
    (x : (⨆ j, E.piece j).toFunctor.obj B) {j : J} (hj : x.val ∈ (E.piece j).obj B) :
    E.unionPointsIso.hom.app B x =
      (algSpec (.of R)).map ((E.corepresentableBy j).homEquiv.symm ⟨x.val, hj⟩).op ≫ E.ι j :=
  -- By definition, the components of `E.unionPointsIso` are the maps `E.unionPoint`.
  E.unionPoint_eq x hj

/-- The point of the union given by an element `x` factors through the piece `j` exactly when `x`
lies in the piece `j`. -/
theorem exists_comp_ι_eq_unionPointsIso_hom_app_iff [Nonempty J] {B : CommAlgCat.{u} R}
    (x : (⨆ j, E.piece j).toFunctor.obj B) (j : J) :
    (∃ g, g ≫ E.ι j = E.unionPointsIso.hom.app B x) ↔ x.val ∈ (E.piece j).obj B := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hj ↦ ⟨_, (E.unionPointsIso_hom_app_apply x hj).symm⟩⟩
  obtain ⟨y, hy⟩ := E.exists_point_eq_comp_ι j g
  -- By definition, the components of `E.unionPointsIso` are the maps `E.unionPoint`.
  exact (E.point_eq_point_iff _ _).1 (hy.trans hg) ▸ y.property

omit [IsDirectedOrder J] in
/-- A point of the piece `j` lies in a smaller piece `i` of the union when the element of `G` over
the quotient by the corresponding prime lies in the subfunctor `i`. -/
theorem ι_mem_range_ι_iff {i j : J} (h : i ≤ j) (x : PrimeSpectrum (E.coordinateRing j)) :
    (E.ι j).left x ∈ Set.range (E.ι i).left ↔
      ((E.corepresentableBy j).homEquiv (CommAlgCat.quotientMk x.asIdeal)).val ∈
        (E.piece i).obj _ := by
  rw [ι_left, ι_left]
  exact (Scheme.IsLocallyDirected.ι_mem_range_ι_iff E.schemeDiagram (homOfLE h) x).trans
    (E.mem_range_schemeDiagram_map_iff (homOfLE h) x)

/-- **The union is quasi-compact exactly when the filtration stops**, that is, when one piece
contains all the others. -/
theorem compactSpace_union_iff [Nonempty J] :
    CompactSpace ↥E.union.left ↔ ∃ j, ∀ i, E.piece i ≤ E.piece j := by
  -- The scheme underlying `E.union` is the colimit of `E.schemeDiagram`.
  refine (Scheme.IsLocallyDirected.compactSpace_colimit_iff E.schemeDiagram).trans
    (exists_congr fun j ↦ ⟨fun _ i B x hx ↦ ?_, fun h ↦ ?_⟩)
  · have : IsIso ((Over.forget _).map (E.ι j)) := by rwa [Over.forget_map, ι_left]
    have : IsIso (E.ι j) := isIso_of_reflects_iso _ (Over.forget _)
    obtain ⟨y, hy⟩ := E.exists_point_eq_comp_ι j (E.point i ⟨x, hx⟩ ≫ inv (E.ι j))
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, point_eq_point_iff] at hy
    exact (show y.val = x from hy) ▸ y.property
  · suffices IsIso (E.ι j).left by rwa [ι_left] at this
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (eq_top_iff.2 fun x _ ↦ ?_)
    obtain ⟨i, y, rfl⟩ := E.exists_ι_apply_eq x
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    rw [← E.map_transition_ι hi, Over.comp_left, Scheme.Hom.comp_apply]
    exact (E.ι_mem_range_ι_iff hj _).2 (h k _ (Subtype.property _))

section Strata

variable [LocallyFiniteOrderBot J]

/-- The open and closed set of the points of the union that lie in the piece `j` and in no smaller
piece. -/
noncomputable def stratumOpens (j : J) : E.union.left.Opens :=
  (Scheme.IsLocallyDirected.stratum E.schemeDiagram j).toOpens

variable {E} in
/-- A point of the union lies in `E.stratumOpens j` when it lies in the piece `j` and in no smaller
piece. -/
@[simp]
theorem mem_stratumOpens_iff {j : J} {y : E.union.left} :
    y ∈ E.stratumOpens j ↔
      y ∈ Set.range (E.ι j).left ∧ ∀ i < j, y ∉ Set.range (E.ι i).left := by
  simp only [ι_left]
  -- `E.stratumOpens j` has the same points as the clopen set `stratum E.schemeDiagram j`.
  exact Scheme.IsLocallyDirected.mem_stratum_iff

/-- The points of a stratum form a closed set. -/
theorem isClosed_stratumOpens (j : J) : IsClosed (E.stratumOpens j : Set E.union.left) :=
  (Scheme.IsLocallyDirected.stratum E.schemeDiagram j).isClosed

/-- The **stratum** of `j`: the open and closed subscheme of the union on the points of the piece
`j` that lie in no smaller piece, as a scheme over `Spec R`. -/
-- The body is exposed so that the scheme `(E.stratum j).left` is seen to be `E.stratumOpens j`.
@[expose] noncomputable def stratum (j : J) : Over (Spec (.of R)) :=
  Over.mk ((E.stratumOpens j).ι ≫ E.union.hom)

/-- The inclusion of a stratum in the union. -/
noncomputable def stratumι (j : J) : E.stratum j ⟶ E.union :=
  Over.homMk (E.stratumOpens j).ι

/-- The inclusion of a stratum in the union is the inclusion of an open subscheme. Not a `simp`
lemma, since the results on the strata are stated for `(E.stratumι j).left`. -/
theorem stratumι_left (j : J) : (E.stratumι j).left = (E.stratumOpens j).ι :=
  (rfl)

/-- Every stratum is open in the union. -/
instance (j : J) : IsOpenImmersion (E.stratumι j).left :=
  E.stratumι_left j ▸ inferInstanceAs (IsOpenImmersion (E.stratumOpens j).ι)

/-- Every stratum is closed in the union. -/
instance (j : J) : IsClosedImmersion (E.stratumι j).left :=
  E.stratumι_left j ▸ (Scheme.Opens.isClosedImmersion_ι_iff _).mpr (E.isClosed_stratumOpens j)

/-- The inclusions of the strata are monomorphisms. -/
instance (j : J) : Mono (E.stratumι j) :=
  (Over.forget _).mono_of_mono_map (by rw [Over.forget_map]; infer_instance)

variable {E} in
/-- A point of the union lies in the stratum of `j` when it lies in the piece `j` and in no smaller
piece. -/
theorem mem_range_stratumι_iff {j : J} {y : E.union.left} :
    y ∈ Set.range (E.stratumι j).left ↔
      y ∈ Set.range (E.ι j).left ∧ ∀ i < j, y ∉ Set.range (E.ι i).left := by
  rw [stratumι_left, ← mem_stratumOpens_iff]
  exact Set.ext_iff.1 (E.stratumOpens j).range_ι y

/-- The strata are affine. -/
instance isAffine_stratum (j : J) : IsAffine (E.stratum j).left :=
  -- `(E.stratum j).left` is the open subscheme on the clopen set `stratum E.schemeDiagram j`.
  Scheme.IsLocallyDirected.isAffineOpen_stratum E.schemeDiagram j

/-- A property of morphisms that is Zariski local at the source holds for the structure morphism of
the stratum of `j` if it holds for the structure morphism of the piece `j`. -/
theorem property_stratum_hom (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] {j : J}
    (h : P ((algSpec (.of R)).obj (op (E.coordinateRing j))).hom) : P (E.stratum j).hom := by
  -- The stratum is an open subscheme of the piece `j`.
  have hr : Set.range (E.stratumι j).left ⊆ Set.range (E.ι j).left :=
    fun _ hy ↦ (mem_range_stratumι_iff.1 hy).1
  rw [← Over.w (E.stratumι j), ← IsOpenImmersion.lift_fac _ _ hr, Category.assoc, Over.w (E.ι j)]
  exact IsZariskiLocalAtSource.comp h (IsOpenImmersion.lift _ _ hr)

/-- The stratum of `j` is locally of finite type if the piece `j` is of finite type. -/
instance locallyOfFiniteType_stratum_hom (j : J) [Algebra.FiniteType R (E.coordinateRing j)] :
    LocallyOfFiniteType (E.stratum j).hom :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  E.property_stratum_hom @LocallyOfFiniteType <|
    AlgebraicGeometry.locallyOfFiniteType_algSpec_obj_hom R (E.coordinateRing j)

/-- The stratum of `j` is locally of finite presentation if the piece `j` is finitely presented. -/
instance locallyOfFinitePresentation_stratum_hom (j : J)
    [Algebra.FinitePresentation R (E.coordinateRing j)] :
    LocallyOfFinitePresentation (E.stratum j).hom :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
  E.property_stratum_hom @LocallyOfFinitePresentation <| by
    rw [algSpec_obj_hom]
    exact locallyOfFinitePresentation_SpecMap_algebraMap R (E.coordinateRing j)

/-- A point of the piece `j` lies in the stratum of `j` when the element of `G` over the quotient by
the corresponding prime lies in none of the smaller subfunctors. -/
theorem ι_mem_range_stratumι_iff {j : J} (x : PrimeSpectrum (E.coordinateRing j)) :
    (E.ι j).left x ∈ Set.range (E.stratumι j).left ↔
      ∀ i < j, ((E.corepresentableBy j).homEquiv (CommAlgCat.quotientMk x.asIdeal)).val ∉
        (E.piece i).obj _ :=
  mem_range_stratumι_iff.trans <| (and_iff_right ⟨x, rfl⟩).trans <|
    forall₂_congr fun _ hi ↦ not_congr (E.ι_mem_range_ι_iff hi.le x)

/-- **The union is the disjoint union of the strata**, as a scheme over `Spec R`. -/
theorem nonempty_isColimit_cofan_stratumι :
    Nonempty (IsColimit (Cofan.mk E.union E.stratumι)) :=
  -- By `stratumι_left`, the cofan of the `(E.stratumι j).left` is the cofan of the open subschemes
  -- `E.stratumOpens j`, which are the strata of `E.schemeDiagram`.
  (Scheme.IsLocallyDirected.nonempty_isColimit_cofan_stratum E.schemeDiagram).map fun h ↦
    isColimitOfReflects (Over.forget _)
      ((isColimitMapCoconeCofanMkEquiv (Over.forget _) E.stratum E.stratumι).symm h)

end Strata

end Union

end AffineClopenFiltration

end TauCeti
