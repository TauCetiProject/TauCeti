/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic
import TauCeti.AlgebraicGeometry.Modules.Clopen
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# The determinant of an extension of vector bundles of locally constant rank

Let `0 → E → F → G → 0` be a short exact sequence of finite locally free sheaves on a scheme `X`.
Their ranks are only locally constant, with `rank F = rank E + rank G`, and the determinant
`det E` is the invertible sheaf `⋀^{rank E} E` (`FiniteLocallyFreeSheaf.det`). This file constructs
the isomorphism

`det E ⊗ det G ≅ det F`

of invertible sheaves (`FiniteLocallyFreeSheaf.detShortExactIso`), and deduces that the class of
`det F` in the Picard group is the product of the classes of `det E` and `det G`
(`LineBundleClass.mk_det_of_shortExact`).

Over an open `U` on which `E` and `G` have constant ranks `a` and `b`, the restricted sequence is
a short exact sequence of vector bundles of constant ranks, and the isomorphism there
(`FiniteLocallyFreeSheaf.restrictDetShortExactIso`) is, through the identifications of the
restricted determinants with top exterior powers, the constant-rank determinant of the extension
`FiniteLocallyFreeSheaf.determinantShortExactIso`, which wedges sections of `E` with lifts of
sections of `G`, the subsheaf first. The loci `{rank E = a} ∩ {rank G = b}` form a cover
of `X` by pairwise disjoint opens, along which these isomorphisms glue
(`Scheme.Modules.isoOfClopenCover`); the glued isomorphism restricts to them
(`FiniteLocallyFreeSheaf.pullback_map_detShortExactIso_hom`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.restrictDetShortExactIso`: over an open where
  `E` and `G` have constant ranks, the determinant of the restricted extension;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.detShortExactIso`: the isomorphism
  `det E ⊗ det G ≅ det F` of invertible sheaves;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_shortExact`: the class of `det F` in the
  Picard group is the product of the classes of `det E` and `det G`.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16(d)
* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open scoped Function

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
  {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}

/-- The restriction of `E` to an open `U`, as a finite locally free sheaf on `U` whose underlying
module is the pullback of `E` along the inclusion of `U`. It equals `(pullback U.ι).obj E`
(`pullback_obj_eq_restrictObj`); it is built directly so that the pulled-back maps of a short exact
sequence have exactly its underlying modules as source and target. -/
private def restrictObj (E : FiniteLocallyFreeSheaf X) (U : X.Opens) : FiniteLocallyFreeSheaf U :=
  ⟨(Scheme.Modules.pullback U.ι).obj E.obj,
    Scheme.Modules.isLocallyFree_pullback U.ι E.obj,
    Scheme.Modules.isFinitePresentation_pullback U.ι E.obj⟩

/-- `restrictObj E U` is the pullback of `E` along the inclusion of `U`. -/
private lemma pullback_obj_eq_restrictObj (E : FiniteLocallyFreeSheaf X) (U : X.Opens) :
    (pullback U.ι).obj E = restrictObj E U :=
  ObjectProperty.FullSubcategory.ext (pullback_obj_obj U.ι E)

/-- The restriction of `E` to an open `U` on which it has constant rank `a`, as a vector bundle of
rank `a` on `U`. -/
private def restrictFixedRank (E : FiniteLocallyFreeSheaf X) (U : X.Opens) {a : ℕ}
    (ha : ∀ x ∈ U, E.rank x = a) : FixedRank U a :=
  ⟨restrictObj E U, (isConstantRank_iff _ a).2 fun x ↦ by
    rw [← pullback_obj_eq_restrictObj, rank_pullback_apply]
    exact ha _ x.property⟩

/-- Over an open `U` on which `E` has constant rank `a`, the restriction of `det E` to `U` is the
top exterior power `⋀ᵃ (E|_U)`. -/
private def pullbackDetIsoDeterminant (E : FiniteLocallyFreeSheaf X) (U : X.Opens) {a : ℕ}
    (ha : ∀ x ∈ U, E.rank x = a) :
    (InvertibleSheaf.pullback U.ι).obj (det E) ≅
      (determinant U a).obj (restrictFixedRank E U ha) :=
  pullbackDetIso U.ι E ≪≫ eqToIso (congrArg det (pullback_obj_eq_restrictObj E U)) ≪≫
    detIsoDeterminant (restrictFixedRank E U ha)

/-- Pullback along the inclusion of an open preserves short exact sequences. -/
private lemma shortExact_restrict (h : (ShortComplex.mk f g hz).ShortExact) (U : X.Opens) :
    (ShortComplex.mk ((Scheme.Modules.pullback U.ι).map f) ((Scheme.Modules.pullback U.ι).map g)
      (by rw [← Functor.map_comp, hz, Functor.map_zero])).ShortExact :=
  h.map_of_exact (Scheme.Modules.pullback U.ι)

/-- **The determinant of an extension over an open of constant ranks.** Over an open `U` on which
`E` and `G` have constant ranks `a` and `b`, the isomorphism `det E ⊗ det G ≅ det F` of the
restrictions to `U`: the constant-rank determinant `determinantShortExactIso` of the restricted
extension `0 → E|_U → F|_U → G|_U → 0`, read through the comparisons `pullbackDetIso` and
`detIsoDeterminant` of the restricted determinants with the top exterior powers `⋀ᵃ (E|_U)`,
`⋀ᵇ (G|_U)` and `⋀ᵃ⁺ᵇ (F|_U)`. The constant-rank isomorphism wedges sections of `E|_U` with lifts
of sections of `G|_U`, the subsheaf first. -/
def restrictDetShortExactIso (h : (ShortComplex.mk f g hz).ShortExact) (U : X.Opens)
    {a b : ℕ} (ha : ∀ x ∈ U, E.rank x = a) (hb : ∀ x ∈ U, G.rank x = b) :
    (InvertibleSheaf.pullback U.ι).obj (InvertibleSheaf.tensorProduct (det E) (det G)) ≅
      (InvertibleSheaf.pullback U.ι).obj (det F) :=
  InvertibleSheaf.pullbackTensorProductIso U.ι (det E) (det G) ≪≫
    InvertibleSheaf.tensorProductCongrLeft (pullbackDetIsoDeterminant E U ha) ≪≫
    InvertibleSheaf.tensorProductCongrRight (pullbackDetIsoDeterminant G U hb) ≪≫
    determinantShortExactIso (E := restrictFixedRank E U ha) (G := restrictFixedRank G U hb)
      (F := restrictFixedRank F U fun x hx ↦ by rw [rank_apply_of_shortExact h, ha x hx, hb x hx])
      (shortExact_restrict h U) ≪≫
    (pullbackDetIsoDeterminant F U _).symm

/-- The open set where `E` has rank `a` and `G` has rank `b`. -/
private abbrev rankPairLocus (E G : FiniteLocallyFreeSheaf X) (p : ULift.{u} (ℕ × ℕ)) :
    X.Opens :=
  (E.rankLocus p.down.1).toOpens ⊓ (G.rankLocus p.down.2).toOpens

private lemma iSup_rankPairLocus (E G : FiniteLocallyFreeSheaf X) :
    ⨆ p, rankPairLocus E G p = ⊤ :=
  eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2
    ⟨⟨(E.rank x, G.rank x)⟩, mem_toOpens_rankLocus.2 rfl, mem_toOpens_rankLocus.2 rfl⟩

private lemma pairwise_disjoint_rankPairLocus (E G : FiniteLocallyFreeSheaf X) :
    Pairwise (Disjoint on rankPairLocus E G) := by
  intro p q hpq
  refine disjoint_iff_inf_le.2 fun x ⟨hp, hq⟩ ↦ hpq (ULift.ext (Prod.ext ?_ ?_))
  · exact (mem_toOpens_rankLocus.1 hp.1).symm.trans (mem_toOpens_rankLocus.1 hq.1)
  · exact (mem_toOpens_rankLocus.1 hp.2).symm.trans (mem_toOpens_rankLocus.1 hq.2)

/-- The determinant of the extension, pulled back to the locus where `E` and `G` have ranks
`p = (a, b)`, as an isomorphism of pulled-back `𝒪_X`-modules. -/
private def pullbackRankPairLocusIso (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (Scheme.Modules.pullback (rankPairLocus E G p).ι).obj
        (InvertibleSheaf.tensorProduct (det E) (det G)).obj ≅
      (Scheme.Modules.pullback (rankPairLocus E G p).ι).obj (det F).obj :=
  (SheafOfModules.isInvertible _).ι.mapIso
    (restrictDetShortExactIso h (rankPairLocus E G p)
      (fun _ hx ↦ mem_toOpens_rankLocus.1 (TopologicalSpace.Opens.mem_inf.1 hx).1)
      fun _ hx ↦ mem_toOpens_rankLocus.1 (TopologicalSpace.Opens.mem_inf.1 hx).2)

/-- The forward map of `pullbackRankPairLocusIso` is `restrictDetShortExactIso` on underlying
modules. -/
private lemma pullbackRankPairLocusIso_hom (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (pullbackRankPairLocusIso h p).hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj _ _).symm ≫
        (restrictDetShortExactIso h (rankPairLocus E G p)
          (fun _ hx ↦ mem_toOpens_rankLocus.1 (TopologicalSpace.Opens.mem_inf.1 hx).1)
          fun _ hx ↦ mem_toOpens_rankLocus.1 (TopologicalSpace.Opens.mem_inf.1 hx).2).hom.hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj _ _) :=
  -- Both `eqToHom`s are identities: the underlying module of a pulled-back line bundle is the
  -- pulled-back module.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The determinant of the extension, restricted to the locus where `E` and `G` have ranks
`p = (a, b)`, as an isomorphism of restricted `𝒪_X`-modules. -/
private def restrictRankPairLocusIso (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (restrictFunctor (rankPairLocus E G p).ι).obj
        (InvertibleSheaf.tensorProduct (det E) (det G)).obj ≅
      (restrictFunctor (rankPairLocus E G p).ι).obj (det F).obj :=
  (restrictFunctorIsoPullback (rankPairLocus E G p).ι).app _ ≪≫ pullbackRankPairLocusIso h p ≪≫
    ((restrictFunctorIsoPullback (rankPairLocus E G p).ι).app _).symm

/-- **The determinant of an extension of vector bundles.** For a short exact sequence
`0 → E → F → G → 0` of finite locally free sheaves, of locally constant ranks, the isomorphism
`det E ⊗ det G ≅ det F` of invertible sheaves. On the locus where `E` and `G` have ranks `a` and
`b` it is `restrictDetShortExactIso` (`pullback_map_detShortExactIso_hom`), the constant-rank
determinant of the restricted extension, which wedges sections of `E` with lifts of sections of
`G`, the subsheaf first. -/
def detShortExactIso (h : (ShortComplex.mk f g hz).ShortExact) :
    InvertibleSheaf.tensorProduct (det E) (det G) ≅ det F :=
  ObjectProperty.isoMk _ <| Scheme.Modules.isoOfClopenCover (rankPairLocus E G)
    (iSup_rankPairLocus E G) (pairwise_disjoint_rankPairLocus E G) (restrictRankPairLocusIso h)

/-- **Characterization of `detShortExactIso`.** Over the locus `{rank E = a} ∩ {rank G = b}`, the
determinant of the extension is the constant-rank determinant `restrictDetShortExactIso` of the
restricted extension. Since these loci cover `X`, this determines `detShortExactIso`. -/
theorem pullback_map_detShortExactIso_hom (h : (ShortComplex.mk f g hz).ShortExact) (a b : ℕ) :
    (InvertibleSheaf.pullback
        (Scheme.Opens.ι ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens))).map
        (detShortExactIso h).hom =
      (restrictDetShortExactIso h ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens)
        (fun _ hx ↦ mem_toOpens_rankLocus.1 (TopologicalSpace.Opens.mem_inf.1 hx).1)
        fun _ hx ↦ mem_toOpens_rankLocus.1 (TopologicalSpace.Opens.mem_inf.1 hx).2).hom := by
  ext1
  have hglue := Scheme.Modules.restrictFunctor_map_isoOfClopenCover_hom (rankPairLocus E G)
    (iSup_rankPairLocus E G) (pairwise_disjoint_rankPairLocus E G) (restrictRankPairLocusIso h)
    ⟨(a, b)⟩
  -- Pullback along the inclusion is restriction, under which the glued isomorphism is the
  -- prescribed local one.
  rw [InvertibleSheaf.pullback_map, ← NatIso.naturality_1 (restrictFunctorIsoPullback _),
    detShortExactIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, hglue]
  simp [restrictRankPairLocusIso, pullbackRankPairLocusIso_hom]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
  {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}

/-- **The determinant is multiplicative on extensions.** For a short exact sequence
`0 → E → F → G → 0` of finite locally free sheaves, of locally constant ranks, the class of
`det F` in the Picard group is the product of the classes of `det E` and `det G`. -/
theorem mk_det_of_shortExact (h : (ShortComplex.mk f g hz).ShortExact) :
    mk (det F) = mk (det E) * mk (det G) := by
  rw [← mk_tensorProduct, mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (detShortExactIso h).symm⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
