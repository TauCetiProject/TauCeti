/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.ContractedProduct
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Torsor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Henselian
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.RingTheory.Henselian.Ideal

/-!
# Torsors over henselian local rings

Let `R` be a henselian local ring with residue field `κ` and `G` a smooth group scheme over
`Spec R`. A `G`-torsor `X`, for any topology coarser than the fpqc topology, is smooth over `R`, so
by Hensel's lemma every `κ`-point of its special fibre lifts to a section: `X` has a section exactly
when its special fibre has one. When `G` is affine, the special fibre determines an fppf `G`-torsor
up to isomorphism: for fppf torsors `X` and `Y` the equivariant morphisms `X ⟶ Y` are the sections
of the contracted product `X ×^G Y`, which is again smooth over `R`, so an equivariant morphism of
special fibres implies an equivariant morphism over `R`. This is the injectivity of the restriction
map `H¹(R, G) → H¹(κ, G)` for the fppf topology.

When `κ` is finite, Lang's theorem supplies `κ`-points. So for `G` smooth with connected special
fibre every `G`-torsor, for any topology coarser than the fpqc topology, has a section over `R`, and
`H¹(R, G) = 1` for the fppf topology and `G` affine. This applies to the completed local rings `𝒪_v`
of a curve over a finite field. The same holds over a scheme `N` with the discrete topology and
finite residue fields, for instance a finite scheme over a finite field with all its nilpotents: `N`
is the disjoint union of the spectra of its local rings, which are henselian. Smoothness of `G`
cannot be dropped: over `R = 𝔽_p⟦t⟧`, the kernel `α_p` of Frobenius on the additive group is
connected and finite flat, but `x ^ p = t` defines an `α_p`-torsor with no section.

The lifting results are stated for torsors over an arbitrary scheme `S`, for a topology coarser than
the fpqc topology, and a morphism `j : Spec R ⟶ S`: a section of the base change of `X` along `j` is
a lift of `j` to `X` (`CategoryTheory.Over.exists_comp_pullback_obj_hom_eq_iff`).

## Main results

* `TauCeti.GroupScheme.exists_comp_hom_eq_iff_localClosedPoint`: a torsor under a smooth group
  scheme, for a topology coarser than the fpqc topology, has a section over `R` if and only if it
  has one over the residue field.
* `TauCeti.GroupScheme.exists_isModHom_iff_pullback_localClosedPoint`: there is an equivariant
  morphism from a torsor to a smooth affine scheme with an action of `G` if and only if there is
  one on special fibres.
* `TauCeti.GroupScheme.mk_toTorsor_eq_mk_toTorsor_iff_pullback_localClosedPoint`: two torsors
  under a smooth affine group scheme have the same class if and only if their special fibres do.
* `TauCeti.GroupScheme.exists_comp_hom_eq_of_finite_residueField` and
  `TauCeti.GroupScheme.subsingleton_nonabelianH1_of_finite_residueField`: over a finite residue
  field, a torsor under a smooth group scheme with connected special fibre has a section over `R`,
  for every topology coarser than the fpqc topology. If the group scheme is also affine, all fppf
  torsors under its sheaf of points are trivial.
* `TauCeti.GroupScheme.exists_comp_hom_eq_of_discreteTopology` and
  `TauCeti.GroupScheme.subsingleton_nonabelianH1_of_discreteTopology`: the same over a scheme with
  the discrete topology and finite residue fields, for `G` smooth with connected fibres.

## References

* A. Grothendieck, *Le groupe de Brauer III*, Théorème 11.7, for the comparison of the cohomology
  of a smooth group scheme over a henselian local ring with that of its special fibre.
* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry IsLocalRing
open scoped MonObj Obj

universe w u

namespace TauCeti.GroupScheme

variable (R : CommRingCat.{u}) [HenselianLocalRing R]

section Lift

variable {S : Scheme.{u}} (j : Spec R ⟶ S) {G : Grp (Over S)} {X : Over S} [ModObj G.X X]

/-- **Torsors under smooth group schemes over a henselian local ring.** For a torsor `X` under a
smooth group scheme over `S`, for a topology coarser than the fpqc topology, a morphism
`j : Spec R ⟶ S` lifts to `X` if and only if its restriction to the residue field does. -/
theorem exists_comp_hom_eq_iff_localClosedPoint [Smooth G.X.hom]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) :
    (∃ s : Spec R ⟶ X.left, s ≫ X.hom = j) ↔
      ∃ x : Spec (.of (ResidueField R)) ⟶ X.left, x ≫ X.hom = R.localClosedPoint ≫ j := by
  have := smooth_of_isTorsor hJ h
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨R.localClosedPoint ≫ s, by rw [Category.assoc, hs]⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨s, hs, -⟩ := R.exists_lift_localClosedPoint_comp j X.hom x hx
  exact ⟨s, hs⟩

/-- **Triviality of torsors over a henselian local ring with finite residue field.** Let `X` be a
torsor under a smooth group scheme `G` over `S`, for a topology coarser than the fpqc topology. A
morphism `j : Spec R ⟶ S` lifts to `X` if the residue field of `R` is finite and the fibre of `G`
over the image in `S` of the closed point is connected. -/
theorem exists_comp_hom_eq_of_finite_residueField [Finite (ResidueField R)] [Smooth G.X.hom]
    [hG : ConnectedSpace (G.X.hom.fiber (j (closedPoint R)))]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) :
    ∃ s : Spec R ⟶ X.left, s ≫ X.hom = j := by
  rw [exists_comp_hom_eq_iff_localClosedPoint R j hJ h]
  let p := R.localClosedPoint ≫ j
  let : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X) :=
    (Over.pullback p).modObjObj G.X X
  have hp : p (closedPoint (ResidueField R)) = j (closedPoint R) :=
    (R.localClosedPoint.comp_apply j _).trans
      (congrArg j ((congrArg _ (Subsingleton.elim _ _)).trans R.localClosedPoint_apply))
  -- The scheme underlying the base change of `G` along `p` is the pullback of `G ⟶ S` along `p`.
  have : ConnectedSpace ((Over.pullback p).mapGrp.obj G).X.left :=
    have : ConnectedSpace (G.X.hom.fiber (p (closedPoint (ResidueField R)))) := hp ▸ hG
    connectedSpace_pullback_of_section (Over.w η[G.X]) p
  have : LocallyOfFinitePresentation ((Over.pullback p).mapGrp.obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom p))
  obtain ⟨x⟩ := nonempty_rationalPoint_of_isTorsor (ResidueField R) hJ (isTorsor_pullback_obj p h)
  have hp := (Over.exists_comp_pullback_obj_hom_eq_iff p X (𝟙 _)).1 ⟨x.left, Over.w x⟩
  rwa [Category.id_comp] at hp

omit R [HenselianLocalRing R] in
/-- **Triviality of torsors over a discrete scheme with finite residue fields.** Let `X` be a torsor
under a smooth group scheme `G` over `S`, for a topology coarser than the fpqc topology. A morphism
`j : N ⟶ S` lifts to `X` if `N` has the discrete topology and finite residue fields and the fibres
of `G` over the image of `N` are connected. This applies to finite schemes `N` over a finite field,
which need not be reduced. -/
theorem exists_comp_hom_eq_of_discreteTopology {N : Scheme.{u}} [DiscreteTopology N]
    [∀ x : N, Finite (N.residueField x)] (j : N ⟶ S) [Smooth G.X.hom]
    [∀ x : N, ConnectedSpace (G.X.hom.fiber (j x))]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) :
    ∃ s : N ⟶ X.left, s ≫ X.hom = j := by
  have key (x : N) : ∃ s : Spec (N.presheaf.stalk x) ⟶ X.left,
      s ≫ X.hom = N.fromSpecStalk x ≫ j := by
    -- `N.residueField x` is by definition the residue field of the stalk at `x`.
    have : Finite (ResidueField (N.presheaf.stalk x)) := ‹∀ x : N, Finite (N.residueField x)› x
    have hx : (N.fromSpecStalk x ≫ j) (closedPoint (N.presheaf.stalk x)) = j x :=
      ((N.fromSpecStalk x).comp_apply j _).trans (congrArg j Scheme.fromSpecStalk_closedPoint)
    have : ConnectedSpace
        (G.X.hom.fiber ((N.fromSpecStalk x ≫ j) (closedPoint (N.presheaf.stalk x)))) :=
      hx ▸ inferInstance
    exact exists_comp_hom_eq_of_finite_residueField _ _ hJ h
  choose s hs using key
  obtain ⟨hN⟩ := N.nonempty_isColimit_cofanMk_fromSpecStalk
  refine ⟨Cofan.IsColimit.desc hN s, Cofan.IsColimit.hom_ext hN _ _ fun x ↦ ?_⟩
  exact (Cofan.IsColimit.fac_assoc hN s x _).trans (hs x)

end Lift

section Classification

variable {G : Grp (Over (Spec R))} {X Y : Over (Spec R)} [ModObj G.X X] [ModObj G.X Y]

/-- For a `G`-torsor `X` over a henselian local ring and a smooth affine scheme `Y` with an action
of `G`, there is a `G`-equivariant morphism `X ⟶ Y` if and only if there is an equivariant morphism
between their special fibres. No hypothesis on `G` is needed. -/
theorem exists_isModHom_iff_pullback_localClosedPoint [IsAffineHom Y.hom] [Smooth Y.hom]
    (h : (Scheme.fppfTopology.over (Spec R)).IsTorsor G X) :
    letI F := Over.pullback R.localClosedPoint
    letI : ModObj (F.mapGrp.obj G).X (F.obj X) := F.modObjObj G.X X
    letI : ModObj (F.mapGrp.obj G).X (F.obj Y) := F.modObjObj G.X Y
    (∃ f : X ⟶ Y, IsModHom G.X f) ↔
      ∃ f : F.obj X ⟶ F.obj Y, IsModHom (F.mapGrp.obj G).X f := by
  let F := Over.pullback R.localClosedPoint
  let : ModObj (F.mapGrp.obj G).X (F.obj X) := F.modObjObj G.X X
  let : ModObj (F.mapGrp.obj G).X (F.obj Y) := F.modObjObj G.X Y
  have (S : Scheme.{u}) : (Scheme.fppfTopology.over S).WEqualsLocallyBijective (Type (u + 1)) :=
    GrothendieckTopology.wEqualsLocallyBijective_type_max.{0, u, u + 1} _
  rw [← exists_section_contractedProductScheme_iff.{u + 1, u} h Y]
  refine Iff.trans ?_
    (exists_section_contractedProductScheme_iff.{u + 1, u} (isTorsor_pullback_obj _ h) (F.obj Y))
  have := smooth_contractedProductScheme.{u + 1, u} h Y
  let e := pullbackContractedProductSchemeIso.{u + 1, u} R.localClosedPoint h Y
  -- A section of the special fibre of `X ×^G Y` lifts to a section over `R`, by smoothness.
  have key := Over.exists_comp_pullback_obj_hom_eq_iff R.localClosedPoint
    ((h.toTorsor.{u + 1}).contractedProductScheme Y) (𝟙 _)
  rw [Category.id_comp] at key
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := key.2 ⟨R.localClosedPoint ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩
    exact ⟨t ≫ e.hom.left, by rw [Category.assoc, Over.w e.hom, ht]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := key.1 ⟨s ≫ e.inv.left, by rw [Category.assoc, Over.w e.inv, hs]⟩
    obtain ⟨t, ht, -⟩ := R.exists_lift_localClosedPoint _ x hx
    exact ⟨t, ht⟩

/-- **The special fibre determines a torsor.** Two torsors under a smooth affine group scheme over a
henselian local ring have the same class if and only if their special fibres have the same class,
that is, `H¹(R, G) → H¹(κ, G)` is injective. -/
theorem mk_toTorsor_eq_mk_toTorsor_iff_pullback_localClosedPoint [IsAffineHom G.X.hom]
    [Smooth G.X.hom] (hX : (Scheme.fppfTopology.over (Spec R)).IsTorsor G X)
    (hY : (Scheme.fppfTopology.over (Spec R)).IsTorsor G Y) :
    letI F := Over.pullback R.localClosedPoint
    letI : ModObj (F.mapGrp.obj G).X (F.obj X) := F.modObjObj G.X X
    letI : ModObj (F.mapGrp.obj G).X (F.obj Y) := F.modObjObj G.X Y
    Sheaf.NonabelianH1.mk hX.toTorsor.{w} = Sheaf.NonabelianH1.mk hY.toTorsor.{w} ↔
      Sheaf.NonabelianH1.mk (isTorsor_pullback_obj R.localClosedPoint hX).toTorsor.{w} =
        Sheaf.NonabelianH1.mk (isTorsor_pullback_obj R.localClosedPoint hY).toTorsor.{w} := by
  have := isAffineHom_of_isTorsor Scheme.fppfTopology_le_fpqcTopology hY
  have := smooth_of_isTorsor Scheme.fppfTopology_le_fpqcTopology hY
  let F := Over.pullback R.localClosedPoint
  let : ModObj (F.mapGrp.obj G).X (F.obj X) := F.modObjObj G.X X
  let : ModObj (F.mapGrp.obj G).X (F.obj Y) := F.modObjObj G.X Y
  exact (GrothendieckTopology.IsTorsor.mk_toTorsor_eq_mk_toTorsor_iff _ _).trans
    ((exists_isModHom_iff_pullback_localClosedPoint R hX).trans
      (GrothendieckTopology.IsTorsor.mk_toTorsor_eq_mk_toTorsor_iff _ _).symm)

/-- Over a henselian local ring with finite residue field, all torsors under the sheaf of points of
a smooth affine group scheme with connected special fibre are trivial: `H¹(R, G) = 1` for the fppf
topology. -/
theorem subsingleton_nonabelianH1_of_finite_residueField [Finite (ResidueField R)]
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace (G.X.hom.fiber (closedPoint R))] :
    Subsingleton (Sheaf.NonabelianH1
      ((Scheme.fppfTopology.over (Spec R)).uliftYonedaGrp.{w}.obj G)) :=
  -- The identity of `Spec R` fixes the closed point by definition.
  have : ConnectedSpace (G.X.hom.fiber (𝟙 (Spec R) (closedPoint R))) :=
    ‹ConnectedSpace (G.X.hom.fiber (closedPoint R))›
  subsingleton_nonabelianH1_iff.2 fun _ _ h ↦
    exists_comp_hom_eq_of_finite_residueField R (𝟙 _) Scheme.fppfTopology_le_fpqcTopology h

omit R [HenselianLocalRing R] G in
/-- Over a scheme with the discrete topology and finite residue fields, for instance a finite scheme
over a finite field, all torsors under the sheaf of points of a smooth affine group scheme with
connected fibres are trivial: `H¹(N, G) = 1` for the fppf topology. -/
theorem subsingleton_nonabelianH1_of_discreteTopology {N : Scheme.{u}} [DiscreteTopology N]
    [∀ x : N, Finite (N.residueField x)] {G : Grp (Over N)} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [∀ x : N, ConnectedSpace (G.X.hom.fiber x)] :
    Subsingleton (Sheaf.NonabelianH1 ((Scheme.fppfTopology.over N).uliftYonedaGrp.{w}.obj G)) :=
  -- The identity of `N` fixes every point by definition.
  have (x : N) : ConnectedSpace (G.X.hom.fiber (𝟙 N x)) :=
    ‹∀ x : N, ConnectedSpace (G.X.hom.fiber x)› x
  subsingleton_nonabelianH1_iff.2 fun _ _ h ↦
    exists_comp_hom_eq_of_discreteTopology (𝟙 _) Scheme.fppfTopology_le_fpqcTopology h

end Classification

end TauCeti.GroupScheme
