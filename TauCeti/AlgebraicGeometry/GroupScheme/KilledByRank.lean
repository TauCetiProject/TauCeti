/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Algebra.AlgebraicGroup.KilledByRank
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.AlgebraicGeometry.Over.LocallyConstant
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Finite locally free commutative group schemes are killed by their rank

Let `G` be a finite locally free commutative group scheme over an arbitrary scheme `S`, of
constant rank `n`. Then every point of `G` is killed by `n`: for every scheme `X` over `S` and
every `x : X ⟶ G` over `S`, the `n`-th power of `x` in the group of `X`-valued points is the
unit. This is Deligne's theorem. It is what makes a point of exact order `n` of an elliptic curve
an `n`-torsion point, and the kernel of an isogeny of degree `n` a subgroup killed by `n`.

The affine case is `TauCeti.AlgHom.convPow_eq_one_of_rankAtStalk`, stated for a commutative and
cocommutative Hopf algebra which is finite flat of constant stalk rank. Over `Spec R`, the
group scheme `G` is the Hopf spectrum of its coordinate Hopf algebra
(`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraGrpIso`), whose
local rank is the rank of `G` (`finrank_eq_rankAtStalk_coordinateHopfAlgebra`), and Mathlib's
`AlgebraicGeometry.Spec.mapMulEquiv` identifies the points of a Hopf spectrum with the
convolution group, so every point of the Hopf spectrum is killed by `n`. Over a general base, it
suffices to show that the identity of `G` is killed by `n`. This is checked on the cover of `G` by
its base changes to the affine opens of `S`: base change is a monoidal functor, so it commutes with
powers in the groups of points.

## Main results

* `TauCeti.AlgebraicGeometry.Spec.pow_eq_one_of_rankAtStalk`: the Hopf spectrum of a commutative
  and cocommutative Hopf algebra which is finite flat of constant stalk rank `n` is killed by `n`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.pow_eq_one_of_finrank`: a finite locally
  free commutative group scheme of constant rank `n` is killed by `n`.
* `TauCeti.GroupScheme.pow_eq_one_of_finrank_of_mono`: a finite locally free subgroup of constant
  rank `n` in a commutative group scheme is killed by `n` after its inclusion.
* `TauCeti.GroupScheme.overDesc_finrank_pow_eq_one`: a finite locally free commutative group scheme
  is killed by its rank, as a locally constant function on the base.
* `TauCeti.GroupScheme.pow_eq_one_of_finrank_of_le_ker`: every point of a commutative group scheme
  lying on a finite locally free closed subgroup of constant rank `n` is killed by `n`.

## References

* J. Tate and F. Oort, *Group schemes of prime order*, Ann. Sci. École Norm. Sup. (4) 3 (1970),
  1–21, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.12.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.AlgebraicGeometry

namespace Spec

/-- Every point of the Hopf spectrum of a commutative and cocommutative Hopf algebra which is
finite flat of constant stalk rank `n` is killed by `n`: for every scheme `X` over `Spec R` and
every `x : X ⟶ Spec H` over `Spec R`, the `n`-th power of `x` in the group of `X`-valued points is
the unit. -/
theorem pow_eq_one_of_rankAtStalk {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Coalgebra.IsCocomm R H] [Module.Finite R H] [Module.Flat R H] {n : ℕ}
    (hn : ∀ p, Module.rankAtStalk (R := R) H p = n) {X : Over (Spec (CommRingCat.of R))}
    (x : X ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) : x ^ n = 1 := by
  -- It suffices to treat the universal point, the identity of `Spec H`.
  suffices hid : (𝟙 ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))) ^ n = 1 by
    rw [← Category.comp_id x, ← MonObj.comp_pow, hid, MonObj.comp_one]
  have h : AlgebraicGeometry.Spec.mapMulEquiv (toConv (AlgHom.id R H)) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    rw [CommHopfAlgCat.mapMulEquiv_left, Over.id_left]
    -- `CommRingCat.ofHom (AlgHom.id R H)` is the identity of `CommRingCat.of H`, and the
    -- underlying scheme of `(Spec H).asOver _` is `Spec H`.
    exact Spec.map_id _
  rw [← h, ← map_pow, TauCeti.AlgHom.convPow_eq_one_of_rankAtStalk hn, map_one]

end Spec

namespace FiniteFlatCommGroupScheme

/-- The identity of a finite locally free commutative group scheme of constant rank `n` over an
affine base is killed by `n`. -/
private theorem pow_id_eq_one_of_isAffine {R : CommRingCat.{u}}
    (G : FiniteFlatCommGroupScheme (Spec R)) {n : ℕ} (hn : ∀ s, G.structureMap.finrank s = n) :
    (𝟙 G.toOver) ^ n = 1 := by
  let A := Grp.mk G.toOver
  let G' := (toAffine R).obj G
  let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G'
  -- `A` is the Hopf spectrum of its coordinate Hopf algebra `H`.
  let e : (hopfSpec (CommRingCat.of R)).obj (op H.obj) ≅ A :=
    FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraGrpIso R G'
  have hH : ∀ p, Module.rankAtStalk (R := R) H p = n := fun p => by
    rw [← FiniteLocallyFreeCommAffineGroupSchemeCat.finrank_eq_rankAtStalk_coordinateHopfAlgebra
      R G' p]
    exact hn p
  -- The Hopf spectrum is the group object on `(Spec H).asOver (Spec R)` by
  -- `hopfSpec_obj_eq_asOver`, which holds by `rfl`; rewriting along it is blocked by the
  -- dependent group-object instance, so the comparison is made by `exact`.
  have h1 : (𝟙 ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X) ^ n = 1 :=
    Spec.pow_eq_one_of_rankAtStalk (H := H) hH _
  have hφ : e.hom.hom.hom ^ n = 1 := by
    rw [← Category.id_comp e.hom.hom.hom, ← MonObj.pow_comp, h1, MonObj.one_comp]
  calc (𝟙 G.toOver) ^ n = (e.inv.hom.hom ≫ e.hom.hom.hom) ^ n := by
        rw [← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom]
    _ = e.inv.hom.hom ≫ e.hom.hom.hom ^ n := (MonObj.comp_pow _ _ _).symm
    _ = 1 := by rw [hφ, MonObj.comp_one]

/-- **Deligne's theorem.** Let `G` be a finite locally free commutative group scheme over `S`
whose rank is `n` at every point of `S`. Then every point `x : X ⟶ G` over `S` is killed by
`n`: its `n`-th power in the group of `X`-valued points of `G` is the unit. -/
theorem pow_eq_one_of_finrank {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) {n : ℕ}
    (hn : ∀ s, G.structureMap.finrank s = n) {X : Over S} (x : X ⟶ G.toOver) : x ^ n = 1 := by
  -- It suffices to treat the universal point, the identity of `G`.
  suffices h : (𝟙 G.toOver) ^ n = 1 by
    rw [← Category.comp_id x, ← MonObj.comp_pow, h, MonObj.comp_one]
  apply Over.OverMorphism.ext
  -- Check the equality on the base changes of `G` to the affine opens of `S`.
  refine Scheme.Cover.hom_ext (S.affineCover.pullback₁ G.structureMap) _ _ fun i => ?_
  let g := S.affineCover.f i
  -- The base change of `G` to `g` is the group object `(Over.pullback g).mapGrp.obj G`.
  have hG : (𝟙 ((Over.pullback g).mapGrp.obj (Grp.mk G.toOver)).X) ^ n = 1 := by
    have hrank : ∀ y, ((Over.pullback g).mapGrp.obj (Grp.mk G.toOver)).X.hom.finrank y = n :=
      fun y => (Scheme.Hom.finrank_pullback_snd G.structureMap g y).trans (hn _)
    rw [← G.grpMk_baseChange g] at hrank ⊢
    exact pow_id_eq_one_of_isAffine (G.baseChange g) hrank
  have key : (Over.pullback g).map ((𝟙 G.toOver) ^ n) = (Over.pullback g).map 1 := by
    rw [← Functor.homMonoidHom_apply, map_pow, Functor.homMonoidHom_apply,
      CategoryTheory.Functor.map_id, Functor.map_one]
    exact hG
  have := congrArg (fun k => k.left ≫ pullback.fst G.structureMap g) key
  simp only [Over.pullback_map_left, Over.mk_hom, pullback.lift_fst] at this
  -- The `i`-th map of the pulled-back cover is the first projection `pullback.fst _ g`.
  exact this

end FiniteFlatCommGroupScheme

end TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

/-- Let `i : H ⟶ G` be a monomorphism of group schemes into a commutative group scheme. If
`H` is finite flat of constant rank `n`, then the point of `G` given by `i` is killed by
`n`. This is the form of Deligne's rank theorem used to place finite locally free subgroup schemes
inside torsion subgroup schemes. -/
theorem pow_eq_one_of_finrank_of_mono {S X Y : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    [GrpObj (Over.mk p)] [GrpObj (Over.mk q)] [IsCommMonObj (Over.mk q)]
    (i : Over.mk p ⟶ Over.mk q) [IsMonHom i] [Mono i] {n : ℕ}
    (hfinite : IsFinite p) (hflat : Flat p) (hn : ∀ s, p.finrank s = n) :
    i ^ n = 1 := by
  let K : AlgebraicGeometry.FiniteFlatCommGroupScheme S :=
    { carrier := X
      structureMap := p
      grp := inferInstance
      comm := TauCeti.isCommMonObj_of_mono i
      finite := hfinite
      flat := hflat
      locallyOfFinitePresentation := p.locallyOfFinitePresentation_of_finrank_eq hn }
  have hid : (𝟙 K.toOver) ^ n = 1 := K.pow_eq_one_of_finrank hn _
  rw [← Category.id_comp i, ← MonObj.pow_comp, hid, MonObj.one_comp]

/-- **Deligne's theorem for a rank which may vary.** Let `G` be a finite locally free commutative
group scheme over `S`. Its rank is a locally constant function on `S`, and every point `x : X ⟶ G`
over `S` is killed by it: the power of `x` whose exponent is this function is the unit. -/
theorem overDesc_finrank_pow_eq_one {S : Scheme.{u}} {X G : Over S} [GrpObj G] [IsCommMonObj G]
    [IsFinite G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (x : X ⟶ G) :
    LocallyConstant.overDesc ⟨G.hom.finrank, G.hom.isLocallyConstant_finrank⟩ (fun n ↦ x ^ n) =
      1 := by
  let r : LocallyConstant S ℕ := ⟨G.hom.finrank, G.hom.isLocallyConstant_finrank⟩
  refine r.over_hom_ext fun n ↦ ?_
  rw [LocallyConstant.pullback_map_overDesc, ← Functor.homMonoidHom_apply, map_pow,
    Functor.homMonoidHom_apply, Functor.map_one]
  -- over the locus where the rank is `n`, the base change `G'` of `G` has constant rank `n`; the
  -- structure morphism of `ofGrp (.mk G')` is that of `G'`, which is `pullback.snd G.hom _`, by
  -- definition
  let G' := (Over.pullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).obj G
  exact (AlgebraicGeometry.FiniteFlatCommGroupScheme.ofGrp (.mk G')).pow_eq_one_of_finrank (fun s ↦
    (G.hom.finrank_pullback_snd _ s).trans (r.apply_ι_fiberClopens n s)) _

/-- **A point of a finite locally free closed subgroup scheme of rank `n` is killed by `n`.** Let
`G` be a commutative group scheme over `S`, and `I` an ideal sheaf on `G` whose closed subscheme is
a subgroup scheme, finite and flat of constant rank `n` over `S`. Then `x ^ n = 1` for every point
`x` of `G`, with values in any `Z` over `S`, that lies on this subscheme. -/
theorem pow_eq_one_of_finrank_of_le_ker {S Y : Scheme.{u}} {q : Y ⟶ S}
    [GrpObj (Over.mk q)] [IsCommMonObj (Over.mk q)] {I : Y.IdealSheafData} {n : ℕ}
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ q)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ q) ⟶ Over.mk q))
    (hfinite : IsFinite (I.subschemeι ≫ q)) (hflat : Flat (I.subschemeι ≫ q))
    (hn : ∀ s, (I.subschemeι ≫ q).finrank s = n)
    {Z : Over S} {x : Z ⟶ Over.mk q} (hx : I ≤ x.left.ker) : x ^ n = 1 := by
  obtain ⟨_, _⟩ := hI
  let i : Over.mk (I.subschemeι ≫ q) ⟶ Over.mk q := Over.homMk I.subschemeι
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : Mono i := Over.mono_of_mono_left i
  have hi : i.left.ker = I := Scheme.IdealSheafData.ker_subschemeι _
  rw [← closedImmersionOverLift_comp i x (hi.trans_le hx), ← MonObj.comp_pow,
    pow_eq_one_of_finrank_of_mono i hfinite hflat hn, MonObj.comp_one]

end TauCeti.GroupScheme
