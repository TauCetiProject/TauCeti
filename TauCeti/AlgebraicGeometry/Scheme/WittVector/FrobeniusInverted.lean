/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Scheme.IterateColimit
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Basic
public import TauCeti.RingTheory.WittVector.Defs
public import TauCeti.RingTheory.WittVector.Frobenius.Inverted

/-!
# The sheaf `W(𝒪_X)[1/F]` of Frobenius-inverted Witt vectors

For a scheme `X` and a prime `p`, the sheaf `W(𝒪_X)[1/F]` of *Frobenius-inverted Witt vectors* is
the colimit `colim (WO_X →F WO_X →F ⋯)` of the sheaf `WO_X` of Witt vectors along its Witt vector
Frobenius, in the category of sheaves of commutative rings on `X`
(`AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheaf`, the instance
`TopCat.Sheaf.iterateColimit` of the general construction, whose colimit property is
`TopCat.Sheaf.isColimitIterateColimitCocone`; `frobeniusInvertedWittVectorSheaf_eq` and
`toFrobeniusInvertedWittVectorSheaf_eq` identify the sheaf and its map from `WO_X` with that
construction).

Forgetting multiplication, `W(𝒪_X)[1/F]` is also the colimit of `WO_X →F WO_X →F ⋯` in the category
of sheaves of abelian groups
(`AlgebraicGeometry.Scheme.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone`, an instance
of `TopCat.Sheaf.isColimitOfSheafComposeIterateColimitCocone`), because forgetting multiplication
commutes with sheafification and with sequential colimits. For
quasi-compact quasi-separated `X`, this identifies its cohomology in each degree with the
Frobenius-inverted Witt vector cohomology of Bhatt and Scholze (BS17, Proposition 11.41), as shown
in `TauCeti.AlgebraicGeometry.Scheme.WittVector.Cohomology`.

Over an affine open `U` its sections are the ring `W(Γ(X, U))[1/F]` of Frobenius-inverted Witt
vectors (`AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso`), and the map
`WO_X ⟶ W(𝒪_X)[1/F]` is the canonical map `W(Γ(X, U)) → W(Γ(X, U))[1/F]`. Restriction from an
affine open `U` to a basic open `D(g) ⊆ U` is the induced map `W(f)[1/F]` of Frobenius-inverted
Witt vectors (`AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso_hom_naturality`).
When `p` vanishes on `X`, the nonzero rings of sections have characteristic `p`, and the ring-level
results on `TauCeti.WittVector.FrobeniusInverted`, such as its insensitivity to nilpotents and to
maps invertible up to a power of Frobenius, apply to them.

A morphism of schemes `f : X ⟶ Y` induces `W(𝒪_Y)[1/F] ⟶ f_* W(𝒪_X)[1/F]`
(`AlgebraicGeometry.Scheme.Hom.frobeniusInvertedWittVectorSheafMap`), the map of colimits induced by
`W(f^♯) : WO_Y → f_* WO_X`. For `f` affine, over an affine open `U` of `Y` it is the map
`W(f^♯)[1/F] : W(Γ(Y, U))[1/F] → W(Γ(X, f⁻¹ U))[1/F]`. For the closed subscheme of an ideal sheaf
this is the restriction of Frobenius-inverted Witt vectors, which is studied in
`TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal.FrobeniusInverted`.

On a perfect scheme the Witt vector Frobenius of `WO_X` is an automorphism
(`AlgebraicGeometry.Scheme.isIso_wittVectorSheafFrobenius`), so inverting it changes nothing:
`WO_X ⟶ W(𝒪_X)[1/F]` is an isomorphism
(`AlgebraicGeometry.Scheme.isIso_toFrobeniusInvertedWittVectorSheaf`).

## Main definitions

* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheaf`: the sheaf `W(𝒪_X)[1/F]`.
* `AlgebraicGeometry.Scheme.toFrobeniusInvertedWittVectorSheaf`: the map `WO_X ⟶ W(𝒪_X)[1/F]`.
* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafι`: the map `x ↦ F⁻ⁿ x` from the
  `n`-th stage of `WO_X →F WO_X →F ⋯` to `W(𝒪_X)[1/F]`.
* `AlgebraicGeometry.Scheme.Hom.frobeniusInvertedWittVectorSheafMap`: the map
  `W(𝒪_Y)[1/F] ⟶ f_* W(𝒪_X)[1/F]` induced by `f : X ⟶ Y`.
* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso`: over an affine open `U`,
  the sections of `W(𝒪_X)[1/F]` are `W(Γ(X, U))[1/F]`.
* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorAddCommGrpSheaf`,
  `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorAddCommGrpSheafι`: `W(𝒪_X)[1/F]` and its
  stage maps as sheaves of abelian groups.

## Main results

* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheaf_eq` and
  `AlgebraicGeometry.Scheme.toFrobeniusInvertedWittVectorSheaf_eq`: `W(𝒪_X)[1/F]` and
  `WO_X ⟶ W(𝒪_X)[1/F]` are the iterate colimit of `WO_X` along `F` and its stage-`0` map.
* `frobeniusInvertedWittVectorSheafAffineIso_hom_toFrobeniusInvertedWittVectorSheaf_app`: over an
  affine open, `WO_X ⟶ W(𝒪_X)[1/F]` is the canonical map `W(A) → W(A)[1/F]`.
* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso_hom_naturality`: from an
  affine open `U` to a basic open `D(g) ⊆ U`, the restriction maps of `W(𝒪_X)[1/F]` are the maps
  `W(f)[1/F]`.
* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheaf_hom_ext`: maps out of `W(𝒪_X)[1/F]`
  are determined by their composites with the stage maps.
* `Hom.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap` (in the
  namespace `AlgebraicGeometry.Scheme`): the map induced by `f` sends `F⁻ⁿ x` to `F⁻ⁿ (W(f^♯) x)`.
* `AlgebraicGeometry.Scheme.Hom.frobeniusInvertedWittVectorSheafMap_id`,
  `AlgebraicGeometry.Scheme.Hom.frobeniusInvertedWittVectorSheafMap_comp`: the induced maps are
  functorial.
* `AlgebraicGeometry.Scheme.Hom.frobeniusInvertedWittVectorSheafMap_app_comp_affineIso_hom`: for
  `f` affine, over an affine open `U` the map induced by `f` is `W(f^♯)[1/F]`.
* `AlgebraicGeometry.Scheme.isIso_toFrobeniusInvertedWittVectorSheaf`: for a perfect scheme,
  `WO_X ⟶ W(𝒪_X)[1/F]` is an isomorphism.
* `AlgebraicGeometry.Scheme.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone`: as a sheaf
  of abelian groups, `W(𝒪_X)[1/F]` is the colimit of `WO_X →F WO_X →F ⋯`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §11.5, Proposition 11.41 and Notation 11.42.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry.Scheme.AffineZariskiSite

universe u

namespace AlgebraicGeometry.Scheme

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u})

/-- The sheaf `W(𝒪_X)[1/F] = colim (WO_X →F WO_X →F ⋯)` of *Frobenius-inverted Witt vectors* on a
scheme `X`: the colimit of the sheaf `WO_X` of Witt vectors along its Witt vector Frobenius, in the
category of sheaves of commutative rings. -/
def frobeniusInvertedWittVectorSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  (X.wittVectorSheaf p).iterateColimit (X.wittVectorSheafFrobenius p)

/-- The map `WO_X ⟶ W(𝒪_X)[1/F]` from the Witt vectors to the Frobenius-inverted Witt vectors. -/
def toFrobeniusInvertedWittVectorSheaf :
    X.wittVectorSheaf p ⟶ X.frobeniusInvertedWittVectorSheaf p :=
  (X.wittVectorSheaf p).toIterateColimit (X.wittVectorSheafFrobenius p) 0

/-- `W(𝒪_X)[1/F]` is the iterate colimit of `WO_X` along its Witt vector Frobenius, so the general
API applies to it; for instance `TopCat.Sheaf.isColimitIterateColimitCocone` gives its colimit
property. -/
theorem frobeniusInvertedWittVectorSheaf_eq :
    X.frobeniusInvertedWittVectorSheaf p =
      (X.wittVectorSheaf p).iterateColimit (X.wittVectorSheafFrobenius p) :=
  (rfl)

/-- The map `WO_X ⟶ W(𝒪_X)[1/F]` is the stage-`0` map of the iterate colimit of `WO_X` along its
Witt vector Frobenius, transported along `frobeniusInvertedWittVectorSheaf_eq`. -/
theorem toFrobeniusInvertedWittVectorSheaf_eq :
    X.toFrobeniusInvertedWittVectorSheaf p =
      (X.wittVectorSheaf p).toIterateColimit (X.wittVectorSheafFrobenius p) 0 ≫
        eqToHom (X.frobeniusInvertedWittVectorSheaf_eq p).symm :=
  (Category.comp_id _).symm

/-- The map `WO_X ⟶ W(𝒪_X)[1/F]` from the `n`-th stage of `WO_X →F WO_X →F ⋯`, which sends a Witt
vector `x` to `F⁻ⁿ x`. The stage `0` is `toFrobeniusInvertedWittVectorSheaf`. -/
def frobeniusInvertedWittVectorSheafι (n : ℕ) :
    X.wittVectorSheaf p ⟶ X.frobeniusInvertedWittVectorSheaf p :=
  (X.wittVectorSheaf p).toIterateColimit (X.wittVectorSheafFrobenius p) n

@[simp]
theorem frobeniusInvertedWittVectorSheafι_zero :
    X.frobeniusInvertedWittVectorSheafι p 0 = X.toFrobeniusInvertedWittVectorSheaf p :=
  (rfl)

/-- The stage maps are compatible with the Witt vector Frobenius: `F⁻⁽ⁿ⁺¹⁾ (F x) = F⁻ⁿ x`. -/
@[reassoc (attr := simp)]
theorem wittVectorSheafFrobenius_comp_frobeniusInvertedWittVectorSheafι_succ (n : ℕ) :
    X.wittVectorSheafFrobenius p ≫ X.frobeniusInvertedWittVectorSheafι p (n + 1) =
      X.frobeniusInvertedWittVectorSheafι p n :=
  (X.wittVectorSheaf p).comp_toIterateColimit_succ _ n

/-- Maps out of `W(𝒪_X)[1/F]` agree once they agree after every stage map. -/
theorem frobeniusInvertedWittVectorSheaf_hom_ext {G : TopCat.Sheaf CommRingCat.{u} X}
    {a b : X.frobeniusInvertedWittVectorSheaf p ⟶ G}
    (h : ∀ n, X.frobeniusInvertedWittVectorSheafι p n ≫ a =
      X.frobeniusInvertedWittVectorSheafι p n ≫ b) : a = b :=
  ((X.wittVectorSheaf p).isColimitIterateColimitCocone (X.wittVectorSheafFrobenius p)).hom_ext h

-- The `eqToIso` identifies the iterate colimit along `(wittVectorFrobenius p).app Γ(X, U)` with
-- `FrobeniusInverted p Γ(X, U)`, the iterate colimit along `WittVector.frobenius`; the two
-- endomorphisms agree by `CommRingCat.wittVectorFrobenius_app` and `CommRingCat.hom_ofHom`.
/-- **Sections over affine opens.** Over an affine open `U`, the sections of `W(𝒪_X)[1/F]` are
the Frobenius-inverted Witt vectors `W(Γ(X, U))[1/F]`. -/
def frobeniusInvertedWittVectorSheafAffineIso (U : X.AffineZariskiSite) :
    (X.frobeniusInvertedWittVectorSheaf p).obj.obj (op U.toOpens) ≅
      CommRingCat.of (TauCeti.WittVector.FrobeniusInverted p Γ(X, U.toOpens)) :=
  ((X.wittVectorSheaf p).iterateColimitAffineIso (X.wittVectorSheafFrobenius p)).app (op U) ≪≫
    eqToIso (congrArg (fun f ↦ CommRingCat.of (CommRingCat.Hom.hom f).IterateColimit)
      (X.wittVectorSheafFrobenius_hom_app p U.toOpens))

/-- Over an affine open `U`, the map from the `n`-th stage of `WO_X →F WO_X →F ⋯` to
`W(𝒪_X)[1/F]` sends a Witt vector `x` to its class `mk n x` in `W(Γ(X, U))[1/F]`, which stands for
`F⁻ⁿ x`. -/
@[simp]
theorem frobeniusInvertedWittVectorSheafAffineIso_hom_frobeniusInvertedWittVectorSheafι_app (n : ℕ)
    (U : X.AffineZariskiSite) (x : WittVector p Γ(X, U.toOpens)) :
    (X.frobeniusInvertedWittVectorSheafAffineIso p U).hom
      ((X.frobeniusInvertedWittVectorSheafι p n).hom.app (op U.toOpens) x) =
      RingHom.IterateColimit.mk _ n x := by
  have h1 : ((X.wittVectorSheaf p).iterateColimitAffineIso (X.wittVectorSheafFrobenius p)).hom.app
      (op U) (((X.wittVectorSheaf p).toIterateColimit (X.wittVectorSheafFrobenius p) n).hom.app
        (op U.toOpens) x) =
      RingHom.IterateColimit.mk _ n x :=
    (ConcreteCategory.congr_hom
      (TopCat.Sheaf.toIterateColimit_app_iterateColimitAffineIso (X.wittVectorSheaf p)
        (X.wittVectorSheafFrobenius p) n U) x).trans
      (Functor.toIterateColimit_app (X.wittVectorSheaf p).obj (X.wittVectorSheafFrobenius p).hom n
        (op U.toOpens) x)
  have h2 :=
    RingHom.IterateColimit.eqToHom_mk (X.wittVectorSheafFrobenius_hom_app p U.toOpens) n x
  -- Unfold `frobeniusInvertedWittVectorSheafAffineIso` into `iterateColimitAffineIso` followed by
  -- `eqToHom`, and evaluate the composition (`Iso.trans_hom`, `eqToIso.hom`,
  -- `CommRingCat.comp_apply`). As in `frobeniusInvertedWittVectorSheafAffineIso_hom_naturality`,
  -- `rw` and `simp` cannot do this: `rw` fails on `Iso.trans_hom` and `simp` makes no progress.
  change eqToHom (congrArg (fun f ↦ CommRingCat.of (CommRingCat.Hom.hom f).IterateColimit)
      (X.wittVectorSheafFrobenius_hom_app p U.toOpens))
    (((X.wittVectorSheaf p).iterateColimitAffineIso (X.wittVectorSheafFrobenius p)).hom.app
      (op U) _) = _
  -- The two sides are `mk n` along `((wittVectorFrobenius p).app _).hom` and along
  -- `WittVector.frobenius`, equal by `CommRingCat.wittVectorFrobenius_app` and
  -- `CommRingCat.hom_ofHom`; `rw` cannot rewrite the first, since `x` has the type of the sections
  -- of `WO_X`, only definitionally `W(Γ(X, U))`, so the last step is `rfl`.
  exact (congrArg _ h1).trans (h2.trans rfl)

/-- Over an affine open `U`, the map `WO_X ⟶ W(𝒪_X)[1/F]` is the canonical map
`W(Γ(X, U)) → W(Γ(X, U))[1/F]`. -/
@[simp]
theorem frobeniusInvertedWittVectorSheafAffineIso_hom_toFrobeniusInvertedWittVectorSheaf_app
    (U : X.AffineZariskiSite) (x : WittVector p Γ(X, U.toOpens)) :
    (X.frobeniusInvertedWittVectorSheafAffineIso p U).hom
      ((X.toFrobeniusInvertedWittVectorSheaf p).hom.app (op U.toOpens) x) =
      RingHom.IterateColimit.of _ x := by
  rw [← RingHom.IterateColimit.mk_zero]
  exact
    X.frobeniusInvertedWittVectorSheafAffineIso_hom_frobeniusInvertedWittVectorSheafι_app p 0 U x

/-- **Restriction to basic opens.** For an affine open `V` that is a basic open `D(g)` of the
affine open `U` (a morphism `V ⟶ U` of the small affine Zariski site), the restriction map of
`W(𝒪_X)[1/F]` from `U` to `V` is the map `W(f)[1/F] : W(Γ(X, U))[1/F] → W(Γ(X, V))[1/F]` induced
by the restriction map `f : Γ(X, U) → Γ(X, V)` of `𝒪_X`. -/
@[reassoc]
theorem frobeniusInvertedWittVectorSheafAffineIso_hom_naturality {U V : X.AffineZariskiSite}
    (i : V ⟶ U) :
    (X.frobeniusInvertedWittVectorSheaf p).obj.map ((toOpensFunctor X).map i).op ≫
        (X.frobeniusInvertedWittVectorSheafAffineIso p V).hom =
      (X.frobeniusInvertedWittVectorSheafAffineIso p U).hom ≫
        CommRingCat.ofHom (TauCeti.WittVector.FrobeniusInverted.map
          (X.presheaf.map ((toOpensFunctor X).map i).op).hom) := by
  have e (W : X.AffineZariskiSite) :=
    congrArg (fun f ↦ CommRingCat.of (CommRingCat.Hom.hom f).IterateColimit)
      (X.wittVectorSheafFrobenius_hom_app p W.toOpens)
  let A (W : X.AffineZariskiSite) :=
    ((X.wittVectorSheaf p).iterateColimitAffineIso (X.wittVectorSheafFrobenius p)).hom.app (op W)
  let res := ((toOpensFunctor X).map i).op
  ext z
  have h1 : A V ((X.frobeniusInvertedWittVectorSheaf p).obj.map res z) =
      (Functor.iterateColimit (X.wittVectorSheaf p).obj (X.wittVectorSheafFrobenius p).hom).map res
        (A U z) :=
    ConcreteCategory.congr_hom
      (((X.wittVectorSheaf p).iterateColimitAffineIso (X.wittVectorSheafFrobenius p)).hom.naturality
        i.op) z
  -- Unfold `frobeniusInvertedWittVectorSheafAffineIso` into `A W` followed by `eqToHom (e W)`, and
  -- evaluate the compositions and `CommRingCat.ofHom` (`Iso.trans_hom`, `eqToIso.hom`,
  -- `CommRingCat.comp_apply`, `CommRingCat.hom_ofHom`). `rw` and `simp` cannot do this: after
  -- unfolding, `A V ≪≫ eqToIso (e V)` typechecks only by unfolding the sections of
  -- `X.frobeniusInvertedWittVectorSheaf p` over `V` through `TopCat.Sheaf.iterateColimit`, which
  -- is not exposed, so `rw` fails on `Iso.trans_hom` and `simp` makes no progress.
  change eqToHom (e V) (A V ((X.frobeniusInvertedWittVectorSheaf p).obj.map res z)) =
    TauCeti.WittVector.FrobeniusInverted.map (X.presheaf.map res).hom (eqToHom (e U) (A U z))
  obtain ⟨n, x, hx⟩ := RingHom.IterateColimit.exists_eq_mk (A U z)
  rw [h1, hx]
  refine (congrArg (fun y ↦ eqToHom (e V) y) (Functor.iterateColimit_map_mk _ _ res n x)).trans
    ((RingHom.IterateColimit.eqToHom_mk
      (X.wittVectorSheafFrobenius_hom_app p V.toOpens) n _).trans
      (Eq.trans ?_ (congrArg (TauCeti.WittVector.FrobeniusInverted.map (X.presheaf.map res).hom)
        (RingHom.IterateColimit.eqToHom_mk
          (X.wittVectorSheafFrobenius_hom_app p U.toOpens) n x)).symm))
  exact (TauCeti.WittVector.FrobeniusInverted.map_mk _ n x).symm

/-- On a perfect scheme, the Witt vector Frobenius `F : WO_X → WO_X` is an automorphism. -/
instance isIso_wittVectorSheafFrobenius [h : X.IsPerfect p] :
    IsIso (X.wittVectorSheafFrobenius p) := by
  have (U : (Opens X)ᵒᵖ) : IsIso ((X.wittVectorSheafFrobenius p).hom.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective, wittVectorSheafFrobenius_hom_app]
    -- `Γ(X, U)` is a perfect ring in which `p` vanishes; it has characteristic `p` unless it is
    -- the zero ring, over which every Witt vector vanishes.
    rcases subsingleton_or_charP h.natCast_eq_zero U.unop with _ | _
    · have : Subsingleton (WittVector p Γ(X, U.unop)) := inferInstance
      exact ⟨fun _ _ _ ↦ this.elim _ _, fun y ↦ ⟨y, this.elim _ _⟩⟩
    · exact WittVector.frobenius_bijective p Γ(X, U.unop)
  have : IsIso ((sheafToPresheaf _ _).map (X.wittVectorSheafFrobenius p)) :=
    (NatIso.isIso_of_isIso_app (X.wittVectorSheafFrobenius p).hom :)
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- **Inverting Frobenius changes nothing on a perfect scheme**: for a perfect scheme `X`, the map
`WO_X ⟶ W(𝒪_X)[1/F]` is an isomorphism. -/
instance isIso_toFrobeniusInvertedWittVectorSheaf [X.IsPerfect p] :
    IsIso (X.toFrobeniusInvertedWittVectorSheaf p) :=
  TopCat.Sheaf.isIso_toIterateColimit_zero _ _

/-! ### `W(𝒪_X)[1/F]` as a sheaf of abelian groups -/

-- The body is exposed so that the sections of `X.frobeniusInvertedWittVectorAddCommGrpSheaf p` are
-- seen to be those of `X.frobeniusInvertedWittVectorSheaf p`, as for `wittVectorAddCommGrpSheaf`.
/-- The sheaf `W(𝒪_X)[1/F]` of Frobenius-inverted Witt vectors as a sheaf of abelian groups,
forgetting multiplication. When `X` is quasi-compact and quasi-separated, its cohomology in each
degree is the Frobenius-inverted Witt vector cohomology of `X`. -/
@[expose]
def frobeniusInvertedWittVectorAddCommGrpSheaf : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).obj
    (X.frobeniusInvertedWittVectorSheaf p)

/-- The sections of `W(𝒪_X)[1/F]`, as a sheaf of abelian groups, over `U` are those of
`W(𝒪_X)[1/F]` as a sheaf of rings. -/
@[simp]
theorem frobeniusInvertedWittVectorAddCommGrpSheaf_obj_obj (U : X.Opens) :
    (X.frobeniusInvertedWittVectorAddCommGrpSheaf p).obj.obj (op U) =
      AddCommGrpCat.of ((X.frobeniusInvertedWittVectorSheaf p).obj.obj (op U)) :=
  (rfl)

/-- The restriction maps of `W(𝒪_X)[1/F]`, as a sheaf of abelian groups, are those of
`W(𝒪_X)[1/F]` as a sheaf of rings, as additive maps. -/
@[simp]
theorem frobeniusInvertedWittVectorAddCommGrpSheaf_obj_map {U V : X.Opens} (i : U ⟶ V) :
    (X.frobeniusInvertedWittVectorAddCommGrpSheaf p).obj.map i.op =
      AddCommGrpCat.ofHom
        ((X.frobeniusInvertedWittVectorSheaf p).obj.map i.op).hom.toAddMonoidHom :=
  (rfl)

/-- The map `x ↦ F⁻ⁿ x` from the `n`-th stage of `WO_X →F WO_X →F ⋯` to `W(𝒪_X)[1/F]`, as a map of
sheaves of abelian groups. -/
def frobeniusInvertedWittVectorAddCommGrpSheafι (n : ℕ) :
    X.wittVectorAddCommGrpSheaf p ⟶ X.frobeniusInvertedWittVectorAddCommGrpSheaf p :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map
    (X.frobeniusInvertedWittVectorSheafι p n)

/-- The stage map `x ↦ F⁻ⁿ x` of sheaves of abelian groups is the stage map of sheaves of rings,
forgetting multiplication. -/
theorem frobeniusInvertedWittVectorAddCommGrpSheafι_eq (n : ℕ) :
    X.frobeniusInvertedWittVectorAddCommGrpSheafι p n =
      (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map
        (X.frobeniusInvertedWittVectorSheafι p n) :=
  (rfl)

/-- On sections over `U`, the stage map `x ↦ F⁻ⁿ x` of sheaves of abelian groups is the stage map
of sheaves of rings. -/
@[simp]
theorem frobeniusInvertedWittVectorAddCommGrpSheafι_hom_app_apply (n : ℕ) (U : X.Opens)
    (x : WittVector p Γ(X, U)) :
    (X.frobeniusInvertedWittVectorAddCommGrpSheafι p n).hom.app (op U) x =
      (X.frobeniusInvertedWittVectorSheafι p n).hom.app (op U) x :=
  (rfl)

/-- The stage maps of sheaves of abelian groups are compatible with the Witt vector Frobenius:
`F⁻⁽ⁿ⁺¹⁾ (F x) = F⁻ⁿ x`. -/
@[reassoc (attr := simp)]
theorem wittVectorAddCommGrpSheafFrobenius_comp_frobeniusInvertedWittVectorAddCommGrpSheafι_succ
    (n : ℕ) :
    X.wittVectorAddCommGrpSheafFrobenius p ≫
        X.frobeniusInvertedWittVectorAddCommGrpSheafι p (n + 1) =
      X.frobeniusInvertedWittVectorAddCommGrpSheafι p n :=
  by
    -- `X.wittVectorAddCommGrpSheaf p` unfolds to the `sheafCompose` image of `WO_X`, so the image
    -- of the ring identity closes the goal.
    rw [wittVectorAddCommGrpSheafFrobenius_eq]
    exact (Functor.map_comp _ _ _).symm.trans
      (congrArg _ (X.wittVectorSheafFrobenius_comp_frobeniusInvertedWittVectorSheafι_succ p n))

-- The body is exposed: even to state that `ι.app n` is the stage map, the vertex must unfold to
-- `X.frobeniusInvertedWittVectorAddCommGrpSheaf p`, and the `@[simps]` lemma is proved by `rfl`.
/-- The cocone over `WO_X →F WO_X →F ⋯`, as a sequence of sheaves of abelian groups, with vertex
`W(𝒪_X)[1/F]` and the stage maps `x ↦ F⁻ⁿ x`. It is a colimit cocone
(`AlgebraicGeometry.Scheme.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone`). -/
@[expose, simps pt]
def frobeniusInvertedWittVectorAddCommGrpSheafCocone :
    Cocone (Functor.ofSequence fun _ : ℕ ↦ X.wittVectorAddCommGrpSheafFrobenius p) where
  pt := X.frobeniusInvertedWittVectorAddCommGrpSheaf p
  ι := NatTrans.ofSequence (fun n ↦ X.frobeniusInvertedWittVectorAddCommGrpSheafι p n)
    fun n ↦ by simp

/-- The maps of `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorAddCommGrpSheafCocone` are the
stage maps `x ↦ F⁻ⁿ x`. -/
@[simp]
theorem frobeniusInvertedWittVectorAddCommGrpSheafCocone_ι_app (n : ℕ) :
    (X.frobeniusInvertedWittVectorAddCommGrpSheafCocone p).ι.app n =
      X.frobeniusInvertedWittVectorAddCommGrpSheafι p n :=
  (rfl)

/-- **`W(𝒪_X)[1/F]` is the colimit of `WO_X →F WO_X →F ⋯` as a sheaf of abelian groups.**
For every scheme `X`, the stage maps `x ↦ F⁻ⁿ x` exhibit the sheaf of abelian groups `W(𝒪_X)[1/F]`
as the colimit of the sequence `WO_X →F WO_X →F ⋯` of sheaves of abelian groups. -/
def isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone :
    IsColimit (X.frobeniusInvertedWittVectorAddCommGrpSheafCocone p) :=
  (X.wittVectorSheaf p).isColimitOfSheafComposeIterateColimitCocone _
    (X.wittVectorAddCommGrpSheafFrobenius_eq p).symm (Iso.refl _) fun n ↦ by
      simp only [Iso.refl_hom, frobeniusInvertedWittVectorAddCommGrpSheafCocone_ι_app,
        frobeniusInvertedWittVectorAddCommGrpSheafι_eq, frobeniusInvertedWittVectorSheafι]
      -- The identity is that of `W(𝒪_X)[1/F]`, which `simp` does not see as the codomain of the
      -- stage map, an iterate colimit, without unfolding `frobeniusInvertedWittVectorSheaf`.
      exact Category.comp_id _

/-! ### Functoriality -/

variable {X} {Y : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` induces the map of sheaves of rings
`W(𝒪_Y)[1/F] → f_* W(𝒪_X)[1/F]`, the map of colimits induced by `W(f^♯) : WO_Y → f_* WO_X`, which
commutes with the Witt vector Frobenius. It is characterized by its composites with the stage
maps (`Hom.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap`), and
for `f` affine, over affine opens of `Y` it is `W(f^♯)[1/F]`
(`Hom.frobeniusInvertedWittVectorSheafMap_app_comp_affineIso_hom`). -/
def Hom.frobeniusInvertedWittVectorSheafMap (f : X ⟶ Y) :
    Y.frobeniusInvertedWittVectorSheaf p ⟶
      (TopCat.Sheaf.pushforward _ f.base).obj (X.frobeniusInvertedWittVectorSheaf p) :=
  ((Y.wittVectorSheaf p).isColimitIterateColimitCocone (Y.wittVectorSheafFrobenius p)).desc
    { pt := (TopCat.Sheaf.pushforward _ f.base).obj (X.frobeniusInvertedWittVectorSheaf p)
      ι := NatTrans.ofSequence (fun n ↦ f.wittVectorSheafMap p ≫
          (TopCat.Sheaf.pushforward _ f.base).map (X.frobeniusInvertedWittVectorSheafι p n))
        fun n ↦ by
          simp [Hom.wittVectorSheafFrobenius_comp_wittVectorSheafMap_assoc, ← Functor.map_comp] }

/-- **The universal property.** The map `W(𝒪_Y)[1/F] → f_* W(𝒪_X)[1/F]` sends `F⁻ⁿ x` to
`F⁻ⁿ (W(f^♯) x)`. -/
@[reassoc (attr := simp)]
theorem Hom.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap
    (f : X ⟶ Y) (n : ℕ) :
    Y.frobeniusInvertedWittVectorSheafι p n ≫ f.frobeniusInvertedWittVectorSheafMap p =
      f.wittVectorSheafMap p ≫
        (TopCat.Sheaf.pushforward _ f.base).map (X.frobeniusInvertedWittVectorSheafι p n) :=
  ((Y.wittVectorSheaf p).isColimitIterateColimitCocone (Y.wittVectorSheafFrobenius p)).fac _ n

/-- The map `W(𝒪_Y)[1/F] → f_* W(𝒪_X)[1/F]` extends `W(f^♯) : WO_Y → f_* WO_X`. -/
@[reassoc (attr := simp)]
theorem Hom.toFrobeniusInvertedWittVectorSheaf_comp_frobeniusInvertedWittVectorSheafMap
    (f : X ⟶ Y) :
    Y.toFrobeniusInvertedWittVectorSheaf p ≫ f.frobeniusInvertedWittVectorSheafMap p =
      f.wittVectorSheafMap p ≫
        (TopCat.Sheaf.pushforward _ f.base).map (X.toFrobeniusInvertedWittVectorSheaf p) :=
  f.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap p 0

/-- On sections over an open `U` of `Y`, the map `W(𝒪_Y)[1/F] → f_* W(𝒪_X)[1/F]` sends `F⁻ⁿ x`
to `F⁻ⁿ (W(f^♯) x)`. -/
theorem Hom.frobeniusInvertedWittVectorSheafMap_app_frobeniusInvertedWittVectorSheafι_app
    (f : X ⟶ Y) (n : ℕ) (U : Y.Opens) (x : WittVector p Γ(Y, U)) :
    (f.frobeniusInvertedWittVectorSheafMap p).hom.app (op U)
        ((Y.frobeniusInvertedWittVectorSheafι p n).hom.app (op U) x) =
      (X.frobeniusInvertedWittVectorSheafι p n).hom.app (op (f ⁻¹ᵁ U))
        (WittVector.map (f.app U).hom x) := by
  have h := ConcreteCategory.congr_hom
    congr(($(f.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap
      p n)).hom.app (op U)) x
  -- `simp` would close `h` with the stage-map lemma, and does not split the composites of sheaf
  -- maps on sections, whose objects agree only up to unfolding the pushforward.
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, TopCat.Sheaf.pushforward_map,
    TopCat.Presheaf.pushforward_map_app', Hom.wittVectorSheafMap_hom_app] at h
  exact h

/-- The identity of `X` induces the identity of `W(𝒪_X)[1/F]`. -/
@[simp]
theorem Hom.frobeniusInvertedWittVectorSheafMap_id :
    Hom.frobeniusInvertedWittVectorSheafMap p (𝟙 X) = 𝟙 (X.frobeniusInvertedWittVectorSheaf p) :=
  frobeniusInvertedWittVectorSheaf_hom_ext p _ fun n ↦ by
    rw [Hom.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap,
      Hom.wittVectorSheafMap_id]
    -- The pushforward along the identity is the identity by definition.
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The map `W(𝒪_Z)[1/F] → (f ≫ g)_* W(𝒪_X)[1/F]` induced by a composite `f ≫ g` is the map
induced by `g` followed by the pushforward along `g` of the map induced by `f`. -/
theorem Hom.frobeniusInvertedWittVectorSheafMap_comp {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).frobeniusInvertedWittVectorSheafMap p =
      g.frobeniusInvertedWittVectorSheafMap p ≫
        (TopCat.Sheaf.pushforward _ g.base).map (f.frobeniusInvertedWittVectorSheafMap p) :=
  frobeniusInvertedWittVectorSheaf_hom_ext p _ fun n ↦ by
    have hf := congrArg (TopCat.Sheaf.pushforward _ g.base).map
      (f.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap p n)
    rw [Functor.map_comp, Functor.map_comp] at hf
    have hfg :=
      (f ≫ g).frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap p n
    rw [Hom.wittVectorSheafMap_comp] at hfg
    -- The pushforward along `f ≫ g` is the pushforward along `f`, then along `g`, by definition.
    exact hfg.trans ((Category.assoc _ _ _).trans
      ((congrArg (g.wittVectorSheafMap p ≫ ·) hf).symm.trans
        (g.frobeniusInvertedWittVectorSheafι_comp_frobeniusInvertedWittVectorSheafMap_assoc
          p n _).symm))

/-- **Sections over affine opens.** For an affine morphism `f : X ⟶ Y` and an affine open `U` of
`Y`, the map `W(𝒪_Y)[1/F] → f_* W(𝒪_X)[1/F]` on sections over `U` is the map
`W(f^♯)[1/F] : W(Γ(Y, U))[1/F] → W(Γ(X, f⁻¹ U))[1/F]`. -/
@[reassoc]
theorem Hom.frobeniusInvertedWittVectorSheafMap_app_comp_affineIso_hom (f : X ⟶ Y)
    [IsAffineHom f] (U : Y.AffineZariskiSite) :
    (f.frobeniusInvertedWittVectorSheafMap p).hom.app (op U.toOpens) ≫
        (X.frobeniusInvertedWittVectorSheafAffineIso p
          ⟨f ⁻¹ᵁ U.toOpens, U.property.preimage f⟩).hom =
      (Y.frobeniusInvertedWittVectorSheafAffineIso p U).hom ≫
        CommRingCat.ofHom (TauCeti.WittVector.FrobeniusInverted.map (f.app U.toOpens).hom) := by
  rw [← Iso.inv_comp_eq]
  -- It suffices to compare the images of `F⁻ⁿ x` for Witt vectors `x`.
  refine CommRingCat.hom_ext (RingHom.IterateColimit.hom_ext fun n ↦ RingHom.ext fun x ↦ ?_)
  have hY :=
    Y.frobeniusInvertedWittVectorSheafAffineIso_hom_frobeniusInvertedWittVectorSheafι_app p n U x
  simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    TauCeti.WittVector.FrobeniusInverted.map_mk]
  rw [← hY, Iso.hom_inv_id_apply]
  -- The goal applies a composite in `CommRingCat` to `F⁻ⁿ x`, which is the same as applying the
  -- two maps in turn; the sections of `f_* W(𝒪_X)[1/F]` over `U` are those of `W(𝒪_X)[1/F]` over
  -- `f⁻¹ U`.
  exact (congrArg (X.frobeniusInvertedWittVectorSheafAffineIso p
    ⟨f ⁻¹ᵁ U.toOpens, U.property.preimage f⟩).hom
      (f.frobeniusInvertedWittVectorSheafMap_app_frobeniusInvertedWittVectorSheafι_app p n
        U.toOpens x)).trans
    (X.frobeniusInvertedWittVectorSheafAffineIso_hom_frobeniusInvertedWittVectorSheafι_app p n
      ⟨f ⁻¹ᵁ U.toOpens, U.property.preimage f⟩ (WittVector.map (f.app U.toOpens).hom x))

end AlgebraicGeometry.Scheme
