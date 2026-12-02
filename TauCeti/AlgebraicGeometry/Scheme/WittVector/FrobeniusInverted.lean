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
construction). For quasi-compact quasi-separated `X`, its cohomology is expected to be the
Frobenius-inverted Witt vector cohomology of Bhatt and Scholze (BS17, Proposition 11.41), through
the comparison `RΓ(X, W(𝒪_X)[1/F]) ≅ colim RΓ(X, WO_X)`; that comparison is not formalized here.

Over an affine open `U` its sections are the ring `W(Γ(X, U))[1/F]` of Frobenius-inverted Witt
vectors (`AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso`), and the map
`WO_X ⟶ W(𝒪_X)[1/F]` is the canonical map `W(Γ(X, U)) → W(Γ(X, U))[1/F]`. Restriction from an
affine open `U` to a basic open `D(g) ⊆ U` is the induced map `W(f)[1/F]` of Frobenius-inverted
Witt vectors (`AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso_hom_naturality`).
When `p` vanishes on `X`, the nonzero rings of sections have characteristic `p`, and the ring-level
results on `TauCeti.WittVector.FrobeniusInverted`, such as its insensitivity to nilpotents and to
maps invertible up to a power of Frobenius, apply to them.

On a perfect scheme the Witt vector Frobenius of `WO_X` is an automorphism
(`AlgebraicGeometry.Scheme.isIso_wittVectorSheafFrobenius`), so inverting it changes nothing:
`WO_X ⟶ W(𝒪_X)[1/F]` is an isomorphism
(`AlgebraicGeometry.Scheme.isIso_toFrobeniusInvertedWittVectorSheaf`).

## Main definitions

* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheaf`: the sheaf `W(𝒪_X)[1/F]`.
* `AlgebraicGeometry.Scheme.toFrobeniusInvertedWittVectorSheaf`: the map `WO_X ⟶ W(𝒪_X)[1/F]`.
* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso`: over an affine open `U`,
  the sections of `W(𝒪_X)[1/F]` are `W(Γ(X, U))[1/F]`.

## Main results

* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheaf_eq` and
  `AlgebraicGeometry.Scheme.toFrobeniusInvertedWittVectorSheaf_eq`: `W(𝒪_X)[1/F]` and
  `WO_X ⟶ W(𝒪_X)[1/F]` are the iterate colimit of `WO_X` along `F` and its stage-`0` map.
* `frobeniusInvertedWittVectorSheafAffineIso_hom_toFrobeniusInvertedWittVectorSheaf_app`: over an
  affine open, `WO_X ⟶ W(𝒪_X)[1/F]` is the canonical map `W(A) → W(A)[1/F]`.
* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorSheafAffineIso_hom_naturality`: from an
  affine open `U` to a basic open `D(g) ⊆ U`, the restriction maps of `W(𝒪_X)[1/F]` are the maps
  `W(f)[1/F]`.
* `AlgebraicGeometry.Scheme.isIso_toFrobeniusInvertedWittVectorSheaf`: for a perfect scheme,
  `WO_X ⟶ W(𝒪_X)[1/F]` is an isomorphism.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §11.5, Proposition 11.41 and Notation 11.42.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.AffineZariskiSite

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

/-- Equal endomorphisms have the same iterate colimit; the identification is the identity on
the stages. -/
private theorem eqToHom_mk {A : CommRingCat.{u}} {f g : A ⟶ A} (h : f = g) (n : ℕ)
    (x : ToType A) :
    eqToHom (congrArg (fun f : A ⟶ A ↦ CommRingCat.of f.hom.IterateColimit) h)
      (RingHom.IterateColimit.mk f.hom n x) = RingHom.IterateColimit.mk g.hom n x := by
  subst h
  rfl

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

/-- Over an affine open `U`, the map `WO_X ⟶ W(𝒪_X)[1/F]` is the canonical map
`W(Γ(X, U)) → W(Γ(X, U))[1/F]`. -/
@[simp]
theorem frobeniusInvertedWittVectorSheafAffineIso_hom_toFrobeniusInvertedWittVectorSheaf_app
    (U : X.AffineZariskiSite) (x : WittVector p Γ(X, U.toOpens)) :
    (X.frobeniusInvertedWittVectorSheafAffineIso p U).hom
      ((X.toFrobeniusInvertedWittVectorSheaf p).hom.app (op U.toOpens) x) =
      RingHom.IterateColimit.of _ x := by
  have h1 : ((X.wittVectorSheaf p).iterateColimitAffineIso (X.wittVectorSheafFrobenius p)).hom.app
      (op U) ((X.toFrobeniusInvertedWittVectorSheaf p).hom.app (op U.toOpens) x) =
      RingHom.IterateColimit.mk _ 0 x :=
    (ConcreteCategory.congr_hom
      (TopCat.Sheaf.toIterateColimit_app_iterateColimitAffineIso (X.wittVectorSheaf p)
        (X.wittVectorSheafFrobenius p) 0 U) x).trans
      (Functor.toIterateColimit_app (X.wittVectorSheaf p).obj (X.wittVectorSheafFrobenius p).hom 0
        (op U.toOpens) x)
  have h2 := eqToHom_mk (X.wittVectorSheafFrobenius_hom_app p U.toOpens) 0 x
  -- Unfold `frobeniusInvertedWittVectorSheafAffineIso` into `iterateColimitAffineIso` followed by
  -- `eqToHom`, and evaluate the composition (`Iso.trans_hom`, `eqToIso.hom`,
  -- `CommRingCat.comp_apply`). As in `frobeniusInvertedWittVectorSheafAffineIso_hom_naturality`,
  -- `rw` and `simp` cannot do this: `rw` fails on `Iso.trans_hom` and `simp` makes no progress.
  change eqToHom (congrArg (fun f ↦ CommRingCat.of (CommRingCat.Hom.hom f).IterateColimit)
      (X.wittVectorSheafFrobenius_hom_app p U.toOpens))
    (((X.wittVectorSheaf p).iterateColimitAffineIso (X.wittVectorSheafFrobenius p)).hom.app
      (op U) _) = _
  -- After `mk_zero` the two sides are `of` along `((wittVectorFrobenius p).app _).hom` and along
  -- `WittVector.frobenius`, equal by `CommRingCat.wittVectorFrobenius_app` and
  -- `CommRingCat.hom_ofHom`; `rw` cannot rewrite the first, since `x` has the type of the sections
  -- of `WO_X`, only definitionally `W(Γ(X, U))`, so the last step is `rfl`.
  exact (congrArg _ h1).trans (h2.trans (by rw [RingHom.IterateColimit.mk_zero]; rfl))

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
    ((eqToHom_mk (X.wittVectorSheafFrobenius_hom_app p V.toOpens) n _).trans
      (Eq.trans ?_ (congrArg (TauCeti.WittVector.FrobeniusInverted.map (X.presheaf.map res).hom)
        (eqToHom_mk (X.wittVectorSheafFrobenius_hom_app p U.toOpens) n x)).symm))
  exact (TauCeti.WittVector.FrobeniusInverted.map_mk _ n x).symm

/-- On a perfect scheme, the Witt vector Frobenius `F : WO_X → WO_X` is an automorphism. -/
instance isIso_wittVectorSheafFrobenius [h : X.IsPerfect p] :
    IsIso (X.wittVectorSheafFrobenius p) := by
  have (U : (Opens X)ᵒᵖ) : IsIso ((X.wittVectorSheafFrobenius p).hom.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective, wittVectorSheafFrobenius_hom_app]
    -- `Γ(X, U)` is a perfect ring in which `p` vanishes; it has characteristic `p` unless it is
    -- the zero ring, over which every Witt vector vanishes.
    cases subsingleton_or_nontrivial Γ(X, U.unop)
    · have : Subsingleton (WittVector p Γ(X, U.unop)) := inferInstance
      exact ⟨fun _ _ _ ↦ this.elim _ _, fun y ↦ ⟨y, this.elim _ _⟩⟩
    · have : CharP Γ(X, U.unop) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
        (natCast_app_eq_zero h.natCast_eq_zero U.unop)
      exact WittVector.frobenius_bijective p Γ(X, U.unop)
  have : IsIso ((sheafToPresheaf _ _).map (X.wittVectorSheafFrobenius p)) :=
    (NatIso.isIso_of_isIso_app (X.wittVectorSheafFrobenius p).hom :)
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- **Inverting Frobenius changes nothing on a perfect scheme**: for a perfect scheme `X`, the map
`WO_X ⟶ W(𝒪_X)[1/F]` is an isomorphism. -/
instance isIso_toFrobeniusInvertedWittVectorSheaf [X.IsPerfect p] :
    IsIso (X.toFrobeniusInvertedWittVectorSheaf p) :=
  TopCat.Sheaf.isIso_toIterateColimit_zero _ _

end AlgebraicGeometry.Scheme
