/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.Algebra.Colimit.Ring.Iterate

/-!
# Pointwise iterate colimits of functors to commutative rings

Let `P : C ⥤ CommRingCat` be a functor, for instance a presheaf of commutative rings, and
`φ : P ⟶ P` an endomorphism. Taking the iterate colimit `P(U) →φ P(U) →φ ⋯`
(`RingHom.IterateColimit`) at every object `U` gives the functor `P.iterateColimit φ`, the colimit
of the sequence `P →φ P →φ ⋯` in the functor category, computed pointwise
(`CategoryTheory.Functor.isColimitIterateColimitCocone`).

For a sheaf of rings on a scheme the pointwise colimit is in general not a sheaf; on affine opens it
is, which is how the sheaf `W(𝒪_X)[1/F]` of Frobenius-inverted Witt vectors is built from the Witt
vector Frobenius of the sheaf `WO_X`.

## Main definitions

* `CategoryTheory.Functor.iterateColimit P φ`: the functor `U ↦ colim (P(U) →φ P(U) →φ ⋯)`.
* `CategoryTheory.Functor.toIterateColimit P φ n`: the map from the `n`-th stage.
* `CategoryTheory.Functor.iterateColimitDesc`: the map out of `P.iterateColimit φ` induced by a
  family of maps out of the stages compatible with `φ`.
* `CategoryTheory.Functor.iterateColimitCocone P φ`: the cocone over `P →φ P →φ ⋯` formed by the
  stage maps.

## Main results

* `CategoryTheory.Functor.isColimitIterateColimitCocone`: `P.iterateColimit φ` is the colimit of
  `P →φ P →φ ⋯`.
* `CategoryTheory.Functor.map_iterate_app`: the maps of `P` intertwine the iterates of the
  components of `φ`.
* `RingHom.IterateColimit.eqToHom_mk`: equal endomorphisms of a commutative ring have the same
  iterate colimit, and the identification is the identity on the stages.
-/

public noncomputable section

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.Functor

variable {C : Type v} [Category.{w} C] (P : C ⥤ CommRingCat.{u}) (φ : P ⟶ P)

/-- The maps of `P` intertwine the components of `φ`. -/
theorem semiconj_map_app {U V : C} (i : U ⟶ V) :
    Function.Semiconj (P.map i).hom (φ.app U).hom (φ.app V).hom := fun x ↦
  (NatTrans.naturality_apply φ i x).symm

/-- The maps of `P` intertwine the iterates of the components of `φ`. -/
theorem map_iterate_app {U V : C} (i : U ⟶ V) (k : ℕ) (x : ToType (P.obj U)) :
    P.map i ((φ.app U).hom^[k] x) = (φ.app V).hom^[k] (P.map i x) :=
  (P.semiconj_map_app φ i).iterate_right k x

-- This is reducible so that the values of `P.iterateColimit φ` are seen to be iterate colimits,
-- also when elaborating maps out of them.
/-- The pointwise *iterate colimit* of an endomorphism `φ` of a functor to commutative rings: the
functor `U ↦ colim (P(U) →φ P(U) →φ ⋯)`, whose maps are induced by those of `P`. -/
abbrev iterateColimit : C ⥤ CommRingCat.{u} where
  obj U := .of (φ.app U).hom.IterateColimit
  map i := CommRingCat.ofHom
    (RingHom.IterateColimit.map _ _ (P.map i).hom (P.semiconj_map_app φ i))
  map_id U := by
    ext1
    simp only [P.map_id, CommRingCat.hom_id]
    exact RingHom.IterateColimit.map_id
  map_comp i j := by
    ext1
    simp only [P.map_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    exact RingHom.IterateColimit.map_comp _ _ _ _

@[simp]
theorem iterateColimit_obj (U : C) :
    (P.iterateColimit φ).obj U = .of (φ.app U).hom.IterateColimit :=
  (rfl)

-- Not `@[simp]`: `simp` already proves it by `ConcreteCategory.hom_ofHom` and
-- `RingHom.IterateColimit.map_mk`, so the `simpNF` linter rejects the attribute.
theorem iterateColimit_map_mk {U V : C} (i : U ⟶ V) (n : ℕ) (x : ToType (P.obj U)) :
    (P.iterateColimit φ).map i (RingHom.IterateColimit.mk _ n x) =
      RingHom.IterateColimit.mk _ n (P.map i x) :=
  RingHom.IterateColimit.map_mk _ _ n x

/-- The map from the `n`-th stage of the sequence `P →φ P →φ ⋯` to its iterate colimit. -/
def toIterateColimit (n : ℕ) : P ⟶ P.iterateColimit φ where
  app U := CommRingCat.ofHom (RingHom.IterateColimit.mk _ n)
  naturality _ _ i := by
    ext x
    exact (RingHom.IterateColimit.map_mk _ _ n x).symm

@[simp]
theorem toIterateColimit_app (n : ℕ) (U : C) (x : ToType (P.obj U)) :
    (P.toIterateColimit φ n).app U x = RingHom.IterateColimit.mk _ n x :=
  (rfl)

/-- The stage maps are compatible with `φ`: `φ` followed by the `(n + 1)`-st stage map is the
`n`-th stage map. -/
@[reassoc (attr := simp)]
theorem comp_toIterateColimit_succ (n : ℕ) :
    φ ≫ P.toIterateColimit φ (n + 1) = P.toIterateColimit φ n := by
  ext U x
  exact RingHom.IterateColimit.mk_succ_apply n x

variable {P φ}

/-- **The universal property of the iterate colimit.** A family of maps `g n : P ⟶ Q` with
`φ ≫ g (n + 1) = g n` induces a map `P.iterateColimit φ ⟶ Q`, given pointwise by
`RingHom.IterateColimit.lift`. -/
def iterateColimitDesc {Q : C ⥤ CommRingCat.{u}} (g : ℕ → (P ⟶ Q))
    (hg : ∀ n, φ ≫ g (n + 1) = g n) : P.iterateColimit φ ⟶ Q where
  app U := CommRingCat.ofHom (RingHom.IterateColimit.lift _ (fun n ↦ ((g n).app U).hom)
    fun n x ↦ ConcreteCategory.congr_hom congr(($(hg n)).app U) x)
  naturality U V i := by
    ext1
    refine RingHom.IterateColimit.hom_ext fun n ↦ RingHom.ext fun x ↦ ?_
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingHom.IterateColimit.lift_mk]
    rw [RingHom.IterateColimit.map_mk, RingHom.IterateColimit.lift_mk]
    exact NatTrans.naturality_apply (g n) i x

@[reassoc (attr := simp)]
theorem toIterateColimit_comp_iterateColimitDesc {Q : C ⥤ CommRingCat.{u}} (g : ℕ → (P ⟶ Q))
    (hg : ∀ n, φ ≫ g (n + 1) = g n) (n : ℕ) :
    P.toIterateColimit φ n ≫ iterateColimitDesc g hg = g n := by
  ext U x
  exact RingHom.IterateColimit.lift_mk _ _ n x

/-- Maps out of `P.iterateColimit φ` agree once they agree after every stage map. -/
theorem iterateColimit_hom_ext {Q : C ⥤ CommRingCat.{u}} {a b : P.iterateColimit φ ⟶ Q}
    (h : ∀ n, P.toIterateColimit φ n ≫ a = P.toIterateColimit φ n ≫ b) : a = b := by
  ext U : 2
  refine CommRingCat.hom_ext (RingHom.IterateColimit.hom_ext fun n ↦ RingHom.ext fun x ↦ ?_)
  exact ConcreteCategory.congr_hom congr(($(h n)).app U) x

variable (P φ)

-- The body is exposed: even to state that `ι.app n` is the stage map `P.toIterateColimit φ n`,
-- the vertex must unfold to `P.iterateColimit φ`, and the `@[simps]` lemmas are proved by `rfl`.
/-- The cocone over `P →φ P →φ ⋯` with vertex `P.iterateColimit φ`, formed by the stage maps. -/
@[expose, simps]
def iterateColimitCocone : Cocone (Functor.ofSequence fun _ : ℕ ↦ φ) where
  pt := P.iterateColimit φ
  ι := NatTrans.ofSequence (fun n ↦ P.toIterateColimit φ n) fun n ↦ by simp

/-- **`P.iterateColimit φ` is the colimit of `P →φ P →φ ⋯`** in the functor category. -/
def isColimitIterateColimitCocone : IsColimit (P.iterateColimitCocone φ) where
  desc c := iterateColimitDesc (fun n ↦ c.ι.app n) fun n ↦ by
    simpa using c.w (homOfLE (Nat.le_add_right n 1))
  fac c n := toIterateColimit_comp_iterateColimitDesc _ _ n
  uniq c m hm := iterateColimit_hom_ext fun n ↦ by
    rw [toIterateColimit_comp_iterateColimitDesc]
    exact hm n

end CategoryTheory.Functor

namespace RingHom.IterateColimit

/-- Equal endomorphisms of a commutative ring have the same iterate colimit; the identification is
the identity on the stages. -/
theorem eqToHom_mk {A : CommRingCat.{u}} {f g : A ⟶ A} (h : f = g) (n : ℕ) (x : ToType A) :
    eqToHom (congrArg (fun f : A ⟶ A ↦ CommRingCat.of f.hom.IterateColimit) h)
      (RingHom.IterateColimit.mk f.hom n x) = RingHom.IterateColimit.mk g.hom n x := by
  subst h
  rfl

end RingHom.IterateColimit
