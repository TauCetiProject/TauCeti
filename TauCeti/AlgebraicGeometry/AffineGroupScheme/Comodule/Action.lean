/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ModObj
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.CategoryTheory.Monoidal.Mod.Faithful

/-!
# Scheme actions from comodule algebras

A right comodule algebra represents a right action. Composing its group coordinate with
inversion gives a left action on the same affine scheme, with Mathlib's native `ModObj` structure.
Every action of an affine group scheme on an affine scheme arises in this way from exactly one
comodule algebra structure, because the spectrum functor is fully faithful and monoidal, and the
statement holds in the opposite category of algebras
(`TauCeti.ComoduleAlgebra.coordinateModObjEquiv`).

The group scheme `Spec H` is `(hopfSpec _).obj (op (.of R H))`. Its underlying scheme over `Spec R`
is by definition `(algSpec _).obj (op (.of R H))`, with the monoid structure that the monoidal
functor `algSpec` gives. The action, the equivalence and the equivariance criterion
use `hopfSpec`. The formulas for the action morphism (`specModObj_smul`) and for its value on
points (`specModObj_smul_map`) use `algSpec`.

## Main declarations

* `TauCeti.ComoduleAlgebra.specModObj`: the action of `Spec H` on `Spec A` of a coaction.
* `TauCeti.ComoduleAlgebra.specModObj_smul_map`,
  `TauCeti.ComoduleAlgebra.specModObj_smul_map_eq_pointAct`: this action on points with values in an
  algebra.
* `TauCeti.ComoduleAlgebra.toUnit_comp_smul`,
  `TauCeti.ComoduleAlgebra.smul_eq_iff_pointAct_inv_eq` and
  `TauCeti.ComoduleAlgebra.exists_smul_eq_iff_exists_pointAct_eq`: this action on rational points.
* `AlgHom.specModObj_isModHom_iff`: a morphism of affine schemes is equivariant if
  and only if the algebra homomorphism is colinear.
* `TauCeti.ComoduleAlgebra.specModObjEquiv`: actions of `Spec H` on `Spec A` are comodule algebra
  structures on `A`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

noncomputable section

/-- Reuse Mathlib's braided spectrum functor with its bundled base fixed to `CommRingCat.of R`,
so instance search does not need to recover that bundled base from its carrier. -/
local instance algSpecBraided (R : Type u) [CommRing R] :
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).Braided :=
  AlgebraicGeometry.braidedAlgSpec

section Spec

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The native action on the relative spectrum of a commutative Hopf comodule algebra. -/
@[instance_reducible]
def specModObj :
    ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R H))).X
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) := by
  let := coordinateModObj R H A
  exact (AlgebraicGeometry.algSpec (CommRingCat.of R)).modObjObj
    (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))

/-- The action is the spectrum of the coaction after flipping and inverting its group leg. -/
theorem specModObj_smul :
    letI : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObj R H A
    ModObj.smul
      (M := (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      (X := (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) =
      Functor.LaxMonoidal.μ (AlgebraicGeometry.algSpec (CommRingCat.of R))
        (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) ≫
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (lift (snd _ _) (fst _ _)⁻¹ ≫ (CommAlgCat.ofHom (coactAlgHom R H A)).op) := by
  let := coordinateModObj R H A
  exact ((AlgebraicGeometry.algSpec (CommRingCat.of R)).modObjObj_smul
    (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))).trans
      (congrArg (fun f ↦ _ ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map f)
        (coordinateModObj_smul R H A))

/-- The action on algebra-valued points evaluates the original coaction against the inverse
group point. -/
theorem specModObj_smul_map (T : Type u) [CommRing T] [Algebra R T]
    (g : H →ₐ[R] T) (x : A →ₐ[R] T) :
    letI : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObj R H A
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op •
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom x).op =
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((Algebra.TensorProduct.lift x
        (g.comp (HopfAlgebra.antipodeAlgHom R H)) (fun _ _ ↦ Commute.all _ _)).comp
          (coactAlgHom R H A))).op := by
  let : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObj R H A
  rw [Hom.smul_def, specModObj_smul, ← Category.assoc, Functor.Monoidal.lift_μ,
    ← Functor.map_comp]
  congr 1
  simp only [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst]
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom,
    Hom.inv_def, CommAlgCat.inv_op_of_unop_hom, CommAlgCat.hom_ofHom]

/-- **The action on algebra-valued points.** The point `g` of `Spec H` moves the point `x` of
`Spec A` to the translate of `x` by `g⁻¹`: the scheme action is a left action, and the action on
points of a comodule algebra is a right action. -/
theorem specModObj_smul_map_eq_pointAct (T : Type u) [CommRing T] [Algebra R T]
    (g : WithConv (H →ₐ[R] T)) (x : A →ₐ[R] T) :
    letI : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObj R H A
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g.ofConv).op •
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom x).op =
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom (x.pointAct g⁻¹)).op := by
  have hg : g.ofConv.comp (HopfAlgebra.antipodeAlgHom R H) = g⁻¹.ofConv :=
    AlgHom.ext fun h ↦ (WithConv.algHom_inv_apply g h).symm
  rw [AlgHom.pointAct_def, ← hg]
  exact specModObj_smul_map R H A T g.ofConv x

section RationalPoints

attribute [local instance] specModObj

variable {R H A} {x y : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) ⟶
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))}
  {g : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) ⟶
    ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X}
  {p q : A →ₐ[R] R} {u : H →ₐ[R] R}

/-- **The action on rational points.** Let the rational points `x` of `Spec A` and `g` of `Spec H`
correspond to `p : A → R` and `u : H → R`. Then `g • x` corresponds to the translate of `p` by
`u⁻¹`: the scheme action is a left action, and the action on points of a comodule algebra is a right
action. -/
theorem toUnit_comp_smul
    (hx : toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ x =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom p).op)
    (hg : toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ g =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom u).op) :
    toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ (g • x) =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (p.pointAct (WithConv.toConv u)⁻¹)).op := by
  refine (ModObj.comp_smul _ _ _).trans ?_
  rw [hg, hx]
  exact specModObj_smul_map_eq_pointAct R H A R (WithConv.toConv u) p

/-- Let the rational points `x`, `y` and `g` correspond to `p`, `q` and `u`. Then `g` moves `x` to
`y` if and only if the translate of `p` by `u⁻¹` is `q`. -/
theorem smul_eq_iff_pointAct_inv_eq
    (hx : toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ x =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom p).op)
    (hy : toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ y =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op)
    (hg : toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ g =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom u).op) :
    g • x = y ↔ p.pointAct (WithConv.toConv u)⁻¹ = q := by
  have h := toUnit_comp_smul hx hg
  constructor
  · rintro rfl
    exact congrArg CommAlgCat.Hom.hom (Quiver.Hom.op_inj
      ((AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).map_injective
        (h.symm.trans hy)))
  · rintro rfl
    exact (cancel_epi (toUnit _)).1 (h.trans hy.symm)

/-- Let the rational points `x` and `y` correspond to `p` and `q`. Then `y` is a translate of `x` if
and only if `q` is a translate of `p`. -/
theorem exists_smul_eq_iff_exists_pointAct_eq
    (hx : toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ x =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom p).op)
    (hy : toUnit ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ y =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    (∃ g : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) ⟶
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X,
        g • x = y) ↔ ∃ g : WithConv (H →ₐ[R] R), p.pointAct g = q := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · -- The underlying scheme of `hopfSpec` is `Spec H` by definition, so `g` is a section of it.
    obtain ⟨u, rfl⟩ := (AlgHom.toSection_bijective (R := R) (A := H)).2 g
    exact ⟨_, (smul_eq_iff_pointAct_inv_eq hx hy u.toUnit_comp_toSection).mp hg⟩
  · exact ⟨u⁻¹.ofConv.toSection,
      (smul_eq_iff_pointAct_inv_eq hx hy u⁻¹.ofConv.toUnit_comp_toSection).mpr
      (by rwa [WithConv.toConv_ofConv, inv_inv])⟩

end RationalPoints

variable {R H A} {B : Type u} [CommRing B] [Algebra R B] [ComoduleAlgebra R H B]

/-- **Equivariant morphisms of affine schemes are colinear algebra homomorphisms.** -/
theorem _root_.AlgHom.specModObj_isModHom_iff (f : A →ₐ[R] B) :
    letI := specModObj R H A
    letI := specModObj R H B
    IsModHom ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (op (CommHopfAlgCat.of R H))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op) ↔
      (coactAlgHom R H B).comp f =
        (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (coactAlgHom R H A) := by
  let := coordinateModObj R H A
  let := coordinateModObj R H B
  let _ := (AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  exact ((AlgebraicGeometry.algSpec (CommRingCat.of R)).isModHom_map_iff
    (op (CommAlgCat.of R H)) (CommAlgCat.ofHom f).op).trans
    f.coordinateModObj_isModHom_iff

end Spec

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

/-- **Actions of an affine group scheme on an affine scheme are coactions.** The left actions of
`Spec H` on `Spec A` over `Spec R` are the right `H`-comodule algebra structures on `A`. -/
def specModObjEquiv :
    ComoduleAlgebra R H A ≃
      ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
  (coordinateModObjEquiv R H A).trans <|
    (AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).modObjEquiv
      (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))

/-- The action attached to a coaction by `specModObjEquiv` is `specModObj`. -/
theorem specModObjEquiv_apply (c : ComoduleAlgebra R H A) :
    specModObjEquiv R H A c = letI := c; specModObj R H A :=
  (congrArg ((AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).modObjEquiv
    (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))) (coordinateModObjEquiv_apply R H A c)).trans
      ((AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).modObjEquiv_apply _ _ _)

/-- The coaction attached to the action `specModObj` is the original one. -/
theorem specModObjEquiv_symm_specModObj [c : ComoduleAlgebra R H A] :
    (specModObjEquiv R H A).symm (specModObj R H A) = c :=
  (Equiv.symm_apply_eq _).mpr (specModObjEquiv_apply R H A c).symm

end

end TauCeti.ComoduleAlgebra
