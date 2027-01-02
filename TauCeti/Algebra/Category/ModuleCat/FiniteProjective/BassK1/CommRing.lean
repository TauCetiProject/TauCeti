/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CommRing

import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Prod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.LinearAlgebra.Matrix.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Classes of automorphisms of projective modules in `K₁` of a commutative ring

An automorphism `a` of a finitely generated projective module `P` over a commutative ring `R` has
a class in `TauCeti.AlgebraicK1 R`: the class of the matrix of `a ⊕ 1` on any free module
`P ⊕ Q`. This file defines it through Bass's `K₁` of finitely generated projective right modules,
viewing `P` as a right module, and records the rules used to compute it: composition and
extensions of automorphisms multiply the classes, isomorphic automorphisms have the same class,
and an automorphism of a free module given by a matrix has the class of that matrix.

## Main definitions

* `TauCeti.AlgebraicK1.ofLinearEquiv`: the class of an automorphism of a finitely generated
  projective module.

## Main results

* `TauCeti.AlgebraicK1.ofLinearEquiv_mul`: composition multiplies the classes.
* `TauCeti.AlgebraicK1.ofLinearEquiv_eq_mul_of_exact`: the class of an automorphism of a short
  exact sequence is multiplicative.
* `TauCeti.AlgebraicK1.ofLinearEquiv_eq_mkOfFintype`: the class of a matrix on a free module.
* `TauCeti.AlgebraicK1.map_ofLinearEquiv`: extension of scalars preserves these classes.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, Lemma 1.6
  and Corollary 1.6.3.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace TauCeti.AlgebraicK1

universe u

variable {R : Type u} [CommRing R]
  {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  {Q : Type u} [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]

/-- A linear map of finitely generated projective modules as a morphism of their category. -/
private abbrev leftHom (f : P →ₗ[R] Q) :
    FiniteProjectiveModules.of R P ⟶ FiniteProjectiveModules.of R Q :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

/-- A linear equivalence of finitely generated projective modules as an isomorphism. -/
private abbrev leftIso (e : P ≃ₗ[R] Q) :
    FiniteProjectiveModules.of R P ≅ FiniteProjectiveModules.of R Q :=
  ObjectProperty.isoMk _ e.toModuleIso

/-- The class in `K₁(R)` of an automorphism of a finitely generated projective module over a
commutative ring `R`: the class of the Bass `K₁` element of the automorphism, with the module
viewed as a right module. -/
def ofLinearEquiv (a : P ≃ₗ[R] P) : AlgebraicK1 R :=
  (FiniteProjectiveRight.bassK1Equiv R (BassK1.of
    ((KZero.finiteProjectiveRightEquivalence R).functor.mapIso (leftIso a)))).toMul

/-- The Bass class corresponding to the automorphism viewed on a right module. -/
theorem ofLinearEquiv_def (a : P ≃ₗ[R] P) :
    ofLinearEquiv a = (FiniteProjectiveRight.bassK1Equiv R (BassK1.of
      ((KZero.finiteProjectiveRightEquivalence R).functor.mapIso
        (ObjectProperty.isoMk (X := FiniteProjectiveModules.of R P)
          (Y := FiniteProjectiveModules.of R P) _ a.toModuleIso)))).toMul := (rfl)

/-- Composition of automorphisms multiplies their classes. -/
@[simp]
theorem ofLinearEquiv_mul (a b : P ≃ₗ[R] P) :
    ofLinearEquiv (a * b) = ofLinearEquiv a * ofLinearEquiv b := by
  -- `leftIso` is `ObjectProperty.isoMk` of `LinearEquiv.toModuleIso`, and composition of
  -- isomorphisms in the full subcategory and in `ModuleCat` is composition of linear maps.
  have h : leftIso (a * b) = leftIso b ≪≫ leftIso a := rfl
  simp only [ofLinearEquiv]
  rw [h, Functor.mapIso_trans, BassK1.of_trans, map_add, toMul_add, mul_comm]

/-- The identity has trivial class. -/
@[simp]
theorem ofLinearEquiv_one : ofLinearEquiv (1 : P ≃ₗ[R] P) = 1 := by
  -- As in `ofLinearEquiv_mul`, the identity equivalence gives the identity isomorphism by
  -- unfolding `ObjectProperty.isoMk` and `LinearEquiv.toModuleIso`.
  have h : leftIso (1 : P ≃ₗ[R] P) = Iso.refl (FiniteProjectiveModules.of R P) := rfl
  rw [ofLinearEquiv, h, Functor.mapIso_refl, BassK1.of_refl, map_zero, toMul_zero]

/-- The class of an automorphism as a homomorphism on the automorphism group. -/
def ofLinearEquivHom : (P ≃ₗ[R] P) →* AlgebraicK1 R where
  toFun := ofLinearEquiv
  map_one' := ofLinearEquiv_one
  map_mul' := ofLinearEquiv_mul

/-- The automorphism homomorphism evaluates to the automorphism class. -/
@[simp]
theorem ofLinearEquivHom_apply (a : P ≃ₗ[R] P) :
    ofLinearEquivHom a = ofLinearEquiv a := by rfl

/-- Inversion inverts the class. -/
@[simp]
theorem ofLinearEquiv_inv (a : P ≃ₗ[R] P) :
    ofLinearEquiv a⁻¹ = (ofLinearEquiv a)⁻¹ :=
  map_inv ofLinearEquivHom a

/-- Natural powers act by powers on the class. -/
@[simp]
theorem ofLinearEquiv_pow (a : P ≃ₗ[R] P) (n : ℕ) :
    ofLinearEquiv (a ^ n) = ofLinearEquiv a ^ n :=
  map_pow ofLinearEquivHom a n

/-- Integer powers act by powers on the class. -/
@[simp]
theorem ofLinearEquiv_zpow (a : P ≃ₗ[R] P) (n : ℤ) :
    ofLinearEquiv (a ^ n) = ofLinearEquiv a ^ n :=
  map_zpow ofLinearEquivHom a n

/-- Automorphisms intertwined by a linear equivalence have the same class. -/
theorem ofLinearEquiv_congr {a : P ≃ₗ[R] P} {b : Q ≃ₗ[R] Q} (e : P ≃ₗ[R] Q)
    (h : ∀ x, b (e x) = e (a x)) : ofLinearEquiv a = ofLinearEquiv b := by
  have h' : (leftIso a).hom ≫ (leftIso e).hom = (leftIso e).hom ≫ (leftIso b).hom :=
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => (h x).symm))
  refine congrArg (fun y => (FiniteProjectiveRight.bassK1Equiv R y).toMul)
    (BassK1.of_congr ((KZero.finiteProjectiveRightEquivalence R).functor.mapIso (leftIso e)) ?_)
  simp only [Functor.mapIso_hom, ← Functor.map_comp, h']

/-- **Classes are multiplicative in short exact sequences**: if the automorphisms `a'`, `a` and
`a''` commute with the maps of a short exact sequence of finitely generated projective modules,
then the class of `a` is the product of the classes of `a'` and `a''`. -/
theorem ofLinearEquiv_eq_mul_of_exact {P' P'' : Type u} [AddCommGroup P'] [Module R P']
    [Module.Finite R P'] [Module.Projective R P'] [AddCommGroup P''] [Module R P'']
    [Module.Finite R P''] [Module.Projective R P''] {f : P' →ₗ[R] P} {g : P →ₗ[R] P''}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    {a' : P' ≃ₗ[R] P'} {a : P ≃ₗ[R] P} {a'' : P'' ≃ₗ[R] P''} (h' : ∀ x, a (f x) = f (a' x))
    (h'' : ∀ x, g (a x) = a'' (g x)) :
    ofLinearEquiv a = ofLinearEquiv a' * ofLinearEquiv a'' := by
  let S : ShortComplex (finiteProjectiveModules R).FullSubcategory :=
    ShortComplex.mk (leftHom f) (leftHom g)
      (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext hfg.apply_apply_eq_zero)))
  have hS : (finiteProjectiveModulesExactStructure R).Conflation S :=
    (finiteProjectiveModulesExactStructure_conflation_iff R S).mpr
      (ModuleCat.shortComplex_shortExact _ hfg hf hg)
  obtain ⟨split⟩ := finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation R hS
  let e : S ≅ S := ShortComplex.isoMk (leftIso a') (leftIso a) (leftIso a'')
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => (h' x).symm)))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h'')))
  let F := (KZero.finiteProjectiveRightEquivalence R).functor
  have := (split.map F).bassK1_eq_add (F.mapShortComplex.mapIso e)
  have := congrArg (fun y => (FiniteProjectiveRight.bassK1Equiv R y).toMul) this
  simp only [map_add, toMul_add] at this
  -- The three projections of `F.mapShortComplex.mapIso e` are `F.mapIso (leftIso b)` for
  -- `b = a'`, `a`, and `a''`, respectively, by the component formulas for `ShortComplex.isoMk`.
  simp only [ofLinearEquiv]
  exact this

/-- The class of a product of automorphisms is the product of the classes. -/
@[simp]
theorem ofLinearEquiv_prodCongr (a : P ≃ₗ[R] P) (b : Q ≃ₗ[R] Q) :
    ofLinearEquiv (a.prodCongr b) = ofLinearEquiv a * ofLinearEquiv b :=
  ofLinearEquiv_eq_mul_of_exact (f := LinearMap.inl R P Q) (g := LinearMap.snd R P Q)
    LinearMap.inl_injective LinearMap.snd_surjective Function.Exact.inl_snd
    (fun _ => Prod.ext rfl (map_zero b)) (fun _ => rfl)

/-- **The class of an invertible matrix** acting on a free module is its class in `K₁`. -/
theorem ofLinearEquiv_eq_mkOfFintype {ι : Type} [Fintype ι] [DecidableEq ι] (u : GL ι R)
    (a : (ι → R) ≃ₗ[R] (ι → R)) (ha : ∀ x, a x = (u : Matrix ι ι R) *ᵥ x) :
    ofLinearEquiv a = mkOfFintype R ι u := by
  let e : (ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj
      (ModuleCat.of R (ι → R)) ≃ₗ[Rᵐᵒᵖ] (ι → R) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      -- `c` acts on the restriction of scalars as `c.unop` from the left and on `ι → R` as
      -- `c.unop` from the right, coordinatewise; these agree since `R` is commutative.
      map_smul' := fun c x => funext fun i => mul_comm c.unop _ }
  let φ : (KZero.finiteProjectiveRightEquivalence R).functor.obj
      (FiniteProjectiveModules.of R (ι → R)) ≅
      FiniteProjectiveRight.free R ι :=
    ObjectProperty.isoMk _
      (eqToIso (KZero.finiteProjectiveRightEquivalence_functor_obj_obj R _) ≪≫ e.toModuleIso)
  have h : BassK1.of ((KZero.finiteProjectiveRightEquivalence R).functor.mapIso (leftIso a)) =
      BassK1.of (FiniteProjectiveRight.autFreeEquiv R ι u).asIso := by
    refine BassK1.of_congr φ (ObjectProperty.hom_ext _ ?_)
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom, φ,
      ObjectProperty.isoMk, ObjectProperty.homMk, Iso.trans_hom, eqToIso.hom]
    simp only [KZero.finiteProjectiveRightEquivalence_functor_map_hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg (eqToHom _ ≫ ·) (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    -- Both restriction of scalars and the identification `e` act identically on vectors.
    change a x = (FiniteProjectiveRight.autFreeEquiv R ι u).asIso.hom.hom.hom x
    rw [FiniteProjectiveRight.autFreeEquiv_asIso_hom_hom_hom]
    exact ha x
  rw [ofLinearEquiv, h, FiniteProjectiveRight.bassK1Equiv_of_autFreeEquiv, toMul_ofMul]

/-- Multiplication by a unit `u` on a free module with a basis indexed by `ι` has class
`[u] ^ n`, where `n` is the number of elements of `ι`. -/
theorem ofLinearEquiv_smulOfUnit {ι : Type*} [Fintype ι] (b : Module.Basis ι R P) (u : Rˣ) :
    ofLinearEquiv (LinearEquiv.smulOfUnit u : P ≃ₗ[R] P) = ofUnits R u ^ Fintype.card ι := by
  classical
  let c := b.reindex (Fintype.equivFin ι)
  let n := Fintype.card ι
  rw [← Fintype.card_fin (Fintype.card ι), ← mkOfFintype_scalar,
    ← ofLinearEquiv_eq_mkOfFintype (GeneralLinearGroup.scalar (Fin n) u)
      (LinearEquiv.smulOfUnit u : (Fin n → R) ≃ₗ[R] (Fin n → R)) fun x => ?_]
  · exact ofLinearEquiv_congr c.equivFun fun x => (map_smul c.equivFun (u : R) x).symm
  · rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    refine funext fun i => ?_
    rw [mulVec_diagonal, LinearEquiv.smulOfUnit_apply, Pi.smul_apply, smul_eq_mul]

section BaseChange

open TensorProduct

variable (S : Type u) [CommRing S] [Algebra R S]

/-- For a finite free module, the base change formula is entrywise application of the
algebra map to the representing matrix. -/
private theorem map_ofLinearEquiv_fin {n : ℕ} (a : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    map (algebraMap R S) (ofLinearEquiv a) = ofLinearEquiv (a.baseChange R S _ _) := by
  let E := GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin n → R))
  obtain ⟨U, rfl⟩ := E.surjective a
  let V : GL (Fin n) S := Units.map (algebraMap R S).mapMatrix.toMonoidHom U
  -- The composite equivalence sends a matrix to its usual action on columns.
  have hE : E U = (GeneralLinearGroup.toLin U).toLinearEquiv := by
    simp only [E, MulEquiv.trans_apply, LinearMap.GeneralLinearGroup.generalLinearEquiv_apply]
  rw [hE, ofLinearEquiv_eq_mkOfFintype U _ (GeneralLinearGroup.toLinearEquiv_toLin_apply U),
    map_mkOfFintype, ← ofLinearEquiv_eq_mkOfFintype V _
      (GeneralLinearGroup.toLinearEquiv_toLin_apply V)]
  refine (ofLinearEquiv_congr (piScalarRight R S S (Fin n)) fun z => ?_).symm
  have hV : V.val = U.val.map (algebraMap R S) := by
    simp only [V, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      RingHom.mapMatrix_apply]
  have hU : (GeneralLinearGroup.toLin U).toLinearEquiv.toLinearMap = U.val.mulVecLin := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.coe_toLinearMap, GeneralLinearGroup.toLinearEquiv_toLin_apply,
      Matrix.mulVecLin_apply]
  have he := LinearMap.congr_fun
    (Matrix.piScalarRight_comp_baseChange_mulVecLin (S := S) U.val) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    LinearEquiv.coe_toLinearMap] at he
  rw [GeneralLinearGroup.toLinearEquiv_toLin_apply, hV]
  rw [← hU, ← LinearEquiv.coe_baseChange, LinearEquiv.coe_toLinearMap] at he
  exact he.symm

/-- Base change carries intertwining equivalences to intertwining equivalences. -/
private theorem ofLinearEquiv_baseChange_congr {a : P ≃ₗ[R] P} {b : Q ≃ₗ[R] Q}
    (e : P ≃ₗ[R] Q) (h : ∀ x, b (e x) = e (a x)) :
    ofLinearEquiv (a.baseChange R S _ _) = ofLinearEquiv (b.baseChange R S _ _) := by
  refine ofLinearEquiv_congr (e.baseChange R S _ _) fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul r x => simp only [LinearEquiv.baseChange_tmul, h]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Extending scalars after adjoining an identity summand preserves the class. -/
private theorem ofLinearEquiv_baseChange_prod_one (a : P ≃ₗ[R] P) (Q : Type u)
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q] :
    ofLinearEquiv ((a.prodCongr (1 : Q ≃ₗ[R] Q)).baseChange R S _ _) =
      ofLinearEquiv (a.baseChange R S _ _) := by
  let b := (a.baseChange R S _ _).prodCongr (1 : S ⊗[R] Q ≃ₗ[S] S ⊗[R] Q)
  have hb : ofLinearEquiv b = ofLinearEquiv (a.baseChange R S _ _) := by
    rw [ofLinearEquiv_prodCongr, ofLinearEquiv_one, mul_one]
  rw [← hb, LinearEquiv.baseChange_prodCongr, LinearEquiv.baseChange_one]
  refine ofLinearEquiv_congr (prodRight R S S P Q) fun z => ?_
  exact (LinearEquiv.prodRight_prodCongrOfBaseChange_apply (a.baseChange R S _ _)
    (1 : S ⊗[R] Q ≃ₗ[S] S ⊗[R] Q) z).symm

/-- **Base change of automorphism classes.** Extending scalars from `R` to `S` carries the
class of an automorphism of a finite projective module to the class of the induced automorphism
of `S ⊗[R] P`. -/
@[simp]
theorem map_ofLinearEquiv (a : P ≃ₗ[R] P) :
    map (algebraMap R S) (ofLinearEquiv a) = ofLinearEquiv (a.baseChange R S _ _) := by
  obtain ⟨Q, _, _, _, _, n, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin R P
  let c := a.prodCongr (1 : Q ≃ₗ[R] Q)
  let b := (e.symm.trans c).trans e
  have h (x : P × Q) : b (e x) = e (c x) := by simp [b]
  have hc : ofLinearEquiv c = ofLinearEquiv a := by
    rw [ofLinearEquiv_prodCongr, ofLinearEquiv_one, mul_one]
  rw [← ofLinearEquiv_baseChange_prod_one S a Q, ← hc, ofLinearEquiv_congr e h,
    map_ofLinearEquiv_fin, ofLinearEquiv_baseChange_congr S e h]

end BaseChange

end TauCeti.AlgebraicK1
