/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Homology.HomotopyCategory.Bifunctor
public import TauCeti.Algebra.Homology.LinearHomComplex.Basic
public import TauCeti.Algebra.Homology.LinearHomComplex.Homotopy
public import TauCeti.Algebra.Homology.ModuleCat.Tensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Localization.Adjunction
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential

/-!
# The Hom complex out of a tensor product of complexes

Let `K`, `L` and `M` be cochain complexes of modules over a commutative ring `R`. A cochain `w`
of degree `n` from the tensor product `K ⊗ L` to `M` curries to the cochain
`x ↦ (y ↦ w (x ⊗ y))` of degree `n` from `K` to the `R`-linear Hom complex `Hom(L, M)`, and this
is a bijection. With Mathlib's conventions for the differential `δ` of cochains and for the
differential `d (x ⊗ y) = d x ⊗ y + (-1)^p x ⊗ d y` of the tensor product, currying commutes with
`δ` without any sign. It therefore gives an isomorphism of `R`-linear Hom complexes

`Hom(K ⊗ L, M) ≅ Hom(K, Hom(L, M))`,

natural in `K`, `L` and `M`. In degree zero its cocycles are the morphisms of complexes, and two
morphisms are homotopic exactly when their cocycles differ by a coboundary. So currying is a
bijection `(K ⊗ L ⟶ M) ≃ (K ⟶ Hom(L, M))`, which makes tensoring on the right with `L` left
adjoint to `Hom(L, -)`, and it preserves the homotopy relation. Both functors descend to homotopy
categories, where `- ⊗ L` is the totalized tensor bifunctor
`CategoryTheory.Functor.map₂HomotopyCategory` and `Hom(L, -)` is
`TauCeti.linearHomComplexHomotopyFunctor`, so the adjunction descends along the localization
`HomotopyCategory.quotient` (`CategoryTheory.Adjunction.localization`).

This is the input from which the derived tensor-Hom adjunction on unbounded derived categories of
modules is built: if `L` is K-flat and `I` is K-injective, then `Hom(L, I)` is K-injective, because
a map from an acyclic complex `A` to `Hom(L, I)` uncurries to a map from the acyclic complex
`A ⊗ L` to `I`.

## Main definitions

* `CochainComplex.HomComplex.Cochain.curry`: currying, as an `R`-linear equivalence of cochains.
* `TauCeti.linearHomComplexCurryIso`: the isomorphism `Hom(K ⊗ L, M) ≅ Hom(K, Hom(L, M))` of
  complexes of `R`-modules.
* `TauCeti.linearHomComplexCurryRightIso`: the isomorphism `Hom(K ⊗ L, M) ≅ Hom(L, Hom(K, M))`
  currying the right factor of the source, after the Koszul interchange `L ⊗ K ≅ K ⊗ L`.
* `TauCeti.linearHomComplexHomEquiv`: the bijection `(K ⊗ L ⟶ M) ≃ (K ⟶ Hom(L, M))`, and
  `TauCeti.linearHomComplexHomEquivHomotopy`, the corresponding bijection of homotopies.
* `TauCeti.tensorRightLinearHomComplexAdjunction`: the adjunction `- ⊗ L ⊣ Hom(L, -)` on cochain
  complexes of `R`-modules.
* `TauCeti.tensorRightLinearHomComplexHomotopyAdjunction`: the same adjunction on homotopy
  categories.

## Main results

* `CochainComplex.HomComplex.Cochain.δ_curry`: currying commutes with the differentials.
* `TauCeti.linearHomComplexCurryIso_hom_naturality_fst`,
  `TauCeti.linearHomComplexCurryIso_hom_naturality_snd` and
  `TauCeti.linearHomComplexCurryIso_hom_naturality_target`: naturality in the three complexes.
* `TauCeti.linearHomComplexCurryRightIso_hom_f_apply_v_apply`: currying the right factor is
  `(-1)^(p r)` times evaluation at `x ⊗ ℓ`, for `x` in `Kᵖ` and `ℓ` in `Lʳ`, and
  `TauCeti.linearHomComplexCurryRightIso_inv_f_apply_v_apply` evaluates its inverse.
* `TauCeti.isKInjective_linearHomComplex`: the Hom complex from a K-flat complex to a K-injective
  complex is K-injective.

## References

* The Stacks Project, Section 15.73, Lemma 15.73.1 (Tag 0A5Y), and the proof of
  Lemma 15.75.1 (Tag 0A65).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe v

namespace CochainComplex.HomComplex.Cochain

variable {R : Type v} [CommRing R] {K L M : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}

/-- The value `x ↦ (y ↦ w (x ⊗ y))` of the curried cochain on an element `x` of degree `p`. -/
private def curryAux (w : Cochain (K ⊗ L) M n) (p q : ℤ) (hpq : p + n = q) :
    K.X p →ₗ[R] Cochain L M q where
  toFun x := Cochain.mk fun a b hab => ModuleCat.ofHom
    ((ιTensorObj K L p a (p + a) rfl ≫ w.v (p + a) b (by omega)).hom.comp
      (TensorProduct.mk R (K.X p) (L.X a) x))
  map_add' x x' := by
    ext a b hab y
    simp
  map_smul' r x := by
    ext a b hab y
    simp only [mk_v, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.smul_apply,
      ModuleCat.hom_smul, smul_v, RingHom.id_apply]
    rw [← map_smul, TensorProduct.mk_apply, TensorProduct.mk_apply, TensorProduct.smul_tmul']

/-- The curried form `x ↦ (y ↦ w (x ⊗ y))` of a cochain `w`, the forward map of `curry`. -/
private def curryFun (w : Cochain (K ⊗ L) M n) : Cochain K (linearHomComplex R L M) n :=
  Cochain.mk fun p q hpq => ModuleCat.ofHom (curryAux w p q hpq)

private lemma curryFun_v_hom_apply_v_hom_apply (w : Cochain (K ⊗ L) M n) {p q : ℤ}
    (hpq : p + n = q) (x : K.X p) {a b : ℤ} (hab : a + q = b) (y : L.X a) {i : ℤ}
    (hi : p + a = i) :
    (((curryFun w |>.v p q hpq).hom x : Cochain L M q).v a b hab).hom y =
      (w.v i b (by omega)).hom ((ιTensorObj K L p a i hi).hom (x ⊗ₜ y)) := by
  subst hi
  rfl

/-- The component `x ⊗ y ↦ z(x)(y)` of the uncurried cochain on the summand `K^p ⊗ L^a`. -/
private def uncurryAux (z : Cochain K (linearHomComplex R L M) n) (p a j : ℤ)
    (h : p + a + n = j) : K.X p ⊗ L.X a ⟶ M.X j :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun x y => (((z.v p (p + n) rfl).hom x : Cochain L M (p + n)).v a j (by omega)).hom y)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- The uncurried form `x ⊗ y ↦ z(x)(y)` of a cochain `z`, the inverse map of `curry`. -/
private def uncurryFun (z : Cochain K (linearHomComplex R L M) n) : Cochain (K ⊗ L) M n :=
  Cochain.mk fun i j hij =>
    mapBifunctorDesc fun p a (h : p + a = i) => uncurryAux z p a j (by omega)

private lemma uncurryFun_v_hom_ιTensorObj_apply (z : Cochain K (linearHomComplex R L M) n)
    {i j : ℤ} (hij : i + n = j) {p a : ℤ} (h : p + a = i) (x : K.X p) (y : L.X a) {q : ℤ}
    (hpq : p + n = q) :
    ((uncurryFun z).v i j hij).hom ((ιTensorObj K L p a i h).hom (x ⊗ₜ y)) =
      (((z.v p q hpq).hom x : Cochain L M q).v a j (by omega)).hom y := by
  subst hpq
  rw [← LinearMap.comp_apply (ModuleCat.Hom.hom ((uncurryFun z).v i j hij)), ← ModuleCat.hom_comp,
    uncurryFun, mk_v, ι_mapBifunctorDesc, uncurryAux, ModuleCat.MonoidalCategory.tensorLift_tmul]

/-- **Currying**, as an `R`-linear equivalence between the cochains of degree `n` from `K ⊗ L` to
`M` and those from `K` to the `R`-linear Hom complex of `L` and `M`. It sends `w` to
`x ↦ (y ↦ w (x ⊗ y))`, and its inverse sends `z` to `x ⊗ y ↦ z(x)(y)`. -/
def curry : Cochain (K ⊗ L) M n ≃ₗ[R] Cochain K (linearHomComplex R L M) n where
  toFun := curryFun
  invFun := uncurryFun
  left_inv w := by
    ext i j hij : 1
    refine mapBifunctor.hom_ext fun p a h => ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    have h' : p + a = i := h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [uncurryFun_v_hom_ιTensorObj_apply _ _ h' x y rfl,
      curryFun_v_hom_apply_v_hom_apply _ rfl x _ y h']
  right_inv z := ext_linearHomComplex fun p q hpq x a b hab y => by
    rw [curryFun_v_hom_apply_v_hom_apply _ hpq x hab y rfl,
      uncurryFun_v_hom_ιTensorObj_apply _ _ _ x y hpq]
  map_add' w w' := ext_linearHomComplex fun p q hpq x a b hab y => by
    simp [curryFun_v_hom_apply_v_hom_apply _ hpq x hab y rfl]
  map_smul' r w := ext_linearHomComplex fun p q hpq x a b hab y => by
    simp only [RingHom.id_apply, smul_linearHomComplex_v, ModuleCat.hom_smul, LinearMap.smul_apply,
      curryFun_v_hom_apply_v_hom_apply _ hpq x hab y rfl, Cochain.smul_v]

/-- The curried cochain evaluated on `x` and then on `y` is the original cochain evaluated on the
pure tensor `x ⊗ y`. -/
lemma curry_v_hom_apply_v_hom_apply (w : Cochain (K ⊗ L) M n) {p q : ℤ} (hpq : p + n = q)
    (x : K.X p) {a b : ℤ} (hab : a + q = b) (y : L.X a) {i : ℤ} (hi : p + a = i) :
    (((curry w |>.v p q hpq).hom x : Cochain L M q).v a b hab).hom y =
      (w.v i b (by omega)).hom ((ιTensorObj K L p a i hi).hom (x ⊗ₜ y)) :=
  curryFun_v_hom_apply_v_hom_apply w hpq x hab y hi

/-- The uncurried cochain evaluated on a pure tensor `x ⊗ y` is the original cochain evaluated on
`x` and then on `y`. -/
lemma curry_symm_v_hom_ιTensorObj_apply (z : Cochain K (linearHomComplex R L M) n) {i j : ℤ}
    (hij : i + n = j) {p a : ℤ} (h : p + a = i) (x : K.X p) (y : L.X a) {q : ℤ}
    (hpq : p + n = q) :
    ((curry.symm z).v i j hij).hom ((ιTensorObj K L p a i h).hom (x ⊗ₜ y)) =
      (((z.v p q hpq).hom x : Cochain L M q).v a j (by omega)).hom y :=
  uncurryFun_v_hom_ιTensorObj_apply z hij h x y hpq

/-- Currying commutes with the differentials of the Hom complexes. -/
lemma δ_curry (w : Cochain (K ⊗ L) M n) (m : ℤ) : δ n m (curry w) = curry (δ n m w) := by
  by_cases hnm : n + 1 = m
  swap
  · rw [δ_shape _ _ hnm, δ_shape _ _ hnm, map_zero]
  -- Evaluate both sides on `x ∈ K^p` and `y ∈ L^a`.  The right side is
  -- `d_M (w (x ⊗ y)) + (-1)^m w (d (x ⊗ y))`; the left side is `d_M (w (x ⊗ y))`
  -- `+ (-1)^q w (x ⊗ d y) + (-1)^m w (d x ⊗ y)`, and `(-1)^q = (-1)^m (-1)^p` matches the
  -- Koszul sign of `d (x ⊗ y)`.
  refine ext_linearHomComplex fun p q hpq x a b hab y => ?_
  rw [curry_v_hom_apply_v_hom_apply _ hpq x hab y rfl,
    δ_v n m hnm w (p + a) b (by omega) (b - 1) (p + a + 1) rfl rfl,
    δ_v n m hnm (curry w) p q hpq (p + n) (p + 1) (by omega) rfl]
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rw [linearHomComplex_d_hom_apply]
  dsimp only [linearHomComplex_X]
  rw [Cochain.add_v, zsmul_linearHomComplex_v,
    δ_v (p + n) q (by omega) _ a b hab (b - 1) (a + 1) (by omega) rfl]
  have hd := d_ιTensorObj_tmul K L (rfl : p + a = p + a) (ComplexShape.up_mk _ _ rfl)
    (ComplexShape.up_mk _ _ rfl) (by omega : p + 1 + a = p + a + 1)
    (by omega : p + (a + 1) = p + a + 1) x y
  simp only [ComplexShape.ε_up_ℤ, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply] at hd ⊢
  rw [tensor_d, hd, curry_v_hom_apply_v_hom_apply _ _ _ _ _ (rfl : p + a = p + a),
    curry_v_hom_apply_v_hom_apply _ _ _ _ _ (by omega : p + (a + 1) = p + a + 1),
    curry_v_hom_apply_v_hom_apply _ _ _ _ _ (by omega : p + 1 + a = p + a + 1),
    map_add, map_zsmul, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    show m + p = q by omega]
  abel

/-- Uncurrying commutes with the differentials of the Hom complexes. -/
lemma δ_curry_symm (z : Cochain K (linearHomComplex R L M) n) (m : ℤ) :
    δ n m (curry.symm z) = curry.symm (δ n m z) := by
  rw [LinearEquiv.eq_symm_apply, ← δ_curry, LinearEquiv.apply_symm_apply]

section Naturality

variable {K' L' M' : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Currying is natural in the first tensor factor. -/
lemma curry_ofHom_whiskerRight_comp (f : K' ⟶ K) (w : Cochain (K ⊗ L) M n) :
    curry ((Cochain.ofHom (f ▷ L)).comp w (zero_add n)) =
      (Cochain.ofHom f).comp (curry w) (zero_add n) :=
  ext_linearHomComplex fun p q hpq x a b hab y => by
    simp only [curry_v_hom_apply_v_hom_apply _ _ _ _ _ rfl, zero_cochain_comp_v, ofHom_v,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [whiskerRight_f_ιTensorObj_tmul]

/-- Currying is natural in the second tensor factor, which becomes the source of the inner Hom
complex. -/
lemma curry_ofHom_whiskerLeft_comp (g : L' ⟶ L) (w : Cochain (K ⊗ L) M n) :
    curry ((Cochain.ofHom (K ◁ g)).comp w (zero_add n)) =
      (curry w).comp (Cochain.ofHom (TauCeti.linearHomComplexPrecomp R g M)) (add_zero n) :=
  ext_linearHomComplex fun p q hpq x a b hab y => by
    simp only [curry_v_hom_apply_v_hom_apply _ _ _ _ _ rfl, zero_cochain_comp_v,
      comp_zero_cochain_v, ofHom_v, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [TauCeti.linearHomComplexPrecomp_f_apply]
    simp only [curry_v_hom_apply_v_hom_apply _ _ _ _ _ rfl, zero_cochain_comp_v, ofHom_v,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [whiskerLeft_f_ιTensorObj_tmul]

/-- Currying is natural in the target, which becomes the target of the inner Hom complex. -/
lemma curry_comp_ofHom (w : Cochain (K ⊗ L) M n) (h : M ⟶ M') :
    curry (w.comp (Cochain.ofHom h) (add_zero n)) =
      (curry w).comp (Cochain.ofHom (TauCeti.linearHomComplexPostcomp R L h)) (add_zero n) :=
  ext_linearHomComplex fun p q hpq x a b hab y => by
    simp only [curry_v_hom_apply_v_hom_apply _ _ _ _ _ rfl, comp_zero_cochain_v, ofHom_v,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [TauCeti.linearHomComplexPostcomp_f_apply]
    simp only [curry_v_hom_apply_v_hom_apply _ _ _ _ _ rfl, comp_zero_cochain_v, ofHom_v,
      ModuleCat.hom_comp, LinearMap.comp_apply]

end Naturality

end CochainComplex.HomComplex.Cochain

namespace TauCeti

open CochainComplex HomComplex

variable {R : Type v} [CommRing R] (K L M : CochainComplex (ModuleCat.{v} R) ℤ)

/-- **The Hom complex out of a tensor product.** Currying identifies the `R`-linear Hom complex
from `K ⊗ L` to `M` with the Hom complex from `K` to the `R`-linear Hom complex of `L` and `M`. -/
def linearHomComplexCurryIso :
    linearHomComplex R (K ⊗ L) M ≅ linearHomComplex R K (linearHomComplex R L M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (Cochain.curry : Cochain (K ⊗ L) M n ≃ₗ[R] _).toModuleIso)
    (fun n m _ => by
      ext (w : ModuleCat.of R (Cochain (K ⊗ L) M n))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      rw [linearHomComplex_d_hom_apply, linearHomComplex_d_hom_apply]
      exact Cochain.δ_curry w m)

@[simp]
lemma linearHomComplexCurryIso_hom_f_apply (n : ℤ)
    (w : ModuleCat.of R (Cochain (K ⊗ L) M n)) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexCurryIso K L M).hom.f n) w) =
      (Cochain.curry w : ModuleCat.of R (Cochain K (linearHomComplex R L M) n)) :=
  (rfl)

@[simp]
lemma linearHomComplexCurryIso_inv_f_apply (n : ℤ)
    (z : ModuleCat.of R (Cochain K (linearHomComplex R L M) n)) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexCurryIso K L M).inv.f n) z) =
      (Cochain.curry.symm z : ModuleCat.of R (Cochain (K ⊗ L) M n)) :=
  (rfl)

variable {K L M}

/-- The curried isomorphism is natural in the first tensor factor. -/
@[reassoc]
lemma linearHomComplexCurryIso_hom_naturality_fst {K' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K' ⟶ K) :
    linearHomComplexPrecomp R (f ▷ L) M ≫ (linearHomComplexCurryIso K' L M).hom =
      (linearHomComplexCurryIso K L M).hom ≫
        linearHomComplexPrecomp R f (linearHomComplex R L M) := by
  ext n (w : ModuleCat.of R (Cochain (K ⊗ L) M n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, linearHomComplexCurryIso_hom_f_apply,
    linearHomComplexCurryIso_hom_f_apply, linearHomComplexPrecomp_f_apply]
  exact Cochain.curry_ofHom_whiskerRight_comp f w

/-- The curried isomorphism is natural in the second tensor factor. -/
@[reassoc]
lemma linearHomComplexCurryIso_hom_naturality_snd {L' : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : L' ⟶ L) :
    linearHomComplexPrecomp R (K ◁ g) M ≫ (linearHomComplexCurryIso K L' M).hom =
      (linearHomComplexCurryIso K L M).hom ≫
        linearHomComplexPostcomp R K (linearHomComplexPrecomp R g M) := by
  ext n (w : ModuleCat.of R (Cochain (K ⊗ L) M n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, linearHomComplexCurryIso_hom_f_apply,
    linearHomComplexCurryIso_hom_f_apply, linearHomComplexPostcomp_f_apply]
  exact Cochain.curry_ofHom_whiskerLeft_comp g w

/-- The curried isomorphism is natural in the target. -/
@[reassoc]
lemma linearHomComplexCurryIso_hom_naturality_target {M' : CochainComplex (ModuleCat.{v} R) ℤ}
    (h : M ⟶ M') :
    linearHomComplexPostcomp R (K ⊗ L) h ≫ (linearHomComplexCurryIso K L M').hom =
      (linearHomComplexCurryIso K L M).hom ≫
        linearHomComplexPostcomp R K (linearHomComplexPostcomp R L h) := by
  ext n (w : ModuleCat.of R (Cochain (K ⊗ L) M n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [linearHomComplexPostcomp_f_apply, linearHomComplexCurryIso_hom_f_apply,
    linearHomComplexCurryIso_hom_f_apply, linearHomComplexPostcomp_f_apply]
  exact Cochain.curry_comp_ofHom w h

section CurryRight

variable (K L M)

/-- **Currying the right factor.** A cochain `K ⊗ L ⟶ M` is precomposed with the Koszul
interchange `L ⊗ K ≅ K ⊗ L` and curried into a cochain from `L` to `Hom(K, M)`. -/
def linearHomComplexCurryRightIso :
    linearHomComplex R (K ⊗ L) M ≅ linearHomComplex R L (linearHomComplex R K M) :=
  ((linearHomComplexFunctor R).mapIso (β_ L K).op).app M ≪≫ linearHomComplexCurryIso L K M

/-- Currying the right factor is precomposition with the interchange `L ⊗ K ⟶ K ⊗ L`, then
currying. -/
theorem linearHomComplexCurryRightIso_hom :
    (linearHomComplexCurryRightIso K L M).hom =
      linearHomComplexPrecomp R (β_ L K).hom M ≫ (linearHomComplexCurryIso L K M).hom :=
  (rfl)

/-- Uncurrying the right factor is uncurrying, then precomposition with the interchange
`K ⊗ L ⟶ L ⊗ K`. -/
theorem linearHomComplexCurryRightIso_inv :
    (linearHomComplexCurryRightIso K L M).inv =
      (linearHomComplexCurryIso L K M).inv ≫ linearHomComplexPrecomp R (β_ L K).inv M :=
  (rfl)

variable {K L M}

/-- **The Koszul sign of currying the right factor.** The curried form of a cochain `f` from
`K ⊗ L` to `M` takes `ℓ` in `Lʳ` and `x` in `Kᵖ` to `(-1)^(p r)` times the value of `f` at `x ⊗ ℓ`:
the Koszul sign of moving `ℓ` past `x`. -/
theorem linearHomComplexCurryRightIso_hom_f_apply_v_apply {m r p : ℤ}
    (f : (linearHomComplex R (K ⊗ L) M).X m) (l : L.X r) (x : K.X p) :
    ((((((linearHomComplexCurryRightIso K L M).hom.f m).hom f :
        Cochain L (linearHomComplex R K M) m).v r (r + m) rfl).hom l :
          Cochain K M (r + m)).v p (r + p + m) (by omega)).hom x =
      (p * r).negOnePow • ((f : Cochain (K ⊗ L) M m).v (r + p) (r + p + m) rfl).hom
        ((HomologicalComplex.ιTensorObj K L p r (r + p) (add_comm p r)).hom (x ⊗ₜ l)) := by
  have hβ := congrArg (fun g => g.hom (l ⊗ₜ x))
    (HomologicalComplex.ιTensorObj_tensorBraiding_hom_f L K r p (r + p) rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ComplexShape.σ_up_ℤ, Units.smul_def,
    ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply] at hβ
  rw [linearHomComplexCurryRightIso_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, linearHomComplexCurryIso_hom_f_apply,
    Cochain.curry_v_hom_apply_v_hom_apply _ rfl l _ x rfl, linearHomComplexPrecomp_f_apply,
    Cochain.zero_cochain_comp_v _ _ _ _ rfl, Cochain.ofHom_v]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, braiding_eq_tensorBraiding, hβ, map_zsmul,
    mul_comm r p, Units.smul_def]

/-- **The Koszul sign of uncurrying the right factor.** The uncurried form of a cochain
`ℓ ↦ T_ℓ` from `L` to `Hom(K, M)` takes `x ⊗ ℓ`, for `x` in `Kᵖ` and `ℓ` in `Lʳ`, to `(-1)^(p r)`
times `T_ℓ x`. -/
@[simp]
theorem linearHomComplexCurryRightIso_inv_f_apply_v_apply {m r p : ℤ}
    (T : (linearHomComplex R L (linearHomComplex R K M)).X m) (l : L.X r) (x : K.X p) :
    (dsimp% only [linearHomComplex_X]
      ((((linearHomComplexCurryRightIso K L M).inv.f m).hom T :
        Cochain (K ⊗ L) M m).v (r + p) (r + p + m) rfl).hom
          ((HomologicalComplex.ιTensorObj K L p r (r + p) (add_comm p r)).hom (x ⊗ₜ l))) =
      (p * r).negOnePow • ((((T : Cochain L (linearHomComplex R K M) m).v r (r + m) rfl).hom l :
        Cochain K M (r + m)).v p (r + p + m) (by omega)).hom x := by
  have := linearHomComplexCurryRightIso_hom_f_apply_v_apply
    (((linearHomComplexCurryRightIso K L M).inv.f m).hom T) l x
  have hT : ((linearHomComplexCurryRightIso K L M).hom.f m).hom
      (((linearHomComplexCurryRightIso K L M).inv.f m).hom T) = T :=
    Iso.inv_hom_id_apply (HomologicalComplex.Hom.isoApp (linearHomComplexCurryRightIso K L M) m) T
  rw [hT] at this
  rw [this, smul_smul, Int.units_mul_self, one_smul]

end CurryRight

variable (K L M)

/-- **Tensor–Hom adjunction for complexes of modules.** Morphisms of complexes `K ⊗ L ⟶ M`
correspond to morphisms `K ⟶ Hom(L, M)` into the `R`-linear Hom complex, by currying the
associated degree-zero cocycles. -/
def linearHomComplexHomEquiv : (K ⊗ L ⟶ M) ≃ (K ⟶ linearHomComplex R L M) where
  toFun f := Cocycle.homOf (Cocycle.mk (Cochain.curry (Cochain.ofHom f)) 1 (zero_add 1)
    (by rw [Cochain.δ_curry, δ_ofHom, map_zero]))
  invFun g := Cocycle.homOf (Cocycle.mk (Cochain.curry.symm (Cochain.ofHom g)) 1 (zero_add 1)
    (by rw [Cochain.δ_curry_symm, δ_ofHom, map_zero]))
  left_inv f := Cochain.ofHom_injective (by simp)
  right_inv g := Cochain.ofHom_injective (by simp)

variable {K L M}

/-- The cocycle of `linearHomComplexHomEquiv f` is the curried cocycle of `f`. -/
@[simp]
lemma ofHom_linearHomComplexHomEquiv (f : K ⊗ L ⟶ M) :
    Cochain.ofHom (linearHomComplexHomEquiv K L M f) = Cochain.curry (Cochain.ofHom f) := by
  simp [linearHomComplexHomEquiv]

/-- The cocycle of `(linearHomComplexHomEquiv K L M).symm g` is the uncurried cocycle of `g`. -/
@[simp]
lemma ofHom_linearHomComplexHomEquiv_symm (g : K ⟶ linearHomComplex R L M) :
    Cochain.ofHom ((linearHomComplexHomEquiv K L M).symm g) =
      Cochain.curry.symm (Cochain.ofHom g) := by
  simp [linearHomComplexHomEquiv]

/-- The curried morphism sends `x` of degree `p` to the cochain `y ↦ f (x ⊗ y)`. -/
@[simp]
lemma linearHomComplexHomEquiv_f_hom_apply_v_hom_apply (f : K ⊗ L ⟶ M) {p : ℤ} (x : K.X p)
    {a b : ℤ} (hab : a + p = b) (y : L.X a) :
    (dsimp% only [linearHomComplex_X]
      ((((linearHomComplexHomEquiv K L M f).f p).hom x : Cochain L M p).v a b hab).hom y) =
      (f.f b).hom ((ιTensorObj K L p a b (by omega)).hom (x ⊗ₜ y)) := by
  have h := Cochain.congr_v (ofHom_linearHomComplexHomEquiv f) p p (add_zero p)
  rw [Cochain.ofHom_v] at h
  rw [h, Cochain.curry_v_hom_apply_v_hom_apply _ _ _ _ _ (by omega : p + a = b), Cochain.ofHom_v]

/-- The uncurried morphism sends `x ⊗ y` to `g(x)(y)`. -/
@[simp]
lemma linearHomComplexHomEquiv_symm_f_hom_ιTensorObj_apply (g : K ⟶ linearHomComplex R L M)
    {p a i : ℤ} (h : p + a = i) (x : K.X p) (y : L.X a) :
    (((linearHomComplexHomEquiv K L M).symm g).f i).hom ((ιTensorObj K L p a i h).hom (x ⊗ₜ y)) =
      (((g.f p).hom x : Cochain L M p).v a i (by omega)).hom y := by
  have h' := Cochain.congr_v (ofHom_linearHomComplexHomEquiv_symm g) i i (add_zero i)
  rw [Cochain.ofHom_v] at h'
  rw [h', Cochain.curry_symm_v_hom_ιTensorObj_apply _ _ h x y (add_zero p), Cochain.ofHom_v]

@[simp]
lemma linearHomComplexHomEquiv_zero : linearHomComplexHomEquiv K L M 0 = 0 :=
  Cochain.ofHom_injective (by simp)

/-- Homotopies between morphisms `K ⊗ L ⟶ M` correspond to homotopies between their curried
forms `K ⟶ Hom(L, M)`. -/
def linearHomComplexHomEquivHomotopy (f g : K ⊗ L ⟶ M) :
    Homotopy f g ≃
      Homotopy (linearHomComplexHomEquiv K L M f) (linearHomComplexHomEquiv K L M g) :=
  (Cochain.equivHomotopy f g).trans <|
    (Equiv.subtypeEquiv (Cochain.curry : Cochain (K ⊗ L) M (-1) ≃ₗ[R] _).toEquiv fun z => by
      simp only [LinearEquiv.coe_toEquiv, ofHom_linearHomComplexHomEquiv]
      rw [Cochain.δ_curry, ← map_add, Cochain.curry.injective.eq_iff]).trans
      (Cochain.equivHomotopy _ _).symm

/-- `linearHomComplexHomEquiv` is natural in the first tensor factor. -/
lemma linearHomComplexHomEquiv_naturality_left {K' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K' ⟶ K) (g : K ⊗ L ⟶ M) :
    linearHomComplexHomEquiv K' L M (f ▷ L ≫ g) = f ≫ linearHomComplexHomEquiv K L M g :=
  Cochain.ofHom_injective (by
    simp only [ofHom_linearHomComplexHomEquiv, Cochain.ofHom_comp,
      Cochain.curry_ofHom_whiskerRight_comp])

/-- `(linearHomComplexHomEquiv K L M).symm` is natural in the first tensor factor. -/
lemma linearHomComplexHomEquiv_symm_naturality_left {K' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K' ⟶ K) (g : K ⟶ linearHomComplex R L M) :
    (linearHomComplexHomEquiv K' L M).symm (f ≫ g) =
      f ▷ L ≫ (linearHomComplexHomEquiv K L M).symm g := by
  rw [Equiv.symm_apply_eq, linearHomComplexHomEquiv_naturality_left, Equiv.apply_symm_apply]

/-- `linearHomComplexHomEquiv` is natural in the second tensor factor. -/
lemma linearHomComplexHomEquiv_naturality_snd {L' : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : L' ⟶ L) (f : K ⊗ L ⟶ M) :
    linearHomComplexHomEquiv K L' M (K ◁ g ≫ f) =
      linearHomComplexHomEquiv K L M f ≫ linearHomComplexPrecomp R g M :=
  Cochain.ofHom_injective (by
    simp only [ofHom_linearHomComplexHomEquiv, Cochain.ofHom_comp,
      Cochain.curry_ofHom_whiskerLeft_comp])

/-- `linearHomComplexHomEquiv` is natural in the target. -/
lemma linearHomComplexHomEquiv_naturality_right {M' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⊗ L ⟶ M) (g : M ⟶ M') :
    linearHomComplexHomEquiv K L M' (f ≫ g) =
      linearHomComplexHomEquiv K L M f ≫ linearHomComplexPostcomp R L g :=
  Cochain.ofHom_injective (by
    simp only [ofHom_linearHomComplexHomEquiv, Cochain.ofHom_comp, Cochain.curry_comp_ofHom])

variable (L)

/-- Tensoring on the right with `L` is left adjoint to the `R`-linear Hom complex out of `L`. -/
def tensorRightLinearHomComplexAdjunction :
    tensorRight L ⊣ (linearHomComplexFunctor R).obj (Opposite.op L) :=
  Adjunction.mkOfHomEquiv
    { homEquiv K M := linearHomComplexHomEquiv K L M
      homEquiv_naturality_left_symm f g := linearHomComplexHomEquiv_symm_naturality_left f g
      homEquiv_naturality_right f g := linearHomComplexHomEquiv_naturality_right f g }

@[simp]
lemma tensorRightLinearHomComplexAdjunction_homEquiv (K M : CochainComplex (ModuleCat.{v} R) ℤ) :
    (tensorRightLinearHomComplexAdjunction L).homEquiv K M = linearHomComplexHomEquiv K L M := by
  rw [tensorRightLinearHomComplexAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- On homotopy categories, tensoring on the right with the class of `L` is induced by tensoring
complexes on the right with `L`. The square commutes on the nose, by
`Functor.map₂HomotopyCategory`. -/
private instance catCommSqTensorRightQuotient :
    CatCommSq (tensorRight L) (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ))
      (HomotopyCategory.quotient _ _)
      (((curriedTensor (ModuleCat.{v} R)).map₂HomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj
        ((HomotopyCategory.quotient _ _).obj L)) :=
  ⟨Iso.refl _⟩

/-- On homotopy categories, the `R`-linear Hom complex out of the class of `L` is induced by the
`R`-linear Hom complex out of `L`. The square commutes on the nose, by
`linearHomComplexHomotopyFunctor`. -/
private instance catCommSqLinearHomComplexFunctorQuotient :
    CatCommSq ((linearHomComplexFunctor R).obj (Opposite.op L))
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)) (HomotopyCategory.quotient _ _)
      ((linearHomComplexHomotopyFunctor R (ModuleCat.{v} R)).obj
        (Opposite.op ((HomotopyCategory.quotient _ _).obj L))) :=
  ⟨Iso.refl _⟩

/-- **Tensor–Hom adjunction on homotopy categories.** Tensoring on the right with `L` is left
adjoint to the `R`-linear Hom complex out of `L` on the homotopy category of complexes of
`R`-modules: it is the localization (`Adjunction.localization`) of
`tensorRightLinearHomComplexAdjunction` along `HomotopyCategory.quotient`, the localization at
homotopy equivalences. -/
def tensorRightLinearHomComplexHomotopyAdjunction :
    ((curriedTensor (ModuleCat.{v} R)).map₂HomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj
        ((HomotopyCategory.quotient _ _).obj L) ⊣
      (linearHomComplexHomotopyFunctor R (ModuleCat.{v} R)).obj
        (Opposite.op ((HomotopyCategory.quotient _ _).obj L)) :=
  (tensorRightLinearHomComplexAdjunction L).localization (HomotopyCategory.quotient _ _)
    (homotopyEquivalences _ _) (HomotopyCategory.quotient _ _) (homotopyEquivalences _ _) _ _

/-- On homotopy classes of chain maps, the adjunction on homotopy categories is currying. -/
lemma tensorRightLinearHomComplexHomotopyAdjunction_homEquiv_quotient_map
    {K M : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⊗ L ⟶ M) :
    (tensorRightLinearHomComplexHomotopyAdjunction L).homEquiv
        ((HomotopyCategory.quotient _ _).obj K) ((HomotopyCategory.quotient _ _).obj M)
        ((HomotopyCategory.quotient _ _).map f) =
      (HomotopyCategory.quotient _ _).map (linearHomComplexHomEquiv K L M f) := by
  have h : linearHomComplexHomEquiv K L M f =
      (tensorRightLinearHomComplexAdjunction L).unit.app K ≫
        ((linearHomComplexFunctor R).obj (Opposite.op L)).map f := by
    rw [← tensorRightLinearHomComplexAdjunction_homEquiv]
    exact Adjunction.homEquiv_unit _ _ _ _
  refine ((tensorRightLinearHomComplexHomotopyAdjunction L).homEquiv_unit _ _ _).trans
    (Eq.trans ?_ (congrArg _ h.symm))
  simp only [tensorRightLinearHomComplexHomotopyAdjunction, Adjunction.localization_unit_app,
    CatCommSq.iso, Iso.refl_hom, NatTrans.id_app]
  -- Both comparison squares are identities. Their objects agree with those of the adjacent
  -- morphisms only up to `Functor.comp_obj` and `linearHomComplexHomotopyFunctor_obj_obj`, so the
  -- identities are removed with `erw`.
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  -- The image of `quotient.map f` is `quotient.map` of the postcomposition with `f`, by
  -- `linearHomComplexHomotopyFunctor_obj_map`.
  exact (Functor.map_comp _ _ _).symm

variable {L}

/-- The adjunction on homotopy categories is natural in the second tensor factor. -/
lemma tensorRightLinearHomComplexHomotopyAdjunction_homEquiv_whiskerLeft
    {K L' M : CochainComplex (ModuleCat.{v} R) ℤ} (g : L' ⟶ L)
    (f : (HomotopyCategory.quotient _ _).obj (K ⊗ L) ⟶ (HomotopyCategory.quotient _ _).obj M) :
    (tensorRightLinearHomComplexHomotopyAdjunction L').homEquiv
        ((HomotopyCategory.quotient _ _).obj K) ((HomotopyCategory.quotient _ _).obj M)
        ((HomotopyCategory.quotient _ _).map (K ◁ g) ≫ f) =
      (tensorRightLinearHomComplexHomotopyAdjunction L).homEquiv
          ((HomotopyCategory.quotient _ _).obj K) ((HomotopyCategory.quotient _ _).obj M) f ≫
        ((linearHomComplexHomotopyFunctor R (ModuleCat.{v} R)).map
          ((HomotopyCategory.quotient _ _).map g).op).app
            ((HomotopyCategory.quotient _ _).obj M) := by
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  have h : (HomotopyCategory.quotient _ _).map (linearHomComplexHomEquiv K L' M (K ◁ g ≫ f)) =
      (HomotopyCategory.quotient _ _).map (linearHomComplexHomEquiv K L M f) ≫
        (HomotopyCategory.quotient _ _).map (linearHomComplexPrecomp R g M) := by
    rw [linearHomComplexHomEquiv_naturality_snd, Functor.map_comp]
  rw [tensorRightLinearHomComplexHomotopyAdjunction_homEquiv_quotient_map,
    linearHomComplexHomotopyFunctor_map_app]
  -- In the goal, the classes of `K ⊗ L'` and `K ⊗ L` are values of the tensor bifunctor on homotopy
  -- categories (`Functor.map₂HomotopyCategory_obj_obj`), and the classes of the Hom complexes are
  -- values of `linearHomComplexHomotopyFunctor` (`linearHomComplexHomotopyFunctor_obj_obj`). These
  -- are equal by definition, but not syntactically, so `rw [← Functor.map_comp]` does not apply.
  exact (congrArg _ (Functor.map_comp _ _ _).symm).trans
    ((tensorRightLinearHomComplexHomotopyAdjunction_homEquiv_quotient_map L' _).trans h)

/-- The `R`-linear Hom complex from a K-flat complex to a K-injective complex is K-injective. -/
instance isKInjective_linearHomComplex (I : CochainComplex (ModuleCat.{v} R) ℤ) [L.IsKFlat]
    [I.IsKInjective] : (linearHomComplex R L I).IsKInjective where
  nonempty_homotopy_zero {A} f hA := by
    have hAL : (A ⊗ L).Acyclic := fun i => (IsKFlat.acyclic_tensor A hA i).of_iso (β_ L A)
    obtain ⟨h⟩ := IsKInjective.nonempty_homotopy_zero
      ((linearHomComplexHomEquiv A L I).symm f) hAL
    exact ⟨(Homotopy.ofEq (by simp)).trans
      ((linearHomComplexHomEquivHomotopy _ _ h).trans (Homotopy.ofEq (by simp)))⟩

end TauCeti
