/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.PerfectPairing.Prod
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Wall quadratic forms

Let `R` be a commutative ring and `ε : R`. A *Wall quadratic form* on an `R`-module `M` is a
perfect `ε`-symmetric pairing `λ` together with a quadratic refinement `μ : M → R ⧸ (1 - ε)` whose
polar is the class of `λ` and with `λ x x = (1 + ε) μ x`. The definition is stated for any
`ε : R`, but the diagonal condition at `x = 0` forces `ε ^ 2 = 1` (`sq_eq_one`), so forms exist
only for such `ε`; the constructions `ofBilin` and `hyperbolic` take this equation as a
hypothesis.

## Main definitions

* `TauCeti.WallQuadraticForm R ε M`: the forms.
* `TauCeti.WallQuadraticForm.IsometryEquiv`: linear equivalences preserving `λ` and `μ`.
* `TauCeti.WallQuadraticForm.ofBilin`: the form `λ = β + ε βᵗ`, `μ x = β x x` of a bilinear `β`.
* `TauCeti.WallQuadraticForm.prod`, `TauCeti.WallQuadraticForm.neg`: orthogonal sum and negative.
* `TauCeti.WallQuadraticForm.hyperbolic`: the hyperbolic form on `M × Module.Dual R M`.

## Main results

* `TauCeti.WallQuadraticForm.sq_eq_one`: a Wall form exists only if `ε ^ 2 = 1`.
* `TauCeti.WallQuadraticForm.isPerfPair_pairing` and
  `TauCeti.WallQuadraticForm.isUnit_det_toMatrix_pairing`: the pairing is perfect, and its Gram
  matrix in a finite basis has unit determinant.
* `TauCeti.WallQuadraticForm.Equivalent.neg` and `TauCeti.WallQuadraticForm.Equivalent.prod`:
  equivalence is compatible with negation and orthogonal sum.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition, §5.
-/

public section

namespace TauCeti

/-- A Wall `ε`-quadratic form over the commutative ring `R` on the module `M`: a perfect
`ε`-symmetric pairing with a quadratic refinement. The definition is stated for any `ε : R`, but
the diagonal condition at `x = 0` forces `ε ^ 2 = 1`, so forms exist only for such `ε`. -/
@[ext] structure WallQuadraticForm (R : Type*) [CommRing R] (ε : R) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- The `ε`-symmetric pairing. -/
  pairing : LinearMap.BilinForm R M
  /-- The quadratic refinement, with values in `R ⧸ (1 - ε)`. -/
  refinement : QuadraticMap R M (R ⧸ Ideal.span {1 - ε})
  /-- The pairing is `ε`-symmetric. -/
  pairing_swap : ∀ x y, pairing y x = ε * pairing x y
  /-- The pairing identifies the module with its dual. -/
  bijective_pairing : Function.Bijective pairing
  /-- The polar of the refinement is the class of the pairing. -/
  polar_refinement : ∀ x y,
    QuadraticMap.polar refinement x y = Ideal.Quotient.mk (Ideal.span {1 - ε}) (pairing x y)
  /-- The diagonal of the pairing is `1 + ε` times any lift of the refinement. -/
  pairing_self : ∀ x a, Ideal.Quotient.mk (Ideal.span {1 - ε}) a = refinement x →
    pairing x x = (1 + ε) * a

namespace WallQuadraticForm
variable {R : Type*} [CommRing R] {ε : R} {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- An isometry of Wall quadratic forms: a linear equivalence preserving the pairing and the
refinement. -/
structure IsometryEquiv (Q : WallQuadraticForm R ε M) (Q' : WallQuadraticForm R ε N) extends
    M ≃ₗ[R] N where
  /-- The equivalence preserves the pairing. -/
  pairing_map : ∀ x y, Q'.pairing (toLinearEquiv x) (toLinearEquiv y) = Q.pairing x y
  /-- The equivalence preserves the refinement. -/
  refinement_map : ∀ x, Q'.refinement (toLinearEquiv x) = Q.refinement x

attribute [simp] IsometryEquiv.pairing_map IsometryEquiv.refinement_map

/-- Two Wall quadratic forms are equivalent when there is an isometry between them. -/
@[expose] def Equivalent (Q : WallQuadraticForm R ε M) (Q' : WallQuadraticForm R ε N) : Prop :=
  Nonempty (Q.IsometryEquiv Q')

namespace IsometryEquiv
variable {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε N}
  {Q'' : WallQuadraticForm R ε P}

@[ext] theorem ext {e f : Q.IsometryEquiv Q'} (h : ∀ x, e.toLinearEquiv x = f.toLinearEquiv x) :
    e = f := by
  have he : e.toLinearEquiv = f.toLinearEquiv := LinearEquiv.ext h
  cases e
  cases f
  congr

variable (Q) in
/-- The identity isometry. -/
def refl : Q.IsometryEquiv Q where
  toLinearEquiv := .refl R M
  pairing_map _ _ := rfl
  refinement_map _ := rfl

/-- The inverse isometry. -/
def symm (e : Q.IsometryEquiv Q') : Q'.IsometryEquiv Q where
  toLinearEquiv := e.toLinearEquiv.symm
  pairing_map x y := by
    rw [← e.pairing_map, e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply]
  refinement_map x := by rw [← e.refinement_map, e.toLinearEquiv.apply_symm_apply]

/-- The composition of isometries. -/
def trans (e : Q.IsometryEquiv Q') (f : Q'.IsometryEquiv Q'') : Q.IsometryEquiv Q'' where
  toLinearEquiv := e.toLinearEquiv.trans f.toLinearEquiv
  pairing_map x y := (f.pairing_map _ _).trans (e.pairing_map x y)
  refinement_map x := (f.refinement_map _).trans (e.refinement_map x)

@[simp] theorem refl_toLinearEquiv (Q : WallQuadraticForm R ε M) :
    (refl Q).toLinearEquiv = LinearEquiv.refl R M := (rfl)

@[simp] theorem symm_toLinearEquiv (e : Q.IsometryEquiv Q') :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := (rfl)

@[simp] theorem trans_toLinearEquiv (e : Q.IsometryEquiv Q') (f : Q'.IsometryEquiv Q'') :
    (e.trans f).toLinearEquiv = e.toLinearEquiv.trans f.toLinearEquiv := (rfl)

end IsometryEquiv

namespace Equivalent
variable {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε N}
  {Q'' : WallQuadraticForm R ε P}

/-- A Wall quadratic form is equivalent to itself. -/
protected theorem refl (Q : WallQuadraticForm R ε M) : Q.Equivalent Q := ⟨.refl Q⟩

/-- Equivalence of Wall quadratic forms is symmetric. -/
protected theorem symm (h : Q.Equivalent Q') : Q'.Equivalent Q := h.map IsometryEquiv.symm

/-- Equivalence of Wall quadratic forms is transitive. -/
protected theorem trans (h : Q.Equivalent Q') (h' : Q'.Equivalent Q'') : Q.Equivalent Q'' :=
  h.elim fun e ↦ h'.map e.trans

end Equivalent

/-- The Wall form `λ = β + ε βᵗ`, `μ x = β x x` of a bilinear form `β` whose symmetrization is
perfect. -/
def ofBilin (hε : ε ^ 2 = 1) (β : LinearMap.BilinForm R M)
    (hβ : Function.Bijective (β + ε • β.flip)) : WallQuadraticForm R ε M where
  pairing := β + ε • β.flip
  refinement := (Ideal.Quotient.mkₐ R (Ideal.span {1 - ε})).toLinearMap.compQuadraticMap
    β.toQuadraticMap
  pairing_swap x y := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply,
      smul_eq_mul]
    linear_combination (-β y x) * hε
  bijective_pairing := hβ
  polar_refinement x y := by
    simp [QuadraticMap.polar, TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self ε]
    ring
  pairing_self x a ha := by
    rw [LinearMap.compQuadraticMap_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ha)
    simp only [LinearMap.BilinMap.toQuadraticMap_apply] at hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply,
      smul_eq_mul]
    linear_combination (-(1 + ε)) * hc + c * hε

/-- The pairing of `ofBilin`. -/
@[simp] theorem ofBilin_pairing (hε : ε ^ 2 = 1) (β : LinearMap.BilinForm R M)
    (hβ : Function.Bijective (β + ε • β.flip)) (x y : M) :
    (ofBilin hε β hβ).pairing x y = β x y + ε * β y x := (rfl)

/-- The refinement of `ofBilin`. -/
@[simp] theorem ofBilin_refinement (hε : ε ^ 2 = 1) (β : LinearMap.BilinForm R M)
    (hβ : Function.Bijective (β + ε • β.flip)) (x : M) :
    (ofBilin hε β hβ).refinement x = Ideal.Quotient.mk (Ideal.span {1 - ε}) (β x x) := (rfl)

/-- The pairing identifies the module with its dual on both sides. -/
theorem isPerfPair_pairing (Q : WallQuadraticForm R ε M) : Q.pairing.IsPerfPair := by
  refine ⟨Q.bijective_pairing, (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun f ↦ ?_⟩
  · apply (injective_iff_map_eq_zero _).mp Q.bijective_pairing.1
    refine LinearMap.ext fun y ↦ ?_
    have h := LinearMap.congr_fun hx y
    rw [LinearMap.flip_apply, LinearMap.zero_apply] at h
    rw [Q.pairing_swap, h, mul_zero, LinearMap.zero_apply]
  · obtain ⟨x, rfl⟩ := Q.bijective_pairing.2 f
    refine ⟨ε • x, LinearMap.ext fun y ↦ ?_⟩
    rw [LinearMap.flip_apply, map_smul, smul_eq_mul, ← Q.pairing_swap]

/-- The pairing of a Wall form with `ε = 1` is symmetric. -/
theorem isSymm_pairing (Q : WallQuadraticForm R ε M) (hε : ε = 1) : Q.pairing.IsSymm :=
  ⟨fun x y ↦ (Q.pairing_swap y x).trans (by simp only [hε, one_mul])⟩

/-- A Wall `ε`-quadratic form exists only if `ε ^ 2 = 1`. -/
theorem sq_eq_one (Q : WallQuadraticForm R ε M) : ε ^ 2 = 1 := by
  -- At `x = 0` the pairing vanishes, while the lift `1 - ε` of the zero refinement gives
  -- `(1 + ε) * (1 - ε)`.
  have h := Q.pairing_self 0 (1 - ε) (by
    rw [QuadraticMap.map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _)
  simp only [map_zero] at h
  linear_combination h

/-- A vector on which the refinement vanishes pairs to zero with itself. -/
theorem pairing_self_eq_zero_of_refinement_eq_zero (Q : WallQuadraticForm R ε M) {x : M}
    (h : Q.refinement x = 0) : Q.pairing x x = 0 := by
  simpa using Q.pairing_self x 0 (by rw [map_zero, h])

/-- The refinement of a sum is the sum of the refinements plus the class of the pairing. -/
theorem refinement_add (Q : WallQuadraticForm R ε M) (x y : M) :
    Q.refinement (x + y) =
      Q.refinement x + Q.refinement y + Ideal.Quotient.mk (Ideal.span {1 - ε}) (Q.pairing x y) := by
  rw [← Q.polar_refinement, QuadraticMap.polar]
  abel

/-- The Gram matrix of a Wall pairing in a finite basis has unit determinant. -/
theorem isUnit_det_toMatrix_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : WallQuadraticForm R ε M) (b : Module.Basis ι R M) :
    IsUnit (LinearMap.BilinForm.toMatrix b Q.pairing).det :=
  b.isUnit_det_of_isPerfPair b Q.pairing Q.isPerfPair_pairing

/-- The orthogonal sum of two Wall quadratic forms. -/
def prod (Q : WallQuadraticForm R ε M) (Q' : WallQuadraticForm R ε N) :
    WallQuadraticForm R ε (M × N) where
  pairing := Q.pairing.prod Q'.pairing
  refinement := Q.refinement.prod Q'.refinement
  pairing_swap x y := by simp [Q.pairing_swap x.1, Q'.pairing_swap x.2, mul_add]
  bijective_pairing := by
    have := Q.isPerfPair_pairing
    have := Q'.isPerfPair_pairing
    exact LinearMap.IsPerfPair.bijective_left (Q.pairing.prod Q'.pairing)
  polar_refinement x y := by
    rw [QuadraticMap.polar_prod, Q.polar_refinement, Q'.polar_refinement]
    simp
  pairing_self x a ha := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Q.refinement x.1)
    have hc : Ideal.Quotient.mk (Ideal.span {1 - ε}) (a - b) = Q'.refinement x.2 := by
      rw [map_sub, ha, hb, QuadraticMap.prod_apply, add_sub_cancel_left]
    simp [Q.pairing_self _ _ hb, Q'.pairing_self _ _ hc, mul_sub]

/-- The pairing of an orthogonal sum is the orthogonal sum of the pairings. -/
theorem prod_pairing (Q : WallQuadraticForm R ε M) (Q' : WallQuadraticForm R ε N) :
    (Q.prod Q').pairing = Q.pairing.prod Q'.pairing := (rfl)

/-- The pairing of an orthogonal sum, evaluated. -/
@[simp] theorem prod_pairing_apply (Q : WallQuadraticForm R ε M) (Q' : WallQuadraticForm R ε N)
    (x y : M × N) : (Q.prod Q').pairing x y = Q.pairing x.1 y.1 + Q'.pairing x.2 y.2 :=
  LinearMap.BilinForm.prod_apply _ _ x y

/-- The refinement of an orthogonal sum. -/
@[simp] theorem prod_refinement (Q : WallQuadraticForm R ε M) (Q' : WallQuadraticForm R ε N)
    (x : M × N) : (Q.prod Q').refinement x = Q.refinement x.1 + Q'.refinement x.2 := (rfl)

/-- The negative of a Wall quadratic form. -/
def neg (Q : WallQuadraticForm R ε M) : WallQuadraticForm R ε M where
  pairing := -Q.pairing
  refinement := -Q.refinement
  pairing_swap x y := by simp [Q.pairing_swap x]
  bijective_pairing := by
    have h : ⇑(-Q.pairing) = Equiv.neg _ ∘ Q.pairing := funext fun x ↦ by simp
    rw [h]
    exact (Equiv.neg _).bijective.comp Q.bijective_pairing
  polar_refinement x y := by
    rw [FunLike.coe_neg, QuadraticMap.polar_neg, Q.polar_refinement]
    simp
  pairing_self x a ha := by
    have h : Ideal.Quotient.mk (Ideal.span {1 - ε}) (-a) = Q.refinement x := by
      rw [map_neg, ha, neg_apply, neg_neg]
    simp [Q.pairing_self _ _ h]

/-- The pairing of the negative is the negative of the pairing. -/
theorem neg_pairing (Q : WallQuadraticForm R ε M) : Q.neg.pairing = -Q.pairing := (rfl)

/-- The pairing of the negative, evaluated. -/
@[simp] theorem neg_pairing_apply (Q : WallQuadraticForm R ε M) (x y : M) :
    Q.neg.pairing x y = -Q.pairing x y := (rfl)

/-- The refinement of the negative. -/
@[simp] theorem neg_refinement (Q : WallQuadraticForm R ε M) (x : M) :
    Q.neg.refinement x = -Q.refinement x := (rfl)

/-- Transport of a Wall quadratic form along a linear equivalence. -/
def map (Q : WallQuadraticForm R ε M) (e : M ≃ₗ[R] N) : WallQuadraticForm R ε N where
  pairing := LinearMap.BilinForm.congr e Q.pairing
  refinement := Q.refinement.comp e.symm.toLinearMap
  pairing_swap x y := by
    rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.congr_apply]
    exact Q.pairing_swap _ _
  bijective_pairing := by
    have h : ⇑(LinearMap.BilinForm.congr e Q.pairing) =
        e.arrowCongr (.refl R R) ∘ Q.pairing ∘ e.symm := funext fun x ↦ LinearMap.ext fun y ↦ by
      simp [LinearMap.BilinForm.congr_apply]
    rw [h]
    exact (e.arrowCongr (.refl R R)).bijective.comp (Q.bijective_pairing.comp e.symm.bijective)
  polar_refinement x y := by
    have h : QuadraticMap.polar (Q.refinement.comp e.symm.toLinearMap) x y =
        QuadraticMap.polar Q.refinement (e.symm x) (e.symm y) := by simp [QuadraticMap.polar]
    simp [h, Q.polar_refinement, LinearMap.BilinForm.congr_apply]
  pairing_self x a ha := by
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap] at ha
    rw [LinearMap.BilinForm.congr_apply]
    exact Q.pairing_self (e.symm x) a ha

@[simp] theorem map_pairing (Q : WallQuadraticForm R ε M) (e : M ≃ₗ[R] N) (x y : N) :
    (Q.map e).pairing x y = Q.pairing (e.symm x) (e.symm y) := (rfl)

@[simp] theorem map_refinement (Q : WallQuadraticForm R ε M) (e : M ≃ₗ[R] N) (x : N) :
    (Q.map e).refinement x = Q.refinement (e.symm x) := (rfl)

/-- The given linear equivalence is an isometry from a form to its transport. -/
def isometryEquivMap (Q : WallQuadraticForm R ε M) (e : M ≃ₗ[R] N) : Q.IsometryEquiv (Q.map e) where
  toLinearEquiv := e
  pairing_map x y := by rw [map_pairing, e.symm_apply_apply, e.symm_apply_apply]
  refinement_map x := by rw [map_refinement, e.symm_apply_apply]

@[simp] theorem isometryEquivMap_toLinearEquiv (Q : WallQuadraticForm R ε M) (e : M ≃ₗ[R] N) :
    (Q.isometryEquivMap e).toLinearEquiv = e := (rfl)

section Hyperbolic
variable (R M) [Module.IsReflexive R M]

/-- The bilinear form `((x, f), (y, g)) ↦ f y` whose symmetrization is hyperbolic. -/
private def evalBilin : LinearMap.BilinForm R (M × Module.Dual R M) :=
  LinearMap.compl₁₂ (LinearMap.id : Module.Dual R M →ₗ[R] Module.Dual R M)
    (LinearMap.snd R M (Module.Dual R M)) (LinearMap.fst R M (Module.Dual R M))

private theorem bijective_evalBilin_add (hε : ε ^ 2 = 1) :
    Function.Bijective (evalBilin R M + ε • (evalBilin R M).flip) := by
  let u : Rˣ := ⟨ε, ε, by rw [← sq, hε], by rw [← sq, hε]⟩
  -- Up to swapping the factors on the left, the form is the orthogonal sum of the evaluation
  -- pairing and the evaluation pairing twisted by `ε`, both perfect.
  have h : evalBilin R M + ε • (evalBilin R M).flip =
      ((LinearMap.id : Module.Dual R M →ₗ[R] Module.Dual R M).compl₁₂
          (LinearMap.fst R (Module.Dual R M) M) (LinearMap.fst R M (Module.Dual R M)) +
        ((Module.Dual.eval R M).compl₁₂ (LinearEquiv.smulOfUnit u : M ≃ₗ[R] M)
          (LinearEquiv.refl R (Module.Dual R M))).compl₁₂
          (LinearMap.snd R (Module.Dual R M) M) (LinearMap.snd R M (Module.Dual R M))).compl₁₂
        (LinearEquiv.prodComm R M (Module.Dual R M)) (LinearEquiv.refl R (M × Module.Dual R M)) :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      simp [evalBilin, u, LinearEquiv.smulOfUnit, Units.smul_def]
  rw [h]
  exact LinearMap.IsPerfPair.bijective_left _

/-- The hyperbolic Wall form on `M × Module.Dual R M`, with `λ (x, f) (y, g) = f y + ε g x` and
`μ (x, f) = f x`. -/
def hyperbolic (hε : ε ^ 2 = 1) : WallQuadraticForm R ε (M × Module.Dual R M) :=
  ofBilin hε (evalBilin R M) (bijective_evalBilin_add R M hε)

variable {R M}

/-- The pairing of the hyperbolic form. -/
@[simp] theorem hyperbolic_pairing (hε : ε ^ 2 = 1) (x y : M × Module.Dual R M) :
    (hyperbolic R M hε).pairing x y = x.2 y.1 + ε * y.2 x.1 := (rfl)

/-- The refinement of the hyperbolic form. -/
@[simp] theorem hyperbolic_refinement (hε : ε ^ 2 = 1) (x : M × Module.Dual R M) :
    (hyperbolic R M hε).refinement x = Ideal.Quotient.mk (Ideal.span {1 - ε}) (x.2 x.1) := (rfl)

end Hyperbolic

namespace IsometryEquiv
variable {R : Type*} [CommRing R] {ε : R} {M M' N N' P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  [AddCommGroup P] [Module R P]

/-- The orthogonal sum of two isometries. -/
def prod {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε M'}
    {S : WallQuadraticForm R ε N} {S' : WallQuadraticForm R ε N'} (e : Q.IsometryEquiv Q')
    (f : S.IsometryEquiv S') : (Q.prod S).IsometryEquiv (Q'.prod S') where
  toLinearEquiv := e.toLinearEquiv.prodCongr f.toLinearEquiv
  pairing_map x y := by simp [e.pairing_map, f.pairing_map]
  refinement_map x := by simp [e.refinement_map, f.refinement_map]

@[simp] theorem prod_toLinearEquiv {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε M'}
    {S : WallQuadraticForm R ε N} {S' : WallQuadraticForm R ε N'} (e : Q.IsometryEquiv Q')
    (f : S.IsometryEquiv S') :
    (e.prod f).toLinearEquiv = e.toLinearEquiv.prodCongr f.toLinearEquiv := (rfl)

/-- An isometry is also an isometry between the negatives. -/
def neg {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε M'} (e : Q.IsometryEquiv Q') :
    Q.neg.IsometryEquiv Q'.neg where
  toLinearEquiv := e.toLinearEquiv
  pairing_map x y := by simp
  refinement_map x := by simp

@[simp] theorem neg_toLinearEquiv {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε M'}
    (e : Q.IsometryEquiv Q') : e.neg.toLinearEquiv = e.toLinearEquiv := (rfl)

/-- Orthogonal sum is commutative up to isometry. -/
def prodComm (Q : WallQuadraticForm R ε M) (S : WallQuadraticForm R ε N) :
    (Q.prod S).IsometryEquiv (S.prod Q) where
  toLinearEquiv := .prodComm R M N
  pairing_map x y := by simp [add_comm]
  refinement_map x := by simp [add_comm]

/-- Orthogonal sum is associative up to isometry. -/
def prodAssoc (Q : WallQuadraticForm R ε M) (S : WallQuadraticForm R ε N)
    (T : WallQuadraticForm R ε P) : ((Q.prod S).prod T).IsometryEquiv (Q.prod (S.prod T)) where
  toLinearEquiv := .prodAssoc R M N P
  pairing_map x y := by simp [add_assoc]
  refinement_map x := by simp [add_assoc]

@[simp] theorem prodComm_toLinearEquiv (Q : WallQuadraticForm R ε M) (S : WallQuadraticForm R ε N) :
    (prodComm Q S).toLinearEquiv = LinearEquiv.prodComm R M N := (rfl)

@[simp] theorem prodAssoc_toLinearEquiv (Q : WallQuadraticForm R ε M)
    (S : WallQuadraticForm R ε N) (T : WallQuadraticForm R ε P) :
    (prodAssoc Q S T).toLinearEquiv = LinearEquiv.prodAssoc R M N P := (rfl)

/-- A summand on a subsingleton module may be discarded. -/
def prodUnique [Subsingleton N] (Q : WallQuadraticForm R ε M) (S : WallQuadraticForm R ε N) :
    (Q.prod S).IsometryEquiv Q := by
  let : Unique N := uniqueOfSubsingleton 0
  refine ⟨LinearEquiv.prodUnique, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [prod_pairing_apply, Subsingleton.elim x.2 0, map_zero, LinearMap.zero_apply, add_zero,
      LinearEquiv.prodUnique_apply, LinearEquiv.prodUnique_apply]
  · rw [prod_refinement, Subsingleton.elim x.2 0, QuadraticMap.map_zero, add_zero,
      LinearEquiv.prodUnique_apply]

@[simp] theorem prodUnique_apply [Subsingleton N] (Q : WallQuadraticForm R ε M)
    (S : WallQuadraticForm R ε N) (x : M × N) : (prodUnique Q S).toLinearEquiv x = x.1 :=
  letI : Unique N := uniqueOfSubsingleton 0; LinearEquiv.prodUnique_apply x

variable [Module.IsReflexive R M] [Module.IsReflexive R N]

/-- Linearly equivalent modules give isometric hyperbolic forms. -/
def hyperbolicCongr (hε : ε ^ 2 = 1) (e : M ≃ₗ[R] N) :
    (hyperbolic R M hε).IsometryEquiv (hyperbolic R N hε) where
  toLinearEquiv := e.prodCongr e.symm.dualMap
  pairing_map x y := by simp
  refinement_map x := by simp

/-- A sum of hyperbolic forms is the hyperbolic form of the sum. -/
def hyperbolicProd (hε : ε ^ 2 = 1) :
    ((hyperbolic R M hε).prod (hyperbolic R N hε)).IsometryEquiv (hyperbolic R (M × N) hε) where
  toLinearEquiv := (LinearEquiv.prodProdProdComm R M (Module.Dual R M) N (Module.Dual R N)).trans
    ((LinearEquiv.refl R (M × N)).prodCongr (Module.dualProdDualEquivDual R M N))
  pairing_map x y := by
    simp
    ring
  refinement_map x := by simp

@[simp] theorem hyperbolicCongr_toLinearEquiv (hε : ε ^ 2 = 1) (e : M ≃ₗ[R] N) :
    (hyperbolicCongr hε e).toLinearEquiv = e.prodCongr e.symm.dualMap := (rfl)

@[simp] theorem hyperbolicProd_toLinearEquiv (hε : ε ^ 2 = 1) :
    (hyperbolicProd (M := M) (N := N) hε).toLinearEquiv =
      (LinearEquiv.prodProdProdComm R M (Module.Dual R M) N (Module.Dual R N)).trans
        ((LinearEquiv.refl R (M × N)).prodCongr (Module.dualProdDualEquivDual R M N)) := (rfl)

/-- Negating the dual coordinate identifies the negative of a hyperbolic form with itself. -/
def hyperbolicNeg (hε : ε ^ 2 = 1) : (hyperbolic R M hε).neg.IsometryEquiv (hyperbolic R M hε) where
  toLinearEquiv := (LinearEquiv.refl R _).prodCongr (LinearEquiv.neg R)
  pairing_map x y := by simp [add_comm]
  refinement_map x := by simp

@[simp] theorem hyperbolicNeg_toLinearEquiv (hε : ε ^ 2 = 1) :
    (hyperbolicNeg (M := M) hε).toLinearEquiv =
      (LinearEquiv.refl R M).prodCongr (LinearEquiv.neg R) := (rfl)

end IsometryEquiv

namespace Equivalent
variable {R : Type*} [CommRing R] {ε : R} {M M' N N' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε M'}

/-- The negatives of equivalent forms are equivalent. -/
protected theorem neg (h : Q.Equivalent Q') : Q.neg.Equivalent Q'.neg :=
  h.map IsometryEquiv.neg

/-- Orthogonal sums of equivalent forms are equivalent. -/
protected theorem prod {S : WallQuadraticForm R ε N} {S' : WallQuadraticForm R ε N'}
    (h : Q.Equivalent Q') (h' : S.Equivalent S') : (Q.prod S).Equivalent (Q'.prod S') :=
  h.elim fun e ↦ h'.map e.prod

end Equivalent

end WallQuadraticForm
end TauCeti
