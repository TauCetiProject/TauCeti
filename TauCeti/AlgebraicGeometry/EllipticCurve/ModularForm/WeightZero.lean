/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm.WeaklyHolomorphic
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Modular functions of level one over an arbitrary ring

Let `R` be a commutative ring. The functions on elliptic Weierstrass equations over `R`-algebras are
the elements of `R[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]`, which is written `R ⊗[ℤ] Universal.EllipticRing` here.
The value of such a function `x` at an equation `W` over an `R`-algebra `S` is `W.evalElliptic R x`.
A *modular function of level one over `R`* is a function `x` with `x(C • W) = x(W)` for every `W`
and every change of variables `C` (`WeierstrassCurve.modularFunctions R`), that is, a function which
only depends on the pointed isomorphism class of the elliptic curve.

The main theorem is that the modular functions over `R` are the polynomials in the `j`-invariant,
for every commutative ring `R` (`WeierstrassCurve.modularFunctions_eq_range_aeval_j`), and that `j`
is algebraically independent over `R` (`WeierstrassCurve.aeval_j_injective`). No integer has to be
invertible or regular in `R`: the cases of residue characteristic `2` and `3`, and of rings with
nilpotent elements, are included. For `R = ℤ` these are the weakly holomorphic modular forms of
weight `0` (`WeierstrassCurve.isWeaklyHolomorphicModularForm_zero_iff`).

## Outline of the proof

Suppose first that `R` is a domain, and let `x` be a modular function. Evaluating `x` at the curve
`WeierstrassCurve.ofJNe0Or1728` with `j`-invariant `X` over `R[X][1 / (X(X - 1728))]` gives a
polynomial `p` and an `n` with `(X(X - 1728))ⁿ x = p` at that curve. Over an algebraically closed
field, curves with the same `j`-invariant are isomorphic, so `(j(j - 1728))ⁿ x = p(j)`. The factors
`j - c`, for `c = 0` and `c = 1728`, can be cancelled one at a time: if `(j - c) y = p(j)`, then
evaluating at a curve with `j = c` over the fraction field of `R` shows `p(c) = 0`.

For general `R`, the modular functions over `R` are the kernel of `f ⊗ R`, for a homomorphism
`f : ℤ[a₁, ⋯, a₆][Δ⁻¹] → ℤ[a₁, ⋯, a₆][Δ⁻¹][u, u⁻¹, r, s, t]` of torsion-free abelian groups. By the
case of the fields `ℤ/p`, the kernel of `f` commutes with reduction modulo every prime `p`. Hence it
commutes with every base change (`LinearMap.ker_baseChange_of_forall_isMaximal`).

## Main definitions

* `WeierstrassCurve.Universal.ellipticCurveOver R`: the universal elliptic Weierstrass curve over
  `R`-algebras.
* `WeierstrassCurve.evalElliptic`: the value of a function at an elliptic Weierstrass curve.
* `WeierstrassCurve.modularFunctions R`: the `R`-algebra of modular functions of level one.
* `WeierstrassCurve.polynomialEquivModularFunctions`: the isomorphism of `R[X]` with
  `modularFunctions R` sending `X` to the `j`-invariant.

## References

* P. Deligne, *Courbes elliptiques : formulaire d'après J. Tate*, in *Modular functions of one
  variable IV*, Lecture Notes in Math. 476, Springer, 1975.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 8.2.1.
* J. Igusa, *Fiber systems of Jacobian varieties III*, Amer. J. Math. 81 (1959), §2.
-/

public section

noncomputable section

open Polynomial TensorProduct

universe u v

-- `Localization` carries its own `ℤ`-algebra structure; the tensor products below use the canonical
-- one of a ring.
attribute [local instance high] Ring.toIntAlgebra

namespace WeierstrassCurve

open Universal TauCeti.WeierstrassChange ChangeRing

/-! ### Evaluation at an elliptic Weierstrass curve -/

section Eval

variable (R : Type u) [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  (W : WeierstrassCurve S) [W.IsElliptic]

/-- The **universal elliptic Weierstrass curve over `R`-algebras**: the base change of
`Universal.ellipticCurve` to `R ⊗ ℤ[a₁, ⋯, a₆][Δ⁻¹]`. Every elliptic Weierstrass curve over an
`R`-algebra is its base change along the evaluation homomorphism `evalElliptic`
(`map_evalElliptic_ellipticCurveOver`). -/
abbrev Universal.ellipticCurveOver : WeierstrassCurve (R ⊗[ℤ] EllipticRing) :=
  ellipticCurve.map (Algebra.TensorProduct.includeRight : _ →ₐ[ℤ] R ⊗[ℤ] EllipticRing).toRingHom

/-- The `j`-invariant of the universal curve over `R` is that of the universal curve over `ℤ`. -/
theorem ellipticCurveOver_j : (ellipticCurveOver R).j = 1 ⊗ₜ ellipticCurve.j :=
  map_j _ _

/-- **Evaluation at an elliptic Weierstrass curve** `W` over an `R`-algebra `S`: the homomorphism of
`R`-algebras `R ⊗ ℤ[a₁, ⋯, a₆][Δ⁻¹] → S` substituting the coefficients of `W`. -/
def evalElliptic : R ⊗[ℤ] EllipticRing →ₐ[R] S :=
  Algebra.TensorProduct.lift (Algebra.ofId R S) W.specializeElliptic.toIntAlgHom
    fun _ _ ↦ .all _ _

@[simp]
theorem evalElliptic_tmul (r : R) (f : EllipticRing) :
    W.evalElliptic R (r ⊗ₜ f) = r • W.specializeElliptic f := by
  simp [evalElliptic, Algebra.smul_def, Algebra.ofId_apply]

/-- Every elliptic Weierstrass curve over an `R`-algebra is a base change of the universal one. -/
@[simp]
theorem map_evalElliptic_ellipticCurveOver :
    (ellipticCurveOver R).map (W.evalElliptic R : _ →+* S) = W := by
  rw [ellipticCurveOver, map_map]
  conv_rhs => rw [← W.map_specializeElliptic]
  congr 1
  ext
  simp

/-- The value at `W` of the `j`-invariant of the universal curve is the `j`-invariant of `W`. -/
theorem evalElliptic_j : W.evalElliptic R (ellipticCurveOver R).j = W.j := by
  have := map_j (ellipticCurveOver R) (W.evalElliptic R : _ →+* S)
  simp only [map_evalElliptic_ellipticCurveOver] at this
  exact this.symm

/-- The value at `W` of a polynomial in the `j`-invariant. -/
theorem evalElliptic_aeval_j (p : R[X]) :
    W.evalElliptic R (aeval (ellipticCurveOver R).j p) = aeval W.j p := by
  rw [← aeval_algHom_apply, evalElliptic_j]

/-- Evaluation is compatible with homomorphisms of `R`-algebras. -/
theorem evalElliptic_map {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T)
    (x : R ⊗[ℤ] EllipticRing) :
    (W.map (φ : S →+* T)).evalElliptic R x = φ (W.evalElliptic R x) := by
  induction x with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul r f => simp [specializeElliptic_map]

/-- Evaluation at the universal curve is the identity. -/
@[simp]
theorem evalElliptic_ellipticCurveOver :
    (ellipticCurveOver R).evalElliptic R = .id R (R ⊗[ℤ] EllipticRing) := by
  ext f
  simp

end Eval

/-! ### Modular functions -/

variable (R : Type u) [CommRing R]

/-- The homomorphism `ℤ[a₁, ⋯, a₆][Δ⁻¹] →+* ℤ[a₁, ⋯, a₆][Δ⁻¹][u, u⁻¹, r, s, t]` classifying the
curve `C • W`, for the universal elliptic curve `W` and the universal change of variables `C` of it.
It is the right unit of the Weierstrass Hopf algebroid with `Δ` inverted. -/
private def ellipticRightUnit : EllipticRing →+* ChangeRing EllipticRing :=
  (universalChange EllipticRing • ellipticCurve.map (algebraMap _ _)).specializeElliptic

/-- The defining property of `ellipticRightUnit`: composed with the homomorphism classifying a pair
`(W, C)`, it classifies `C • W`. -/
private theorem lift_comp_ellipticRightUnit {S : Type v} [CommRing S] (W : WeierstrassCurve S)
    [W.IsElliptic] (C : VariableChange S) :
    (lift (W.specializeElliptic, C)).comp ellipticRightUnit = (C • W).specializeElliptic := by
  have h : (universalChange EllipticRing • ellipticCurve.map (algebraMap _ _)).map
      (lift (W.specializeElliptic, C)) = C • W := by
    rw [← map_variableChange, map_lift, map_map, lift_comp_algebraMap, map_specializeElliptic]
  rw [ellipticRightUnit, ← specializeElliptic_map]
  congr 1

/-- The `R`-algebra of **modular functions of level one over `R`**: the functions on elliptic
Weierstrass equations over `R`-algebras which are invariant under changes of variables
(`mem_modularFunctions_iff`). It is defined by invariance under the universal change of
variables. -/
def modularFunctions : Subalgebra R (R ⊗[ℤ] EllipticRing) :=
  AlgHom.equalizer
    (Algebra.TensorProduct.map (.id R R) ellipticRightUnit.toIntAlgHom)
    (Algebra.TensorProduct.map (.id R R)
      (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom)

private theorem mem_modularFunctions_iff_map_eq {x : R ⊗[ℤ] EllipticRing} : x ∈ modularFunctions R ↔
    Algebra.TensorProduct.map (.id R R) ellipticRightUnit.toIntAlgHom x =
      Algebra.TensorProduct.map (.id R R)
        (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom x :=
  Iff.rfl

variable {R}

/-- The value of a modular function does not change under changes of variables. -/
theorem evalElliptic_smul_of_mem {x : R ⊗[ℤ] EllipticRing} (hx : x ∈ modularFunctions R)
    {S : Type v} [CommRing S] [Algebra R S] (W : WeierstrassCurve S) [W.IsElliptic]
    (C : VariableChange S) : (C • W).evalElliptic R x = W.evalElliptic R x := by
  let ψ : R ⊗[ℤ] ChangeRing EllipticRing →ₐ[R] S :=
    Algebra.TensorProduct.lift (Algebra.ofId R S)
      (lift (W.specializeElliptic, C)).toIntAlgHom fun _ _ ↦ .all _ _
  have h₁ : ψ.comp (Algebra.TensorProduct.map (.id R R) ellipticRightUnit.toIntAlgHom) =
      (C • W).evalElliptic R := by
    ext f
    simpa [ψ] using RingHom.congr_fun (lift_comp_ellipticRightUnit W C) f
  have h₂ : ψ.comp (Algebra.TensorProduct.map (.id R R)
      (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom) = W.evalElliptic R := by
    ext f
    simp [ψ]
  rw [← h₁, ← h₂, AlgHom.comp_apply, AlgHom.comp_apply,
    (mem_modularFunctions_iff_map_eq R).mp hx]

/-- A function on elliptic Weierstrass equations is a modular function exactly when it is invariant
under all changes of variables, over all `R`-algebras in the universe of `R`. -/
theorem mem_modularFunctions_iff {x : R ⊗[ℤ] EllipticRing} : x ∈ modularFunctions R ↔
    ∀ (S : Type u) [CommRing S] [Algebra R S] (W : WeierstrassCurve S) [W.IsElliptic]
      (C : VariableChange S), (C • W).evalElliptic R x = W.evalElliptic R x := by
  refine ⟨fun hx S _ _ W _ C ↦ evalElliptic_smul_of_mem hx W C, fun h ↦ ?_⟩
  -- test on the universal change of variables of the universal curve, over `R ⊗ Γ`
  let k : ChangeRing EllipticRing →+* R ⊗[ℤ] ChangeRing EllipticRing :=
    (Algebra.TensorProduct.includeRight : _ →ₐ[ℤ] R ⊗[ℤ] ChangeRing EllipticRing).toRingHom
  have hk (z : ChangeRing EllipticRing) : k z = 1 ⊗ₜ z := by simp [k]
  let W := ellipticCurve.map (k.comp (algebraMap _ _))
  have hW : W.specializeElliptic = k.comp (algebraMap _ _) := specializeElliptic_map_ellipticCurve _
  have h₁ : (((universalChange EllipticRing).map k) • W).evalElliptic R =
      Algebra.TensorProduct.map (.id R R) ellipticRightUnit.toIntAlgHom := by
    ext f
    have hl : ChangeRing.lift (W.specializeElliptic, (universalChange EllipticRing).map k) = k := by
      rw [hW, ← lift_symm_apply, Equiv.apply_symm_apply]
    simp [← lift_comp_ellipticRightUnit, hl, hk]
  have h₂ : W.evalElliptic R = Algebra.TensorProduct.map (.id R R)
      (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom := by
    ext f
    simp [hW, hk]
  rw [mem_modularFunctions_iff_map_eq, ← h₁, ← h₂]
  exact h _ W _

/-- Polynomials in the `j`-invariant are modular functions. -/
theorem aeval_j_mem_modularFunctions (p : R[X]) :
    aeval (ellipticCurveOver R).j p ∈ modularFunctions R :=
  mem_modularFunctions_iff.mpr fun S _ _ W _ C ↦ by
    rw [evalElliptic_aeval_j, evalElliptic_aeval_j, variableChange_j]

/-! ### Polynomials in the `j`-invariant -/

/-- A curve with `j`-invariant `x`, when `x` and `x - 1728` are units. -/
private theorem exists_isElliptic_j_eq {S : Type*} [CommRing S] {x : S}
    (hx : IsUnit (x * (x - 1728))) :
    ∃ (E : WeierstrassCurve S) (_ : E.IsElliptic), E.j = x := by
  have : Fact (IsUnit x) := ⟨isUnit_of_mul_isUnit_left hx⟩
  have : Fact (IsUnit (x - 1728)) := ⟨isUnit_of_mul_isUnit_right hx⟩
  exact ⟨ofJNe0Or1728 x, inferInstance, ofJNe0Or1728_j _⟩

/-- The curve with `j`-invariant `X` over `R[X][1 / (X(X - 1728))]`. -/
private theorem exists_isElliptic_j_eq_algebraMap_X {q : R[X]} (hq : q = X * (X - C 1728)) :
    ∃ (E : WeierstrassCurve (Localization.Away q)) (_ : E.IsElliptic),
      E.j = algebraMap R[X] _ X := by
  refine exists_isElliptic_j_eq ?_
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away q) q
  have h' : algebraMap R[X] (Localization.Away q) q =
      algebraMap R[X] _ X * (algebraMap R[X] _ X - 1728) := by
    conv_lhs => arg 2; rw [hq]
    rw [map_mul, map_sub, map_ofNat C, map_ofNat]
  rwa [h'] at h

variable (R) in
/-- The `j`-invariant of the universal elliptic Weierstrass curve over `R` is algebraically
independent over `R`. -/
theorem aeval_j_injective : Function.Injective
    (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] R ⊗[ℤ] EllipticRing) := by
  obtain ⟨E, _, hE⟩ := exists_isElliptic_j_eq_algebraMap_X (R := R) rfl
  have hq : (X * (X - C 1728) : R[X]).Monic := monic_X.mul (monic_X_sub_C _)
  refine .of_comp (f := E.evalElliptic R) ?_
  convert IsLocalization.injective (Localization.Away (X * (X - C 1728) : R[X]))
    (Submonoid.powers_le.mpr hq.mem_nonZeroDivisors) using 1
  ext p
  rw [Function.comp_apply, evalElliptic_aeval_j, hE, aeval_algebraMap_apply, aeval_X_left_apply]

/-- If `R` has no zero divisors, then neither does `R[a₁, ⋯, a₆][Δ⁻¹]`. -/
private theorem noZeroDivisors_tensor_ellipticRing [NoZeroDivisors R] :
    NoZeroDivisors (R ⊗[ℤ] EllipticRing) := by
  -- `R ⊗ ℤ[a₁, ⋯, a₆][Δ⁻¹]` is a retract of `R[a₁, ⋯, a₆][Δ⁻¹]`
  let V : WeierstrassCurve (MvPolynomial Coeff R) :=
    WeierstrassCurve.map curve (MvPolynomial.map (Int.castRingHom R))
  let L := Localization.Away V.Δ
  let W : WeierstrassCurve L := V.map (algebraMap _ L)
  have hW : IsUnit (algebraMap _ L V.Δ) := IsLocalization.Away.algebraMap_isUnit V.Δ
  have : W.IsElliptic := ⟨by rwa [← map_Δ] at hW⟩
  let e : MvPolynomial Coeff R →ₐ[R] R ⊗[ℤ] EllipticRing :=
    MvPolynomial.aeval fun i ↦
      1 ⊗ₜ algebraMap (MvPolynomial Coeff ℤ) EllipticRing (MvPolynomial.X i)
  have he : V.map (e : _ →+* _) = ellipticCurveOver R := by
    ext <;> simp [V, e]
  have hu : IsUnit (e V.Δ) := by
    have := (ellipticCurveOver R).isUnit_Δ
    rwa [← he, map_Δ] at this
  let g : L →ₐ[R] R ⊗[ℤ] EllipticRing :=
    IsLocalization.liftAlgHom (M := .powers V.Δ) (f := e) (by
      rintro ⟨_, n, rfl⟩
      simpa using hu.pow n)
  have hg : W.map (g : L →+* _) = ellipticCurveOver R := by
    rw [← he, map_map]
    congr 1
    ext <;> simp [g]
  have hgi : Function.LeftInverse g (W.evalElliptic R) := fun x ↦ by
    rw [← evalElliptic_map]
    have : (W.map (g : L →+* _)).evalElliptic R = .id R _ := by
      simp only [hg, evalElliptic_ellipticCurveOver]
    rw [this, AlgHom.id_apply]
  exact hgi.injective.noZeroDivisors _ (map_zero _) (map_mul _)

/-! ### Modular functions over a domain -/

section Domain

variable [IsDomain R]

/-- Over a domain, a function `y` is a polynomial in `j` if `(j - c) y` is, for a constant `c`. -/
private theorem mem_range_of_sub_mul_mem_range (c : R) {y : R ⊗[ℤ] EllipticRing}
    (h : ((ellipticCurveOver R).j - algebraMap R _ c) * y ∈
      (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range) :
    y ∈ (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range := by
  classical
  have := noZeroDivisors_tensor_ellipticRing (R := R)
  obtain ⟨p, hp : aeval _ p = _⟩ := h
  -- evaluate at an elliptic curve with `j = c` over the fraction field
  have hc : p.IsRoot c := by
    let K := FractionRing R
    have := congrArg ((ofJ (algebraMap R K c)).evalElliptic R) hp
    rw [evalElliptic_aeval_j, ofJ_j, map_mul, map_sub, evalElliptic_j, ofJ_j, AlgHom.commutes,
      sub_self, zero_mul, aeval_algebraMap_apply] at this
    simpa using this
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hc
  refine ⟨q, mul_left_cancel₀ (a := (ellipticCurveOver R).j - algebraMap R _ c) ?_ ?_⟩
  · have := (map_ne_zero_iff _ (aeval_j_injective R)).mpr (X_sub_C_ne_zero c)
    simpa using this
  · simpa using hp

/-- Over a domain, a modular function is a polynomial in `j` divided by a power of `j(j - 1728)`. -/
private theorem exists_aeval_j_pow_mul_eq {x : R ⊗[ℤ] EllipticRing}
    (hx : x ∈ modularFunctions R) : ∃ (n : ℕ) (p : R[X]),
      aeval (ellipticCurveOver R).j (X * (X - C 1728) : R[X]) ^ n * x =
        aeval (ellipticCurveOver R).j p := by
  have := noZeroDivisors_tensor_ellipticRing (R := R)
  have : Nontrivial (R ⊗[ℤ] EllipticRing) := (aeval_j_injective R).nontrivial
  have : IsDomain (R ⊗[ℤ] EllipticRing) := NoZeroDivisors.to_isDomain _
  obtain ⟨q, hqX⟩ : ∃ q : R[X], q = X * (X - C 1728) := ⟨_, rfl⟩
  have hq : q ≠ 0 := hqX ▸ (monic_X.mul (monic_X_sub_C _)).ne_zero
  obtain ⟨E, _, hE⟩ := exists_isElliptic_j_eq_algebraMap_X hqX
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj q (E.evalElliptic R x)
  refine ⟨n, p, hqX ▸ ?_⟩
  -- compare at the generic elliptic curve, over an algebraically closed field `K`
  let K := AlgebraicClosure (FractionRing (R ⊗[ℤ] EllipticRing))
  let φ : R ⊗[ℤ] EllipticRing →ₐ[R] K := IsScalarTower.toAlgHom R _ K
  have hφ : Function.Injective φ := fun a b hab ↦ by
    refine IsFractionRing.injective _ (FractionRing (R ⊗[ℤ] EllipticRing))
      ((algebraMap _ K).injective ?_)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact hab
  let W := (ellipticCurveOver R).map (φ : _ →+* K)
  have hW (y) : W.evalElliptic R y = φ y := by
    rw [evalElliptic_map, evalElliptic_ellipticCurveOver, AlgHom.id_apply]
  have hj (f : R[X]) : aeval W.j f = φ (aeval (ellipticCurveOver R).j f) := by
    rw [← hW, evalElliptic_aeval_j]
  -- the curve `E` over `R[X][1/q]` specializes to a curve over `K` with the same `j`-invariant
  let τ : Localization.Away q →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := .powers q) (f := aeval W.j) (by
      rintro ⟨_, m, rfl⟩
      rw [map_pow, hj]
      exact (((map_ne_zero_iff _ hφ).mpr
        ((map_ne_zero_iff _ (aeval_j_injective R)).mpr hq)).isUnit).pow m)
  have hτ (f : R[X]) : τ (algebraMap _ _ f) = aeval W.j f := by simp [τ]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq (E.map (τ : _ →+* K)) W (by
    rw [map_j, hE]
    simpa using hτ X)
  have hτx : τ (E.evalElliptic R x) = φ x := by
    rw [← evalElliptic_map, ← evalElliptic_smul_of_mem hx _ C, ← hW]
    simp only [hC]
  apply hφ
  rw [map_mul, map_pow, ← hj, ← hj, ← hτ, ← hτ, ← hp, map_mul, map_pow, hτx, mul_comm]

/-- Over a domain, a modular function is a polynomial in `j`. -/
private theorem mem_range_aeval_j_of_isDomain {x : R ⊗[ℤ] EllipticRing}
    (hx : x ∈ modularFunctions R) :
    x ∈ (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range := by
  obtain ⟨n, p, hp⟩ := exists_aeval_j_pow_mul_eq hx
  have h := (AlgHom.mem_range _).mpr ⟨p, hp.symm⟩
  clear hp
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih (mem_range_of_sub_mul_mem_range 1728 (mem_range_of_sub_mul_mem_range 0 ?_))
    convert h using 1
    simp only [map_mul, map_sub, aeval_X, aeval_C, map_zero]
    ring

end Domain

/-! ### Base change -/

section Cokernel

/-- The homomorphism of abelian groups `f(W) ↦ f(C • W) - f(W)`, for the universal elliptic curve
`W` and its universal change of variables `C`. The modular functions over `R` are the kernel of its
base change to `R`. -/
private def coboundary : EllipticRing →ₗ[ℤ] ChangeRing EllipticRing :=
  ellipticRightUnit.toIntAlgHom.toLinearMap -
    (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom.toLinearMap

/-- The modular functions over `R` are the kernel of `coboundary ⊗ R`. -/
private theorem mem_ker_baseChange_coboundary_iff {R : Type u} [CommRing R]
    {x : R ⊗[ℤ] EllipticRing} :
    x ∈ (coboundary.baseChange R).ker ↔ x ∈ modularFunctions R := by
  rw [coboundary, LinearMap.baseChange_sub, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact Iff.rfl

private theorem j_pow_mem_ker_coboundary (n : ℕ) : ellipticCurve.j ^ n ∈ coboundary.ker := by
  have h : ellipticRightUnit ellipticCurve.j = algebraMap _ _ ellipticCurve.j := by
    simp only [ellipticRightUnit, ← map_j, map_specializeElliptic, variableChange_j]
  rw [coboundary, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp [h]

/-- The polynomials in `j` over `R` are `R`-linear combinations of modular functions over `ℤ`. -/
private theorem range_aeval_j_le (R : Type u) [CommRing R] :
    Subalgebra.toSubmodule (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range ≤
      coboundary.ker.baseChange R := by
  intro x hx
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hx
  rw [aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [ellipticCurveOver_j, Algebra.TensorProduct.tmul_pow, one_pow]
  exact Submodule.tmul_mem_baseChange_of_mem _ (j_pow_mem_ker_coboundary i)

/-- The `R`-linear combinations of modular functions over `ℤ` are polynomials in `j` over `R`. -/
private theorem ker_coboundary_baseChange_le (R : Type u) [CommRing R] :
    coboundary.ker.baseChange R ≤
      Subalgebra.toSubmodule (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  have hg' : (1 : ℤ) ⊗ₜ[ℤ] g ∈ modularFunctions ℤ := by
    rw [← mem_ker_baseChange_coboundary_iff, LinearMap.mem_ker, LinearMap.baseChange_tmul,
      LinearMap.mem_ker.mp hg, tmul_zero]
  obtain ⟨p, hp : aeval _ p = _⟩ := mem_range_aeval_j_of_isDomain hg'
  refine ⟨p.map (algebraMap ℤ R), ?_⟩
  have h := congrArg ((ellipticCurveOver R).evalElliptic ℤ) hp
  rw [evalElliptic_aeval_j, evalElliptic_tmul, one_smul] at h
  exact (aeval_map_algebraMap R _ p).trans (h.trans (by simp))

end Cokernel

/-- **The modular functions of level one over any commutative ring `R` are the polynomials in the
`j`-invariant.** Together with `aeval_j_injective`, this says that `R[X]` is the ring of functions
on elliptic Weierstrass equations over `R`-algebras which are invariant under changes of
variables. -/
theorem modularFunctions_eq_range_aeval_j (R : Type u) [CommRing R] :
    modularFunctions R = (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range := by
  have : CharZero EllipticRing := charZero_of_injective_algebraMap algebraMap_ellipticRing_injective
  refine le_antisymm (fun x hx ↦ ?_) (by rintro _ ⟨p, rfl⟩; exact aeval_j_mem_modularFunctions p)
  refine ker_coboundary_baseChange_le R ?_
  rw [← LinearMap.ker_baseChange_of_forall_isMaximal coboundary (fun p hp y hy ↦ ?_) R]
  · exact mem_ker_baseChange_coboundary_iff.mpr hx
  · exact range_aeval_j_le _ (mem_range_aeval_j_of_isDomain
      (mem_ker_baseChange_coboundary_iff.mp hy))

/-- The isomorphism of `R[X]` with the ring of modular functions of level one over `R`, sending `X`
to the `j`-invariant. -/
def polynomialEquivModularFunctions (R : Type u) [CommRing R] : R[X] ≃ₐ[R] modularFunctions R :=
  (AlgEquiv.ofInjective _ (aeval_j_injective R)).trans
    (Subalgebra.equivOfEq _ _ (modularFunctions_eq_range_aeval_j R).symm)

@[simp]
theorem coe_polynomialEquivModularFunctions_apply (p : R[X]) :
    (polynomialEquivModularFunctions R p : R ⊗[ℤ] EllipticRing) =
      aeval (ellipticCurveOver R).j p :=
  (rfl)

/-- **Weakly holomorphic modular forms of weight `0` are the integral polynomials in the
`j`-invariant.** -/
theorem isWeaklyHolomorphicModularForm_zero_iff {f : EllipticRing} :
    IsWeaklyHolomorphicModularForm 0 f ↔ ∃ p : ℤ[X], aeval ellipticCurve.j p = f := by
  let i := (Algebra.TensorProduct.lid ℤ EllipticRing).symm
  have hi (x : EllipticRing) : i x = 1 ⊗ₜ x := by simp [i]
  have hf : IsWeaklyHolomorphicModularForm 0 f ↔ i f ∈ modularFunctions ℤ := by
    simp only [mem_modularFunctions_iff, isWeaklyHolomorphicModularForm_def, hi,
      evalElliptic_tmul, Algebra.smul_def, map_one, one_mul, zpow_zero, Units.val_one]
    exact ⟨fun h S _ _ ↦ h S, fun h S _ ↦ h S⟩
  rw [hf, modularFunctions_eq_range_aeval_j, AlgHom.mem_range, ellipticCurveOver_j, ← hi]
  exact exists_congr fun p ↦ by rw [aeval_algHom_apply i, i.injective.eq_iff]

end WeierstrassCurve
