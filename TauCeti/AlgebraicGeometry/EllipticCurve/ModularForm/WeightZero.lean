/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm.WeaklyHolomorphic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Universal.OverRing
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Modular functions of level one over an arbitrary ring

Let `R` be a commutative ring. The functions on elliptic Weierstrass equations over `R`-algebras are
the elements of `R[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]`, written
`WeierstrassCurve.Universal.EllipticRingOver R` here. The value of such a function `x` at an
equation `W` over an `R`-algebra `S` is `W.specializeEllipticOver R x`.
A *modular function of level one over `R`* is a function `x` with `x(C • W) = x(W)` for every `W`
and every change of variables `C` (`TauCeti.WeierstrassCurve.modularFunctions R`), that is, a
function which only depends on the pointed isomorphism class of the elliptic curve.

The main theorem is that the modular functions over `R` are the polynomials in the `j`-invariant,
for every commutative ring `R` (`TauCeti.WeierstrassCurve.modularFunctions_eq_range_aeval_j`), and
that `j` is algebraically independent over `R`
(`WeierstrassCurve.Universal.aeval_ellipticCurveOver_j_injective`). No integer has to be invertible
or regular in `R`: the cases of residue characteristic `2` and `3`, and of rings with nilpotent
elements, are included. For `R = ℤ` these are the weakly holomorphic modular forms of
weight `0` (`WeierstrassCurve.isWeaklyHolomorphicModularForm_weight_zero_iff_exists_eval₂_j`).

## Outline of the proof

Suppose first that `R` is a domain, and let `x` be a modular function. Evaluating `x` at the curve
`WeierstrassCurve.ofJNe0Or1728` with `j`-invariant `X` over `R[X][1 / (X(X - 1728))]` gives a
polynomial `p` and an `n` with `(X(X - 1728))ⁿ x = p` at that curve. Over an algebraically closed
field, curves with the same `j`-invariant are isomorphic, so `(j(j - 1728))ⁿ x = p(j)`. The factors
`j - c`, for `c = 0` and `c = 1728`, can be cancelled one at a time: if `(j - c) y = p(j)`, then
evaluating at a curve with `j = c` over the fraction field of `R` shows `p(c) = 0`.

For general `R`, the modular functions over `R` form the kernel of `f ⊗ R`, for a homomorphism
`f : ℤ[a₁, ⋯, a₆][Δ⁻¹] → ℤ[a₁, ⋯, a₆][Δ⁻¹][u, u⁻¹, r, s, t]` of torsion-free abelian groups. By the
case of the fields `ℤ/p`, the kernel of `f` commutes with reduction modulo every prime `p`. Hence it
commutes with every base change (`LinearMap.ker_baseChange_of_forall_isMaximal`).

## Main definitions

* `TauCeti.WeierstrassCurve.modularFunctions R`: the `R`-algebra of modular functions of level one.
* `TauCeti.WeierstrassCurve.polynomialEquivModularFunctions`: the isomorphism of `R[X]` with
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

namespace TauCeti.WeierstrassCurve

open _root_.WeierstrassCurve Universal TauCeti.WeierstrassChange ChangeRing

/-! ### Modular functions -/

variable (R : Type u) [CommRing R]

/-- The homomorphism `R[a₁, ⋯, a₆][Δ⁻¹] →ₐ[R] R[a₁, ⋯, a₆][Δ⁻¹][u, u⁻¹, r, s, t]` classifying the
curve `C • W`, for the universal elliptic curve `W` and the universal change of variables `C` of it.
It is the right unit of the Weierstrass Hopf algebroid with `Δ` inverted. -/
private def rightUnitOver : EllipticRingOver R →ₐ[R] ChangeRing (EllipticRingOver R) :=
  (universalChange (EllipticRingOver R) •
    (ellipticCurveOver R).map (algebraMap _ _)).specializeEllipticOver R

/-- The `R`-algebra of **modular functions of level one over `R`**: the functions on elliptic
Weierstrass equations over `R`-algebras which are invariant under changes of variables
(`mem_modularFunctions_iff`). It is defined by invariance under the universal change of
variables. -/
def modularFunctions : Subalgebra R (EllipticRingOver R) :=
  AlgHom.equalizer (rightUnitOver R) (IsScalarTower.toAlgHom R _ _)

private theorem mem_modularFunctions_iff_rightUnitOver_eq {x : EllipticRingOver R} :
    x ∈ modularFunctions R ↔ rightUnitOver R x = algebraMap _ _ x :=
  Iff.rfl

variable {R}

/-- The value of a modular function does not change under changes of variables. -/
theorem _root_.WeierstrassCurve.specializeEllipticOver_smul_of_mem {S : Type v} [CommRing S]
    [Algebra R S] (W : WeierstrassCurve S) [W.IsElliptic] (C : VariableChange S)
    {x : EllipticRingOver R} (hx : x ∈ modularFunctions R) :
    (C • W).specializeEllipticOver R x = W.specializeEllipticOver R x := by
  -- the homomorphism classifying the pair `(W, C)`
  let ψ : ChangeRing (EllipticRingOver R) →ₐ[R] S :=
    { ChangeRing.lift ((W.specializeEllipticOver R : EllipticRingOver R →+* S), C) with
      commutes' r := by
        rw [IsScalarTower.algebraMap_apply R (EllipticRingOver R)]
        exact (lift_algebraMap _ _).trans (AlgHom.commutes _ r) }
  have hψ : (ψ : ChangeRing (EllipticRingOver R) →+* S) =
      ChangeRing.lift ((W.specializeEllipticOver R : EllipticRingOver R →+* S), C) :=
    RingHom.ext fun _ ↦ rfl -- by definition of `ψ`
  have h : (universalChange (EllipticRingOver R) •
      (ellipticCurveOver R).map (algebraMap _ _)).map (ψ : ChangeRing (EllipticRingOver R) →+* S) =
        C • W := by
    rw [hψ, ← map_variableChange, map_lift, WeierstrassCurve.map_map, lift_comp_algebraMap,
      map_specializeEllipticOver]
  have h₁ : ψ (rightUnitOver R x) = (C • W).specializeEllipticOver R x := by
    rw [rightUnitOver, ← AlgHom.comp_apply, ← specializeEllipticOver_map]
    simp only [h]
  rw [← h₁, (mem_modularFunctions_iff_rightUnitOver_eq R).mp hx]
  exact lift_algebraMap _ x

/-- A function on elliptic Weierstrass equations is a modular function exactly when it is invariant
under all changes of variables, over all `R`-algebras in the universe of `R`. -/
theorem mem_modularFunctions_iff {x : EllipticRingOver R} : x ∈ modularFunctions R ↔
    ∀ (S : Type u) [CommRing S] [Algebra R S] (W : WeierstrassCurve S) [W.IsElliptic]
      (C : VariableChange S),
        (C • W).specializeEllipticOver R x = W.specializeEllipticOver R x := by
  refine ⟨fun hx S _ _ W _ C ↦ W.specializeEllipticOver_smul_of_mem C hx, fun h ↦ ?_⟩
  -- test on the universal change of variables of the universal curve
  have h₁ := specializeEllipticOver_map_ellipticCurveOver
    (IsScalarTower.toAlgHom R (EllipticRingOver R) (ChangeRing (EllipticRingOver R)))
  exact (mem_modularFunctions_iff_rightUnitOver_eq R).mpr
    ((h _ ((ellipticCurveOver R).map (algebraMap _ _)) (universalChange _)).trans
      (DFunLike.congr_fun h₁ x))

/-- Polynomials in the `j`-invariant are modular functions. -/
theorem aeval_j_mem_modularFunctions (p : R[X]) :
    aeval (ellipticCurveOver R).j p ∈ modularFunctions R :=
  mem_modularFunctions_iff.mpr fun S _ _ W _ C ↦ by simp

/-! ### Polynomials in the `j`-invariant -/

variable (R) in
/-- The `j`-invariant of the universal elliptic Weierstrass curve over `R` is algebraically
independent over `R`. -/
theorem _root_.WeierstrassCurve.Universal.aeval_ellipticCurveOver_j_injective : Function.Injective
    (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] EllipticRingOver R) := by
  obtain ⟨E, _, hE⟩ := exists_isElliptic_j_eq_algebraMap_X R
    (Localization.Away (X * (X - C 1728) : R[X]))
  have hq : (X * (X - C 1728) : R[X]).Monic := monic_X.mul (monic_X_sub_C _)
  refine .of_comp (f := E.specializeEllipticOver R) ?_
  convert IsLocalization.injective (Localization.Away (X * (X - C 1728) : R[X]))
    (Submonoid.powers_le.mpr hq.mem_nonZeroDivisors) using 1
  ext p
  rw [Function.comp_apply, specializeEllipticOver_aeval_j, hE, aeval_algebraMap_apply,
    aeval_X_left_apply]

/-! ### Modular functions over a domain -/

section Domain

variable [IsDomain R]

/-- Over a domain, a function `y` is a polynomial in `j` if `(j - c) y` is, for a constant `c`. -/
private theorem mem_range_of_sub_mul_mem_range (c : R) {y : EllipticRingOver R}
    (h : ((ellipticCurveOver R).j - algebraMap R _ c) * y ∈
      (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range) :
    y ∈ (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range := by
  classical
  obtain ⟨p, hp : aeval _ p = _⟩ := h
  -- evaluate at an elliptic curve with `j = c` over the fraction field
  have hc : p.IsRoot c := by
    let K := FractionRing R
    have h₀ : (ofJ (algebraMap R K c)).specializeEllipticOver R
        ((ellipticCurveOver R).j - algebraMap R _ c) = 0 := by
      rw [map_sub, specializeEllipticOver_j, ofJ_j, AlgHom.commutes, sub_self]
    have h := congrArg ((ofJ (algebraMap R K c)).specializeEllipticOver R) hp
    rw [map_mul, h₀, zero_mul, specializeEllipticOver_aeval_j, ofJ_j] at h
    simpa [aeval_algebraMap_apply] using h
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hc
  refine ⟨q, mul_left_cancel₀ (a := (ellipticCurveOver R).j - algebraMap R _ c) ?_ ?_⟩
  · have := (map_ne_zero_iff _ (aeval_ellipticCurveOver_j_injective R)).mpr (X_sub_C_ne_zero c)
    simpa using this
  · simpa using hp

/-- Over a domain, a modular function is a polynomial in `j` divided by a power of `j(j - 1728)`. -/
private theorem exists_aeval_j_pow_mul_eq {x : EllipticRingOver R}
    (hx : x ∈ modularFunctions R) : ∃ (n : ℕ) (p : R[X]),
      aeval (ellipticCurveOver R).j (X * (X - C 1728) : R[X]) ^ n * x =
        aeval (ellipticCurveOver R).j p := by
  have : Nontrivial (EllipticRingOver R) := (aeval_ellipticCurveOver_j_injective R).nontrivial
  have : IsDomain (EllipticRingOver R) := NoZeroDivisors.to_isDomain _
  obtain ⟨q, hqX⟩ : ∃ q : R[X], q = X * (X - C 1728) := ⟨_, rfl⟩
  have hq : q ≠ 0 := hqX ▸ (monic_X.mul (monic_X_sub_C _)).ne_zero
  have : IsLocalization.Away (X * (X - C 1728) : R[X]) (Localization.Away q) := hqX ▸ inferInstance
  obtain ⟨E, _, hE⟩ := exists_isElliptic_j_eq_algebraMap_X R (Localization.Away q)
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj q (E.specializeEllipticOver R x)
  refine ⟨n, p, hqX ▸ ?_⟩
  -- compare at the generic elliptic curve, over an algebraically closed field `K`
  let K := AlgebraicClosure (FractionRing (EllipticRingOver R))
  let φ : EllipticRingOver R →ₐ[R] K := IsScalarTower.toAlgHom R _ K
  have hφ : Function.Injective φ := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq _
      (FractionRing (EllipticRingOver R)), RingHom.coe_comp]
    exact (RingHom.injective _).comp (IsFractionRing.injective _ _)
  let W := (ellipticCurveOver R).map (φ : _ →+* K)
  have hW (y) : W.specializeEllipticOver R y = φ y := by
    rw [specializeEllipticOver_map_ellipticCurveOver]
  have hj (f : R[X]) : aeval W.j f = φ (aeval (ellipticCurveOver R).j f) := by
    rw [← hW, specializeEllipticOver_aeval_j]
  -- the curve `E` over `R[X][1/q]` specializes to a curve over `K` with the same `j`-invariant
  let τ : Localization.Away q →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := .powers q) (f := aeval W.j) (by
      rintro ⟨_, m, rfl⟩
      rw [map_pow, hj]
      exact (((map_ne_zero_iff _ hφ).mpr
        ((map_ne_zero_iff _ (aeval_ellipticCurveOver_j_injective R)).mpr hq)).isUnit).pow m)
  have hτ (f : R[X]) : τ (algebraMap _ _ f) = aeval W.j f := by simp [τ]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq (E.map (τ : _ →+* K)) W (by
    rw [map_j, hE]
    simpa using hτ X)
  have hτx : τ (E.specializeEllipticOver R x) = φ x := by
    rw [← AlgHom.comp_apply, ← specializeEllipticOver_map,
      ← specializeEllipticOver_smul_of_mem _ C hx, ← hW]
    simp only [hC]
  apply hφ
  rw [map_mul, map_pow, ← hj, ← hj, ← hτ, ← hτ, ← hp, map_mul, map_pow, hτx, mul_comm]

/-- Over a domain, a modular function is a polynomial in `j`. -/
private theorem mem_range_aeval_j_of_isDomain {x : EllipticRingOver R}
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

/-- As for `EllipticRing` (`Universal.instAlgebraIntEllipticRing`), the tensor products with the
localization `ChangeRing EllipticRing` in this file use the canonical `ℤ`-algebra structure
of a ring. -/
private local instance (priority := high) instAlgebraIntChangeRing :
    Algebra ℤ (ChangeRing EllipticRing) :=
  Ring.toIntAlgebra _

/-- The right unit `rightUnitOver` for the universal curve over `ℤ[a₁, ⋯, a₆][Δ⁻¹]`. -/
private def ellipticRightUnit : EllipticRing →+* ChangeRing EllipticRing :=
  (universalChange EllipticRing • ellipticCurve.map (algebraMap _ _)).specializeElliptic

/-- The defining property of `ellipticRightUnit`: composed with the homomorphism classifying a pair
`(W, C)`, it classifies `C • W`. -/
private theorem _root_.WeierstrassCurve.lift_comp_ellipticRightUnit {S : Type v} [CommRing S]
    (W : WeierstrassCurve S) [W.IsElliptic] (C : VariableChange S) :
    (lift (W.specializeElliptic, C)).comp ellipticRightUnit = (C • W).specializeElliptic := by
  have h : (universalChange EllipticRing • ellipticCurve.map (algebraMap _ _)).map
      (lift (W.specializeElliptic, C)) = C • W := by
    rw [← map_variableChange, map_lift, WeierstrassCurve.map_map, lift_comp_algebraMap,
      map_specializeElliptic]
  rw [ellipticRightUnit, ← specializeElliptic_map]
  simp only [h]

/-- The homomorphism of abelian groups `f(W) ↦ f(C • W) - f(W)`, for the universal elliptic curve
`W` and its universal change of variables `C`. The modular functions over `R` are the kernel of its
base change to `R` (`mem_ker_baseChange_coboundary_iff`). -/
private def coboundary : EllipticRing →ₗ[ℤ] ChangeRing EllipticRing :=
  ellipticRightUnit.toIntAlgHom.toLinearMap -
    (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom.toLinearMap

private theorem mem_ker_baseChange_coboundary_iff_map_eq {R : Type u} [CommRing R]
    {x : R ⊗[ℤ] EllipticRing} : x ∈ (coboundary.baseChange R).ker ↔
      Algebra.TensorProduct.map (.id R R) ellipticRightUnit.toIntAlgHom x =
        Algebra.TensorProduct.map (.id R R)
          (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom x := by
  rw [coboundary, LinearMap.baseChange_sub, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    ← AlgHom.coe_tensorProduct_map_id (S := R), ← AlgHom.coe_tensorProduct_map_id (S := R)]

/-- The modular functions over `R` are the kernel of `coboundary ⊗ R`. -/
private theorem mem_ker_baseChange_coboundary_iff {R : Type u} [CommRing R]
    {x : R ⊗[ℤ] EllipticRing} : x ∈ (coboundary.baseChange R).ker ↔
      tensorEllipticRingEquiv R x ∈ modularFunctions R := by
  rw [mem_ker_baseChange_coboundary_iff_map_eq, mem_modularFunctions_iff]
  refine ⟨fun hx S _ _ W _ C ↦ ?_, fun h ↦ ?_⟩
  · -- both values are images of the two sides of `hx` under the homomorphism classifying `(W, C)`
    let ψ : R ⊗[ℤ] ChangeRing EllipticRing →ₐ[R] S :=
      Algebra.TensorProduct.lift (Algebra.ofId R S)
        (lift (W.specializeElliptic, C)).toIntAlgHom fun _ _ ↦ .all _ _
    have h₁ : ψ.comp (Algebra.TensorProduct.map (.id R R) ellipticRightUnit.toIntAlgHom) =
        ((C • W).specializeEllipticOver R).comp (tensorEllipticRingEquiv R) := by
      ext f
      simpa [ψ, specializeEllipticOver_tensorEllipticRingEquiv_tmul, -tensorEllipticRingEquiv_tmul]
        using RingHom.congr_fun (lift_comp_ellipticRightUnit W C) f
    have h₂ : ψ.comp (Algebra.TensorProduct.map (.id R R)
        (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom) =
          (W.specializeEllipticOver R).comp (tensorEllipticRingEquiv R) := by
      ext f
      simp [ψ, specializeEllipticOver_tensorEllipticRingEquiv_tmul, -tensorEllipticRingEquiv_tmul]
    exact (DFunLike.congr_fun h₁ x).symm.trans ((congrArg ψ hx).trans (DFunLike.congr_fun h₂ x))
  · -- test on the universal change of variables of the universal curve, over `R ⊗ Γ`
    let k : ChangeRing EllipticRing →+* R ⊗[ℤ] ChangeRing EllipticRing :=
      (Algebra.TensorProduct.includeRight : _ →ₐ[ℤ] R ⊗[ℤ] ChangeRing EllipticRing).toRingHom
    have hk (z : ChangeRing EllipticRing) : k z = 1 ⊗ₜ z := by simp [k]
    let W := ellipticCurve.map (k.comp (algebraMap _ _))
    have hW : W.specializeElliptic = k.comp (algebraMap _ _) :=
      specializeElliptic_map_ellipticCurve _
    have h₁ : (((universalChange EllipticRing).map k • W).specializeEllipticOver R).comp
        (tensorEllipticRingEquiv R) =
          Algebra.TensorProduct.map (.id R R) ellipticRightUnit.toIntAlgHom := by
      ext f
      have hl : lift (W.specializeElliptic, (universalChange EllipticRing).map k) = k := by
        rw [hW, ← lift_symm_apply, Equiv.apply_symm_apply]
      simp [specializeEllipticOver_tensorEllipticRingEquiv_tmul, -tensorEllipticRingEquiv_tmul,
        ← lift_comp_ellipticRightUnit, hl, hk]
    have h₂ : (W.specializeEllipticOver R).comp (tensorEllipticRingEquiv R) =
        Algebra.TensorProduct.map (.id R R)
          (algebraMap EllipticRing (ChangeRing EllipticRing)).toIntAlgHom := by
      ext f
      simp [specializeEllipticOver_tensorEllipticRingEquiv_tmul, -tensorEllipticRingEquiv_tmul,
        hW, hk]
    rw [← h₁, ← h₂]
    exact h _ W _

/-- The isomorphism `tensorEllipticRingEquiv` is compatible with polynomials in `j`. -/
private theorem tensorEllipticRingEquiv_mem_range_iff {R : Type u} [CommRing R]
    {x : R ⊗[ℤ] EllipticRing} :
    tensorEllipticRingEquiv R x ∈ (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range ↔
      x ∈ (aeval (1 ⊗ₜ ellipticCurve.j) : R[X] →ₐ[R] R ⊗[ℤ] EllipticRing).range := by
  rw [AlgHom.mem_range, AlgHom.mem_range, ← tensorEllipticRingEquiv_one_tmul_j]
  exact exists_congr fun p ↦ by
    rw [aeval_algHom_apply (tensorEllipticRingEquiv R),
      (tensorEllipticRingEquiv R).injective.eq_iff]

private theorem j_pow_mem_ker_coboundary (n : ℕ) : ellipticCurve.j ^ n ∈ coboundary.ker := by
  have h : ellipticRightUnit ellipticCurve.j = algebraMap _ _ ellipticCurve.j := by
    simp only [ellipticRightUnit, ← map_j, map_specializeElliptic, variableChange_j]
  rw [coboundary, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp [h]

/-- The polynomials in `j` over `R` are `R`-linear combinations of modular functions over `ℤ`. -/
private theorem range_aeval_j_le (R : Type u) [CommRing R] :
    Subalgebra.toSubmodule (aeval (1 ⊗ₜ ellipticCurve.j) : R[X] →ₐ[R] R ⊗[ℤ] EllipticRing).range ≤
      coboundary.ker.baseChange R := by
  intro x hx
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hx
  rw [aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [Algebra.TensorProduct.tmul_pow, one_pow]
  exact Submodule.tmul_mem_baseChange_of_mem _ (j_pow_mem_ker_coboundary i)

/-- The `R`-linear combinations of modular functions over `ℤ` are polynomials in `j` over `R`. -/
private theorem ker_coboundary_baseChange_le (R : Type u) [CommRing R] :
    coboundary.ker.baseChange R ≤ Subalgebra.toSubmodule
      (aeval (1 ⊗ₜ ellipticCurve.j) : R[X] →ₐ[R] R ⊗[ℤ] EllipticRing).range := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  have hg' : (1 : ℤ) ⊗ₜ[ℤ] g ∈ (coboundary.baseChange ℤ).ker := by
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hg, tmul_zero]
  obtain ⟨p, hp : aeval _ p = _⟩ :=
    mem_range_aeval_j_of_isDomain (mem_ker_baseChange_coboundary_iff.mp hg')
  refine ⟨p.map (algebraMap ℤ R), ?_⟩
  have h := congrArg ((ellipticCurve.map (Algebra.TensorProduct.includeRight :
    _ →ₐ[ℤ] R ⊗[ℤ] EllipticRing).toRingHom).specializeEllipticOver ℤ) hp
  rw [specializeEllipticOver_aeval_j, specializeEllipticOver_tensorEllipticRingEquiv_tmul, one_smul,
    specializeElliptic_map_ellipticCurve, map_j] at h
  exact (aeval_map_algebraMap R _ p).trans h

end Cokernel

/-- **The modular functions of level one over any commutative ring `R` are the polynomials in the
`j`-invariant.** Together with `Universal.aeval_ellipticCurveOver_j_injective`, this says that
`R[X]` is the ring of functions on elliptic Weierstrass equations over `R`-algebras which are
invariant under changes of variables. -/
theorem modularFunctions_eq_range_aeval_j (R : Type u) [CommRing R] :
    modularFunctions R = (aeval (ellipticCurveOver R).j : R[X] →ₐ[R] _).range := by
  have : CharZero EllipticRing := charZero_of_injective_algebraMap algebraMap_ellipticRing_injective
  refine le_antisymm (fun x hx ↦ ?_) (by rintro _ ⟨p, rfl⟩; exact aeval_j_mem_modularFunctions p)
  obtain ⟨x, rfl⟩ := (tensorEllipticRingEquiv R).surjective x
  refine tensorEllipticRingEquiv_mem_range_iff.mpr (ker_coboundary_baseChange_le R ?_)
  rw [← LinearMap.ker_baseChange_of_forall_isMaximal coboundary (fun p hp y hy ↦ ?_) R]
  · exact mem_ker_baseChange_coboundary_iff.mpr hx
  · exact range_aeval_j_le _ (tensorEllipticRingEquiv_mem_range_iff.mp
      (mem_range_aeval_j_of_isDomain (mem_ker_baseChange_coboundary_iff.mp hy)))

/-- The isomorphism of `R[X]` with the ring of modular functions of level one over `R`, sending `X`
to the `j`-invariant. -/
def polynomialEquivModularFunctions (R : Type u) [CommRing R] : R[X] ≃ₐ[R] modularFunctions R :=
  (AlgEquiv.ofInjective _ (aeval_ellipticCurveOver_j_injective R)).trans
    (Subalgebra.equivOfEq _ _ (modularFunctions_eq_range_aeval_j R).symm)

@[simp]
theorem coe_polynomialEquivModularFunctions_apply (p : R[X]) :
    (polynomialEquivModularFunctions R p : EllipticRingOver R) =
      aeval (ellipticCurveOver R).j p :=
  (rfl)

/-- The inverse of `polynomialEquivModularFunctions` expresses a modular function as a polynomial in
the `j`-invariant. -/
@[simp]
theorem aeval_j_polynomialEquivModularFunctions_symm (x : modularFunctions R) :
    aeval (ellipticCurveOver R).j ((polynomialEquivModularFunctions R).symm x) =
      (x : EllipticRingOver R) := by
  rw [← coe_polynomialEquivModularFunctions_apply, AlgEquiv.apply_symm_apply]

/-- **Weakly holomorphic modular forms of weight `0` are the integral polynomials in the
`j`-invariant.** -/
theorem _root_.WeierstrassCurve.isWeaklyHolomorphicModularForm_weight_zero_iff_exists_eval₂_j
    {f : EllipticRing} :
    IsWeaklyHolomorphicModularForm 0 f ↔
      ∃ p : ℤ[X], p.eval₂ (Int.castRingHom EllipticRing) ellipticCurve.j = f := by
  let i := (Algebra.TensorProduct.lid ℤ EllipticRing).symm
  have hi (x : EllipticRing) : i x = 1 ⊗ₜ x := by simp [i]
  have hf : IsWeaklyHolomorphicModularForm 0 f ↔
      tensorEllipticRingEquiv ℤ (i f) ∈ modularFunctions ℤ := by
    simp only [mem_modularFunctions_iff, isWeaklyHolomorphicModularForm_def, hi,
      specializeEllipticOver_tensorEllipticRingEquiv_tmul, Algebra.smul_def, map_one, one_mul,
      zpow_zero, Units.val_one]
    exact ⟨fun h S _ _ ↦ h S, fun h S _ ↦ h S⟩
  rw [hf, modularFunctions_eq_range_aeval_j, tensorEllipticRingEquiv_mem_range_iff,
    AlgHom.mem_range, ← hi]
  exact exists_congr fun p ↦ by
    rw [aeval_algHom_apply i, i.injective.eq_iff, aeval_def, algebraMap_int_eq]

end TauCeti.WeierstrassCurve
