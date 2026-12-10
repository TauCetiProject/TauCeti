/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation
public import TauCeti.RingTheory.KoszulComplex.ExteriorAlgebra

/-!
# Kähler differentials of a Laurent ring and the twisted de Rham complex of a torus

The variables `x_i` of the Laurent ring `L = R[x_i^{±1} : i ∈ K]`, the coordinate ring of the split
torus `T = G_m^K`, are units, so they have logarithmic differentials
`dlog x_i = x_i⁻¹ dx_i ∈ Ω[L⁄R]` (`TauCeti.LaurentRing.dlog`). A derivation `δ` of `L` is
determined by its values on the variables: on a monomial it is
`δ(x^m) = x^m ∑_i m_i x_i⁻¹ δ(x_i)` (`TauCeti.LaurentRing.derivation_single`), because
`m ↦ x^{-m} δ(x^m)` is additive in the exponent. For the universal derivation this says
`d(x^m) = x^m ∑_i m_i dlog x_i`, and the module of Kähler differentials `Ω[L⁄R]` is free on the
`dlog x_i` (`TauCeti.LaurentRing.dlogBasis`), the coordinates of `d f` being the Euler derivatives
`θ_i f = x_i ∂f/∂x_i`: `d f = ∑_i θ_i(f) dlog x_i`
(`TauCeti.LaurentRing.D_eq_sum_eulerDerivation_smul_dlog`). This is the polynomial-ring statement
`KaehlerDifferential.mvPolynomialBasis` with `dx_i` replaced by `dlog x_i`.

Consequently, for finitely many variables, the exterior algebra of `Ω[L⁄R]` over `L`, the
algebraic differential forms on `T`, has the basis
`dlog x_J = dlog x_{j₁} ∧ ⋯ ∧ dlog x_{j_q}` (`j₁ < ⋯ < j_q`), and the forms of degree `q` are the
families `ω : Finset K → L` supported on index sets of cardinality `q`
(`Module.Basis.sum_smul_exteriorAlgebra_mem_exteriorPower_iff`). In this basis the Koszul
differential of the twisted Euler operators `θ_i + θ_i(φ)`, by which the twisted de Rham complex
is represented in `TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation`, is
`f dlog x_J ↦ (d f + f d φ) ∧ dlog x_J`
(`TauCeti.LaurentRing.sum_koszulCochainDifferential_twistedEuler_smul_dlog`). The forms `dlog x_J`
are closed, so this is the differential `d + dφ ∧` of the algebraic de Rham complex
`(Ω^•(T), d + dφ ∧)` of the exponential connection `E^φ`: the Koszul complex of the twisted Euler
operators is that complex, written in the basis `dlog x_J`, and its cohomology is the twisted de
Rham cohomology `H^•_dR(T, E^φ)`.

## Main definitions

* `TauCeti.LaurentRing.dlog i`: the logarithmic differential `dlog x_i = x_i⁻¹ dx_i`.
* `TauCeti.LaurentRing.dlogBasis R K`: the basis `(dlog x_i)_i` of `Ω[L⁄R]`.

## Main results

* `TauCeti.LaurentRing.derivation_single`: a derivation on a monomial `x^m`.
* `TauCeti.LaurentRing.derivation_ext`: derivations of a Laurent ring agreeing on the variables
  are equal.
* `TauCeti.LaurentRing.dlogBasis_repr_D`: the coordinates of `d f` in the basis `dlog x_i` are
  the Euler derivatives `θ_i f`.
* `TauCeti.LaurentRing.D_eq_sum_eulerDerivation_smul_dlog`: `d f = ∑_i θ_i(f) dlog x_i`.
* `TauCeti.LaurentRing.sum_koszulCochainDifferential_twistedEuler_smul_dlog`: in the basis
  `dlog x_J`, the Koszul differential of the twisted Euler operators is `d + dφ ∧`.

## References

* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997),
  for the twisted de Rham complex of a torus in the basis `dlog x_J`.
* J.-D. Yu, *Irregular Hodge filtration on twisted de Rham cohomology*, Manuscripta Math. 144
  (2014), §4.
-/

public section

open AddMonoidAlgebra KaehlerDifferential

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### Derivations of a Laurent ring -/

section Derivation

variable [CommSemiring R] {M : Type*} [AddCommGroup M] [Module (LaurentRing R K) M] [Module R M]
  [IsScalarTower R (LaurentRing R K) M]

/-- The logarithmic derivative `m ↦ x^{-m} δ(x^m)` of the monomials along a derivation `δ`, an
additive map on the exponents. -/
private noncomputable def logDerivMonomial (δ : Derivation R (LaurentRing R K) M) :
    (K →₀ ℤ) →+ M where
  toFun m := (single (-m) 1 : LaurentRing R K) • δ (single m 1)
  map_zero' := by
    rw [← one_def, Derivation.map_one_eq_zero, smul_zero]
  map_add' m m' := by
    have h : (single (m + m') 1 : LaurentRing R K) = single m 1 * single m' 1 := by
      rw [single_mul_single, one_mul]
    have h₁ : -(m + m') + m = -m' := by abel
    have h₂ : -(m + m') + m' = -m := by abel
    rw [h, Derivation.leibniz, smul_add, smul_smul, smul_smul, single_mul_single,
      single_mul_single, one_mul, h₁, h₂, add_comm]

omit [IsScalarTower R (LaurentRing R K) M] in
private theorem logDerivMonomial_eq_sum (δ : Derivation R (LaurentRing R K) M) (m : K →₀ ℤ) :
    logDerivMonomial δ m =
      m.sum fun i k ↦ k • ((((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) • δ (X i)) := by
  -- Both sides are additive in `m`, so it suffices to compare them on the basis vectors.
  let G : (K →₀ ℤ) →+ M := Finsupp.liftAddHom fun i ↦
    zmultiplesHom M ((((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) • δ (X i))
  have hG : logDerivMonomial δ = G := by
    refine Finsupp.addHom_ext' fun i ↦ AddMonoidHom.ext_int ?_
    simp [G, logDerivMonomial, X_def, Finsupp.single_neg]
  rw [hG, Finsupp.liftAddHom_apply]
  exact Finsupp.sum_congr fun i _ ↦ zmultiplesHom_apply _ _ _

/-- **A derivation on a monomial.** For a derivation `δ` of the Laurent ring,
`δ(r x^m) = r x^m ∑_i m_i x_i⁻¹ δ(x_i)`. -/
theorem derivation_single (δ : Derivation R (LaurentRing R K) M) (m : K →₀ ℤ) (r : R) :
    δ (single m r) =
      single m r • m.sum fun i k ↦
        k • ((((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) • δ (X i)) := by
  have h : (single m r : LaurentRing R K) = r • single m 1 := by rw [smul_single', mul_one]
  have h₁ : (single m 1 : LaurentRing R K) * single (-m) 1 = 1 := by
    rw [single_mul_single, add_neg_cancel, one_mul, one_def]
  rw [← logDerivMonomial_eq_sum, h, δ.map_smul, smul_assoc]
  congr 1
  rw [logDerivMonomial, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_smul, h₁, one_smul]

/-- **Derivations of a Laurent ring are determined by their values on the variables.** -/
@[ext]
theorem derivation_ext {δ₁ δ₂ : Derivation R (LaurentRing R K) M}
    (h : ∀ i, δ₁ (X i) = δ₂ (X i)) : δ₁ = δ₂ := by
  refine Derivation.ext fun f ↦ ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single m r => simp [derivation_single, h]

end Derivation

/-! ### The basis of logarithmic differentials -/

variable [CommRing R]

/-- The **logarithmic differential** `dlog x_i = x_i⁻¹ dx_i` of the variable `x_i`, a Kähler
differential of the Laurent ring. The `dlog x_i` form a basis of the Kähler differentials
(`TauCeti.LaurentRing.dlogBasis`). -/
noncomputable def dlog (i : K) : Ω[LaurentRing R K⁄R] :=
  (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) • D R (LaurentRing R K) (X i)

/-- `x_i dlog x_i = dx_i`. -/
@[simp]
theorem X_smul_dlog (i : K) : (X i : LaurentRing R K) • (dlog i : Ω[LaurentRing R K⁄R]) =
    D R (LaurentRing R K) (X i) := by
  rw [dlog, smul_smul, ← val_unitX, Units.mul_inv, one_smul]

/-- **The differential of a monomial**: `d(r x^m) = r x^m ∑_i m_i dlog x_i`. -/
theorem D_single (m : K →₀ ℤ) (r : R) :
    D R (LaurentRing R K) (single m r) = single m r • m.sum fun i k ↦ k • dlog i :=
  derivation_single _ m r

/-- The Euler derivations together, as one derivation with values in the families of Laurent
polynomials: the coordinates of `d f` in the basis `dlog x_i`. -/
private noncomputable def eulerDerivationPi :
    Derivation R (LaurentRing R K) (K → LaurentRing R K) where
  toLinearMap := LinearMap.pi fun i ↦ (eulerDerivation i).toLinearMap
  map_one_eq_zero' := funext fun i ↦ (eulerDerivation i).map_one_eq_zero
  leibniz' f g := funext fun i ↦ by simp [Derivation.leibniz]

private theorem eulerDerivationPi_apply (f : LaurentRing R K) (i : K) :
    eulerDerivationPi f i = eulerDerivation i f :=
  rfl

private theorem liftKaehlerDifferential_eulerDerivationPi_dlog [DecidableEq K] (i : K) :
    (eulerDerivationPi (R := R) (K := K)).liftKaehlerDifferential (dlog i) = Pi.single i 1 := by
  refine funext fun j ↦ ?_
  rw [dlog, map_smul, Derivation.liftKaehlerDifferential_comp_D, Pi.smul_apply,
    eulerDerivationPi_apply]
  rcases eq_or_ne j i with rfl | hji
  · rw [eulerDerivation_X_self, Pi.single_eq_same, smul_eq_mul, ← val_unitX, Units.inv_mul]
  · rw [eulerDerivation_X_of_ne hji, Pi.single_eq_of_ne hji, smul_zero]

private theorem linearIndependent_dlog :
    LinearIndependent (LaurentRing R K) (dlog : K → Ω[LaurentRing R K⁄R]) := by
  classical
  refine LinearIndependent.of_comp (eulerDerivationPi (R := R)).liftKaehlerDifferential ?_
  convert Pi.linearIndependent_single_one K (LaurentRing R K) using 1
  exact funext fun i ↦ liftKaehlerDifferential_eulerDerivationPi_dlog i

private theorem top_le_span_range_dlog :
    ⊤ ≤ Submodule.span (LaurentRing R K) (Set.range (dlog : K → Ω[LaurentRing R K⁄R])) := by
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single m r =>
    rw [D_single]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ ↦ zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _)

variable (R K) in
/-- **The Kähler differentials of a Laurent ring are free on the logarithmic differentials**:
`(dlog x_i)_i` is a basis of `Ω[L⁄R]` over `L = R[x_i^{±1} : i ∈ K]`. -/
noncomputable def dlogBasis : Module.Basis K (LaurentRing R K) Ω[LaurentRing R K⁄R] :=
  .mk linearIndependent_dlog top_le_span_range_dlog

@[simp]
theorem dlogBasis_apply (i : K) : dlogBasis R K i = dlog i :=
  Module.Basis.mk_apply _ _ _

/-- **The coordinates of `d f` in the basis `dlog x_i` are the Euler derivatives** `θ_i f`. -/
@[simp]
theorem dlogBasis_repr_D (f : LaurentRing R K) (i : K) :
    (dlogBasis R K).repr (D R (LaurentRing R K) f) i = eulerDerivation i f := by
  classical
  have h : (Finsupp.lcoeFun ∘ₗ ((dlogBasis R K).repr : Ω[LaurentRing R K⁄R] →ₗ[_] _)) =
      (eulerDerivationPi (R := R) (K := K)).liftKaehlerDifferential := by
    refine (dlogBasis R K).ext fun j ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, dlogBasis_apply,
      liftKaehlerDifferential_eulerDerivationPi_dlog, Finsupp.lcoeFun_apply,
      Finsupp.single_eq_pi_single]
  have := congr($h (D R (LaurentRing R K) f) i)
  rwa [Derivation.liftKaehlerDifferential_comp_D, eulerDerivationPi_apply] at this

/-- **The differential of a Laurent polynomial in the basis `dlog x_i`**:
`d f = ∑_i θ_i(f) dlog x_i`, where `θ_i = x_i ∂/∂x_i` is the Euler derivation. -/
theorem D_eq_sum_eulerDerivation_smul_dlog [Fintype K] (f : LaurentRing R K) :
    D R (LaurentRing R K) f = ∑ i, eulerDerivation i f • dlog i := by
  conv_lhs => rw [← (dlogBasis R K).sum_repr (D R (LaurentRing R K) f)]
  simp

/-! ### The twisted de Rham complex of the torus -/

/-- **The Koszul complex of the twisted Euler operators is the twisted de Rham complex.** Write
the differential forms on the torus in the basis `dlog x_J` of the exterior algebra of
`Ω[L⁄R]`. The Koszul differential of the twisted Euler operators `θ_i + θ_i(φ)` sends the form
`∑_J ω_J dlog x_J` to `∑_J (d ω_J + ω_J dφ) ∧ dlog x_J`: since the `dlog x_J` are closed, this is
the differential `d + dφ ∧` of the algebraic de Rham complex of the exponential connection
`E^φ`. -/
theorem sum_koszulCochainDifferential_twistedEuler_smul_dlog [Fintype K] [LinearOrder K]
    (φ : LaurentRing R K) (ω : Finset K → LaurentRing R K) :
    ∑ J, koszulCochainDifferential (twistedEuler φ) ω J • (dlogBasis R K).ExteriorAlgebra J =
      ∑ J, ExteriorAlgebra.ι (LaurentRing R K)
          (D R (LaurentRing R K) (ω J) + ω J • D R (LaurentRing R K) φ) *
        (dlogBasis R K).ExteriorAlgebra J := by
  rw [Module.Basis.sum_koszulCochainDifferential_smul_exteriorAlgebra]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [twistedEuler_apply, dlogBasis_apply, D_eq_sum_eulerDerivation_smul_dlog, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm (ω J)]

end TauCeti.LaurentRing
