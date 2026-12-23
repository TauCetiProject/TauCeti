/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
import TauCeti.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Coordinates for a chosen bijective principal map

The principal map is a strong, explicit input on the chosen function space. Its
coefficients are those of the meromorphic gauges in the chosen cusp
basis; no assertion of its existence for an arbitrary representation is made.
Natural index `n` here denotes the nonpositive Laurent exponent `-n`, including
the constant term. The cusp exponents may be nonreal.

The coefficient-zero preimages give the normalized sections used in the
polynomial reconstruction. Equality obtained through the chosen map is equality
in the original function subspace.

For a subspace `W` closed under multiplication by `j`, the normalized sections times powers of
`j` reconstruct every element of `W` from a finitely supported vector polynomial
(`TauCeti.VectorValuedModularForm.PrincipalCoordinates.polynomialReconstructionEquiv`), and the
inverse is the leading-cancellation algorithm `reconstructionData`. On polynomial modules this is
an isomorphism of `ℂ[X]`-modules with `X` acting on `W` by multiplication by `j`
(`TauCeti.VectorValuedModularForm.PrincipalCoordinates.polynomialModuleReconstruction`).
The complex basis `TauCeti.VectorValuedModularForm.PrincipalCoordinates.reconstructionBasis`
consists of the sections `jⁿ · basisSection i`; its coordinates are the coefficients of the
inverse reconstruction, and its degree-zero vectors are the normalized sections `basisSection`.

## References

* Terry Gannon, The theory of vector-valued modular forms for the modular group,
  arXiv:1310.4458v1, Theorem 3.3(a) for free-module reconstruction, with the principal map
  from §3.2, equation (23), treated here as a chosen input.
-/

public noncomputable section

open scoped UpperHalfPlane MatrixGroups Manifold
open ModularForm Polynomial

namespace TauCeti.VectorValuedModularForm

variable {d : ℕ}

/-- A chosen bijective principal map, bound to native Laurent coefficients of
the meromorphic gauged functions. The subspace and its cusp data are supplied. -/
structure PrincipalCoordinates (W : Submodule ℂ (ℍ → Fin d → ℂ))
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ) where
  /-- The chosen complex-linear equivalence to finitely supported principal data. -/
  equiv : W ≃ₗ[ℂ] (ℕ →₀ (Fin d → ℂ))
  meromorphic : ∀ (F : W) (i : Fin d),
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (gaugedComponent B exponents F i)) 0
  coeff_eq : ∀ (F : W) (n : ℕ) (i : Fin d),
    equiv F n i =
      (UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents F i)).coeff (-(n : ℤ))

namespace PrincipalCoordinates

variable {W : Submodule ℂ (ℍ → Fin d → ℂ)}
    {B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)} {exponents : Fin d → ℂ}

/-- The unique actual section with the specified coefficient at zero and no
negative Laurent coefficients. -/
def constantSection (P : PrincipalCoordinates W B exponents) (v : Fin d → ℂ) : W :=
  P.equiv.symm (Finsupp.single 0 v)

/-- The coefficient-zero preimage construction is complex linear. -/
def constantSectionLinearMap (P : PrincipalCoordinates W B exponents) : (Fin d → ℂ) →ₗ[ℂ] W :=
  P.equiv.symm.toLinearMap.comp (Finsupp.lsingle 0)

/-- The linear normalized-section construction agrees with `constantSection`. -/
@[simp]
theorem constantSectionLinearMap_apply (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) : P.constantSectionLinearMap v = P.constantSection v := by
  simp [constantSectionLinearMap, constantSection]

/-- The chosen principal map reads back the complete principal datum. -/
@[simp]
theorem equiv_constantSection (P : PrincipalCoordinates W B exponents) (v : Fin d → ℂ) :
    P.equiv (P.constantSection v) = Finsupp.single 0 v :=
  P.equiv.apply_symm_apply _

/-- Native Laurent coefficients of a normalized section at all nonpositive indices. -/
theorem constantSection_coeff (P : PrincipalCoordinates W B exponents) (v : Fin d → ℂ)
    (n : ℕ) (i : Fin d) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (P.constantSection v) i)).coeff (-(n : ℤ)) =
        if n = 0 then v i else 0 := by
  rw [← P.coeff_eq, P.equiv_constantSection]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

/-- The normalized sections, one for each coordinate of the original value space. -/
def basisSection (P : PrincipalCoordinates W B exponents) (i : Fin d) : W :=
  P.constantSection (Pi.single i 1)

/-- The complete nonpositive principal coefficients of a normalized basis section. -/
theorem basisSection_coeff (P : PrincipalCoordinates W B exponents) (i j : Fin d) (n : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (P.basisSection i) j)).coeff (-(n : ℤ)) =
        if n = 0 then if j = i then 1 else 0 else 0 := by
  rw [basisSection, P.constantSection_coeff]
  by_cases hn : n = 0
  · simp [hn, Pi.single_apply]
  · simp [hn]

/-- The normalized gauge matrix has identity coefficient at exponent zero. -/
theorem basisSection_coeff_zero (P : PrincipalCoordinates W B exponents) :
    (fun i j : Fin d ↦ (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (P.basisSection j) i)).coeff 0) =
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  simpa [Matrix.one_apply] using P.basisSection_coeff j i 0

/-- The normalized sections have analytic gauged cusp germs: all of their
negative native Laurent coefficients vanish. -/
theorem constantSection_analyticAt (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) :
    AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      (gaugedComponent B exponents (P.constantSection v) i)) 0 := by
  apply (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
    (P.meromorphic (P.constantSection v) i)).2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  have hn' : n < (0 : ℤ) := WithTop.coe_lt_coe.mp hn
  have heq : -(Int.toNat (-n) : ℤ) = n := by omega
  have hne : Int.toNat (-n) ≠ 0 := by omega
  rw [← heq, P.constantSection_coeff]
  simp [hne]

/-- For a periodic gauge, the normalized section tends to the prescribed value at the cusp. -/
theorem constantSection_tendsto (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d)
    (hper : Function.Periodic
      (gaugedComponent B exponents (P.constantSection v) i ∘ _root_.UpperHalfPlane.ofComplex) 1) :
    Filter.Tendsto (gaugedComponent B exponents (P.constantSection v) i)
      _root_.UpperHalfPlane.atImInfty (nhds (v i)) := by
  have hm := P.meromorphic (P.constantSection v) i
  have h0 := (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
    hm).1 (P.constantSection_analyticAt v i)
  have hc := P.constantSection_coeff v 0 i
  simp only [Nat.cast_zero, neg_zero, ↓reduceIte] at hc
  have ht := UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero (by norm_num) hper hm h0
  rw [hc] at ht
  exact ht

/-- Native Laurent expansion commutes with multiplication by the actual modular
invariant, after applying the fixed cusp basis and exponent gauge. -/
theorem laurentQExpansion_j_mul (F : ℍ → Fin d → ℂ) (i : Fin d)
    (hf : MeromorphicAt (_root_.UpperHalfPlane.cuspFunction 1
      (gaugedComponent B exponents F i)) 0) :
    UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (fun τ ↦ TauCeti.ModularForm.j τ • F τ) i) =
        UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j *
          UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents F i) := by
  rw [gaugedComponent_mul, UpperHalfPlane.laurentQExpansion_mul
    TauCeti.ModularForm.meromorphicAt_cuspFunction_j hf]

/-- The Laurent series of a normalized gauge multiplied by `jᴺ` is the power series product
of the expansion of `q·j` to power `N` and the gauge expansion, shifted by `-N`. -/
theorem constantSection_j_pow_laurent (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) :
    UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N • (P.constantSection v : ℍ → Fin d → ℂ) τ) i) =
      HahnSeries.single (-(N : ℤ)) 1 *
        (((_root_.UpperHalfPlane.qExpansion 1
          (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ) :
            LaurentSeries ℂ) ^ N) *
          (_root_.UpperHalfPlane.qExpansion 1
            (gaugedComponent B exponents (P.constantSection v) i) : LaurentSeries ℂ)) := by
  rw [gaugedComponent_mul]
  -- Display the product Laurent expansion before using its coefficient formula.
  change UpperHalfPlane.laurentQExpansion 1
      (TauCeti.ModularForm.j ^ N *
        gaugedComponent B exponents (P.constantSection v) i) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j N)
      (P.meromorphic (P.constantSection v) i),
    UpperHalfPlane.laurentQExpansion_pow
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j,
    UpperHalfPlane.laurentQExpansion_of_analyticAt (P.constantSection_analyticAt v i),
    TauCeti.ModularForm.laurentQExpansion_j]
  simp [mul_pow, HahnSeries.single_pow, mul_assoc]

/-- Every coefficient of the actual gauged `jᴺ` section is a finite power-series
convolution after the explicit pole shift. -/
theorem constantSection_j_pow_coeff (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N •
          (P.constantSection v : ℍ → Fin d → ℂ) τ) i)).coeff m =
      if m + N < 0 then 0 else
        ((_root_.UpperHalfPlane.qExpansion 1
          (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ) ^ N) *
            _root_.UpperHalfPlane.qExpansion 1
              (gaugedComponent B exponents (P.constantSection v) i)).coeff (m + N).natAbs := by
  rw [P.constantSection_j_pow_laurent v i N]
  simp [HahnSeries.coeff_single_mul, ← map_pow, ← map_mul,
    PowerSeries.coeff_coe, sub_eq_add_neg]

/-- The shifted section has no coefficient below its explicit pole bound. -/
theorem constantSection_j_pow_coeff_of_lt (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) (m : ℤ) (hm : m < -(N : ℤ)) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N •
          (P.constantSection v : ℍ → Fin d → ℂ) τ) i)).coeff m = 0 := by
  rw [P.constantSection_j_pow_coeff v i N m]
  simp [show m + N < 0 by omega]

/-- The leading Laurent coefficient of `jᴺ` times a normalized section is the
original coordinate vector, because `qj` has constant coefficient one. -/
theorem constantSection_j_pow_leading (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N • (P.constantSection v : ℍ → Fin d → ℂ) τ) i)).coeff
        (-(N : ℤ)) = v i := by
  rw [P.constantSection_j_pow_coeff]
  have h0 : (_root_.UpperHalfPlane.qExpansion 1
      (gaugedComponent B exponents (P.constantSection v) i)).coeff 0 = v i := by
    have hc := P.constantSection_coeff v 0 i
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt (P.constantSection_analyticAt v i)] at hc
    simpa only [PowerSeries.coeff_coe, Nat.cast_zero, neg_zero, Int.natAbs_zero,
      lt_self_iff_false, ↓reduceIte] using hc
  simp only [neg_add_cancel, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
  have hj : PowerSeries.constantCoeff (_root_.UpperHalfPlane.qExpansion 1
      (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ)) = 1 :=
    by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
  rw [hj, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  simp

/-- The actual `jᴺ` section as a linear construction inside the original space. -/
def jPowSection (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) : (Fin d → ℂ) →ₗ[ℂ] W :=
  (jLinearMap W hJ ^ N).comp P.constantSectionLinearMap

/-- A successor power section is multiplication by the actual modular invariant. -/
theorem jPowSection_succ (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) :
    P.jPowSection hJ (N + 1) v = (jLinearMap W hJ) (P.jPowSection hJ N v) := by
  simp only [jPowSection, LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]

/-- The zeroth power section is the normalized section. -/
@[simp]
theorem jPowSection_zero_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (v : Fin d → ℂ) : P.jPowSection hJ 0 v = P.constantSection v := by
  simp [jPowSection]

/-- The power section is pointwise the actual power of `j`. -/
theorem jPowSection_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) :
    (P.jPowSection hJ N v : ℍ → Fin d → ℂ) =
      fun τ ↦ TauCeti.ModularForm.j τ ^ N • (P.constantSection v : ℍ → Fin d → ℂ) τ := by
  induction N with
  | zero => simp
  | succ N ih =>
    ext τ i
    rw [P.jPowSection_succ, jLinearMap_apply, ih]
    simp only [pow_succ, Pi.smul_apply, smul_eq_mul]
    ring

/-- Every power section has exactly its chosen leading principal vector. -/
theorem equiv_jPowSection_self (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) : P.equiv (P.jPowSection hJ N v) N = v := by
  ext i
  rw [P.coeff_eq, P.jPowSection_apply]
  exact P.constantSection_j_pow_leading v i N

/-- No coefficient above the pole bound appears in a power section. -/
theorem equiv_jPowSection_of_lt (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N n : ℕ) (hn : N < n) (v : Fin d → ℂ) :
    P.equiv (P.jPowSection hJ N v) n = 0 := by
  ext i
  rw [P.coeff_eq, P.jPowSection_apply]
  exact P.constantSection_j_pow_coeff_of_lt v i N (-(n : ℤ)) (by omega)

/-- Evaluation of finitely supported vector polynomial coefficients in the
normalized actual sections. No bound on the polynomial is assumed here. -/
def polynomialReconstruction (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    (ℕ →₀ (Fin d → ℂ)) →ₗ[ℂ] W := Finsupp.lsum ℂ (P.jPowSection hJ)

/-- A single polynomial coefficient is the corresponding actual power section. -/
@[simp]
theorem polynomialReconstruction_single (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) :
    P.polynomialReconstruction hJ (Finsupp.single N v) = P.jPowSection hJ N v :=
  Finsupp.lsum_single ℂ (P.jPowSection hJ) N v

/-- Polynomial reconstruction is the finite sum of the power sections of the coefficients. -/
theorem polynomialReconstruction_eq_sum (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) :
    P.polynomialReconstruction hJ p = p.sum fun n v ↦ P.jPowSection hJ n v :=
  Finsupp.lsum_apply ℂ (P.jPowSection hJ) p

/-- Each principal coefficient of a reconstruction is the sum of the corresponding principal
coefficients of the power sections of the polynomial's coefficients. -/
theorem equiv_polynomialReconstruction_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (n : ℕ) :
    P.equiv (P.polynomialReconstruction hJ p) n =
      ∑ m ∈ p.support, P.equiv (P.jPowSection hJ m (p m)) n := by
  rw [polynomialReconstruction_eq_sum, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]

/-- The leading principal vector of a bounded polynomial is its top coefficient.
All lower power sections vanish at that principal index. -/
theorem equiv_polynomialReconstruction_top (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (N : ℕ) (hp : ∀ n, N < n → p n = 0) :
    P.equiv (P.polynomialReconstruction hJ p) N = p N := by
  rw [P.equiv_polynomialReconstruction_apply, Finset.sum_eq_single N]
  · exact P.equiv_jPowSection_self hJ N (p N)
  · intro n _ hne
    by_cases hlt : n < N
    · exact P.equiv_jPowSection_of_lt hJ n N hlt (p n)
    · simp [hp n (by omega)]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

/-- A bounded vector polynomial evaluates to a function with the same pole bound. -/
theorem polynomialReconstruction_bounded (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (N : ℕ) (hp : ∀ n, N < n → p n = 0)
    (n : ℕ) (hn : N < n) : P.equiv (P.polynomialReconstruction hJ p) n = 0 := by
  rw [P.equiv_polynomialReconstruction_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hle : m ≤ N
  · exact P.equiv_jPowSection_of_lt hJ m n (by omega) (p m)
  · simp [hp m (by omega)]

/-- The explicit leading-cancellation algorithm has `N + 1` stages. At every
stage it subtracts the actual `jᴺ` section carrying the highest principal vector. -/
def reconstructionData (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    ℕ → W → ℕ →₀ (Fin d → ℂ)
  | 0, F => Finsupp.single 0 (P.equiv F 0)
  | N + 1, F =>
      P.reconstructionData hJ N (F - P.jPowSection hJ (N + 1) (P.equiv F (N + 1))) +
        Finsupp.single (N + 1) (P.equiv F (N + 1))

/-- A cancellation step decreases the actual native principal bound by one. -/
theorem equiv_sub_jPowSection_eq_zero (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N + 1 < n → P.equiv F n = 0)
    (n : ℕ) (hn : N < n) :
    P.equiv (F - P.jPowSection hJ (N + 1) (P.equiv F (N + 1))) n = 0 := by
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
  by_cases heq : n = N + 1
  · subst n
    rw [P.equiv_jPowSection_self, sub_self]
  · rw [hF n (by omega), P.equiv_jPowSection_of_lt hJ (N + 1) n (by omega), sub_self]

/-- The algorithm returns a vector polynomial with the claimed degree bound. -/
theorem reconstructionData_bounded (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (n : ℕ) (hn : N < n) : P.reconstructionData hJ N F n = 0 := by
  induction N generalizing F with
  | zero => simp [reconstructionData, show n ≠ 0 by omega]
  | succ N ih =>
    simp [reconstructionData, ih _ (by omega), show N + 1 ≠ n by omega]

/-- Leading cancellation reconstructs the actual global function, using only
its native pole bound and the chosen bijective principal map. -/
theorem polynomialReconstruction_reconstructionData (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    P.polynomialReconstruction hJ (P.reconstructionData hJ N F) = F := by
  induction N generalizing F with
  | zero =>
    rw [reconstructionData, P.polynomialReconstruction_single]
    apply P.equiv.injective
    ext n i
    by_cases hn : n = 0
    · subst n
      exact congrFun (P.equiv_jPowSection_self hJ 0 (P.equiv F 0)) i
    · rw [P.equiv_jPowSection_of_lt hJ 0 n (by omega), hF n (by omega)]
  | succ N ih =>
    rw [reconstructionData, map_add, P.polynomialReconstruction_single,
      ih _ (P.equiv_sub_jPowSection_eq_zero hJ N F hF), sub_add_cancel]

/-- Polynomial reconstruction is injective. -/
theorem polynomialReconstruction_injective (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    Function.Injective (P.polynomialReconstruction hJ) := by
  classical
  intro p q hpq
  suffices hzero : p - q = 0 by exact sub_eq_zero.mp hzero
  by_contra hne
  have hsupport := Finsupp.support_nonempty_iff.mpr hne
  let N := (p - q).support.max' hsupport
  have hbound (n : ℕ) (hn : N < n) : (p - q) n = 0 :=
    Finsupp.notMem_support_iff.mp fun hmem ↦
      (not_le_of_gt hn) (Finset.le_max' _ n hmem)
  have htop := P.equiv_polynomialReconstruction_top hJ (p - q) N hbound
  have hvalue : P.polynomialReconstruction hJ (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have hz : (p - q) N = 0 := by simpa [hvalue] using htop.symm
  exact (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupport)) hz

/-- Every element of `W` is reconstructed by the finite cancellation algorithm. -/
theorem polynomialReconstruction_surjective (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    Function.Surjective (P.polynomialReconstruction hJ) := by
  intro F
  obtain ⟨N, hN⟩ := Finsupp.exists_mem_supported_lt (R := ℂ) id (P.equiv F)
  have hbound (n : ℕ) (hn : N < n) : P.equiv F n = 0 :=
    Finsupp.notMem_support_iff.mp fun hmem ↦
      (asymm hn) ((Finsupp.mem_supported ℂ _).mp hN hmem)
  exact ⟨P.reconstructionData hJ N F, P.polynomialReconstruction_reconstructionData hJ N F hbound⟩

/-- The finite vector-polynomial reconstruction is a complex-linear equivalence with `W`. -/
def polynomialReconstructionEquiv (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    (ℕ →₀ (Fin d → ℂ)) ≃ₗ[ℂ] W := LinearEquiv.ofBijective
      (P.polynomialReconstruction hJ)
      ⟨P.polynomialReconstruction_injective hJ, P.polynomialReconstruction_surjective hJ⟩

/-- The reconstruction equivalence applies the reconstruction linear map. -/
@[simp]
theorem polynomialReconstructionEquiv_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) :
    P.polynomialReconstructionEquiv hJ p = P.polynomialReconstruction hJ p := by
  unfold polynomialReconstructionEquiv
  exact LinearEquiv.ofBijective_apply _ _

/-- Under the native pole bound `N`, the inverse reconstruction is the cancellation algorithm. -/
theorem polynomialReconstructionEquiv_symm_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    (P.polynomialReconstructionEquiv hJ).symm F = P.reconstructionData hJ N F := by
  rw [LinearEquiv.symm_apply_eq, polynomialReconstructionEquiv_apply,
    P.polynomialReconstruction_reconstructionData hJ N F hF]

/-- A finite degree cutoff is equivalent to the native principal cutoff of the reconstructed
element of `W`. -/
theorem polynomialReconstruction_bounded_iff (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (N : ℕ) :
    (∀ n, N < n → P.equiv (P.polynomialReconstruction hJ p) n = 0) ↔
      ∀ n, N < n → p n = 0 := by
  constructor
  · intro hp n hn
    have heq : P.reconstructionData hJ N (P.polynomialReconstruction hJ p) = p :=
      P.polynomialReconstruction_injective hJ
        (P.polynomialReconstruction_reconstructionData hJ N _ hp)
    rw [← heq]
    exact P.reconstructionData_bounded hJ N _ n hn
  · intro hp n hn
    exact P.polynomialReconstruction_bounded hJ p N hp n hn

/-- A native pole bound produces a unique polynomial with exactly that cutoff. -/
theorem existsUnique_polynomialReconstruction_eq_of_bound (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    ∃! p : ℕ →₀ (Fin d → ℂ),
      (∀ n, N < n → p n = 0) ∧ P.polynomialReconstruction hJ p = F := by
  refine ⟨P.reconstructionData hJ N F,
    ⟨fun n hn ↦ P.reconstructionData_bounded hJ N F n hn,
      P.polynomialReconstruction_reconstructionData hJ N F hF⟩, ?_⟩
  intro q hq
  exact P.polynomialReconstruction_injective hJ
    (hq.2.trans (P.polynomialReconstruction_reconstructionData hJ N F hF).symm)

/-- Reconstruction evaluates to the actual finite polynomial combination of
normalized sections at every point of the upper half-plane. -/
theorem polynomialReconstruction_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (τ : ℍ) :
    (P.polynomialReconstruction hJ p : ℍ → Fin d → ℂ) τ =
      p.sum fun n v ↦ TauCeti.ModularForm.j τ ^ n • (P.constantSection v : ℍ → Fin d → ℂ) τ := by
  have h := map_finsuppSum ((LinearMap.proj τ : (ℍ → Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).comp W.subtype)
    p (fun n v ↦ P.jPowSection hJ n v)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
    P.jPowSection_apply] at h
  rw [polynomialReconstruction_eq_sum, h]

/-- With native pole cutoff zero, the global function is its normalized constant section. -/
theorem eq_constantSection_of_principal_bound_zero (P : PrincipalCoordinates W B exponents)
    (F : W) (hF : ∀ n, 0 < n → P.equiv F n = 0) :
    F = P.constantSection (P.equiv F 0) := by
  apply P.equiv.injective
  rw [P.equiv_constantSection]
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [hF n (Nat.pos_of_ne_zero hn)]
    simp [hn]

/-- The one-pole algorithm subtracts the constant principal vector of the `j` section. -/
theorem reconstructionData_one (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (F : W) :
    P.reconstructionData hJ 1 F =
      Finsupp.single 0 (P.equiv F 0 - P.equiv (P.jPowSection hJ 1 (P.equiv F 1)) 0) +
        Finsupp.single 1 (P.equiv F 1) := by
  simp only [reconstructionData, map_sub, FunLike.coe_sub, Pi.sub_apply]

/-- Equality of every nonpositive native Laurent coefficient gives actual global
equality in the original function subspace, by the explicitly chosen bijection. -/
theorem eq_of_principal_coeff_eq (P : PrincipalCoordinates W B exponents) (F G : W)
    (h : ∀ (n : ℕ) (i : Fin d),
      (UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents F i)).coeff (-(n : ℤ)) =
        (UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents G i)).coeff (-(n : ℤ))) :
    F = G := by
  apply P.equiv.injective
  ext n i
  exact (P.coeff_eq F n i).trans ((h n i).trans (P.coeff_eq G n i).symm)

/-! ### The polynomial action -/

/-- Reconstruction as the parent equivalence, expressed on the native polynomial module. -/
def polynomialModuleReconstructionEquiv (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    PolynomialModule ℂ (Fin d → ℂ) ≃ₗ[ℂ] W :=
  (PolynomialModule.coeffLinearEquiv ℂ ℂ).trans (P.polynomialReconstructionEquiv hJ)

/-- The native equivalence applies the parent reconstruction to polynomial coefficients. -/
@[simp]
theorem polynomialModuleReconstructionEquiv_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    ∀ q : PolynomialModule ℂ (Fin d → ℂ),
      P.polynomialModuleReconstructionEquiv hJ q =
        P.polynomialReconstruction hJ q.coeff := fun _ ↦ rfl

/-- Reconstruction of a single vector coefficient is the corresponding `j`-power section. -/
private theorem polynomialModuleReconstructionEquiv_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (n : ℕ) (v : Fin d → ℂ) :
    P.polynomialModuleReconstructionEquiv hJ (PolynomialModule.single ℂ n v) =
      P.jPowSection hJ n v := by
  simp only [polynomialModuleReconstructionEquiv_apply, PolynomialModule.coeff_single,
    polynomialReconstruction_single]

private theorem polynomialModuleReconstructionEquiv_X
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (q : PolynomialModule ℂ (Fin d → ℂ)) :
    P.polynomialModuleReconstructionEquiv hJ ((X : ℂ[X]) • q) =
      jLinearMap W hJ (P.polynomialModuleReconstructionEquiv hJ q) := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add q r hq hr =>
      simpa only [smul_add, map_add] using congrArg₂ (· + ·) hq hr
  | single n v =>
      rw [← monomial_one_one_eq_X, PolynomialModule.monomial_smul_single]
      simp only [one_smul, Nat.one_add, polynomialModuleReconstructionEquiv_single]
      rw [P.jPowSection_succ]

/-- Principal-coordinate reconstruction as an isomorphism of `ℂ[X]`-modules, `X` acting on `W`
by multiplication by `j` (`jLinearMap`). -/
def polynomialModuleReconstruction (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    PolynomialModule ℂ (Fin d → ℂ) ≃ₗ[ℂ[X]]
      Module.AEval' (jLinearMap W hJ) := by
  let e := P.polynomialModuleReconstructionEquiv hJ
  let f := e.toLinearMap.toAEval' (P.polynomialModuleReconstructionEquiv_X hJ)
  refine LinearEquiv.ofBijective f ?_
  have hf : ⇑f = (Module.AEval'.of (jLinearMap W hJ)) ∘ e :=
    funext (LinearMap.toAEval'_apply _ _)
  rw [hf]
  exact (Module.AEval'.of (jLinearMap W hJ)).bijective.comp e.bijective

/-- A complex basis of the original subspace given by the powers of its normalized sections. -/
def reconstructionBasis (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    Module.Basis (Σ _ : ℕ, Fin d) ℂ W :=
  (Finsupp.basis fun _ : ℕ ↦ Pi.basisFun ℂ (Fin d)).map (P.polynomialReconstructionEquiv hJ)

/-- A basis vector is the indicated power of `j` times a normalized section. -/
@[simp]
theorem reconstructionBasis_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (n : ℕ) (i : Fin d) :
    P.reconstructionBasis hJ ⟨n, i⟩ = P.jPowSection hJ n (Pi.single i 1) := by
  simp [reconstructionBasis, Pi.basisFun_apply, polynomialReconstruction_single]

/-- A reconstruction-basis coordinate is the corresponding inverse polynomial coefficient. -/
@[simp]
theorem reconstructionBasis_repr_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (F : W) (n : ℕ) (i : Fin d) :
    (P.reconstructionBasis hJ).repr F ⟨n, i⟩ =
      (P.polynomialReconstructionEquiv hJ).symm F n i := by
  simp only [reconstructionBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Finsupp.basis_repr, Pi.basisFun_repr]

/-- The polynomial-module map agrees with the original reconstruction after forgetting
the evaluation-module wrapper. -/
@[simp]
theorem polynomialModuleReconstruction_apply
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (q : PolynomialModule ℂ (Fin d → ℂ)) :
    (Module.AEval'.of (jLinearMap W hJ)).symm
        (P.polynomialModuleReconstruction hJ q) =
      P.polynomialModuleReconstructionEquiv hJ q := by
  simp only [polynomialModuleReconstruction, LinearEquiv.ofBijective_apply,
    LinearMap.toAEval'_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- The reconstruction of a single vector coefficient. -/
@[simp]
theorem polynomialModuleReconstruction_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (n : ℕ) (v : Fin d → ℂ) :
    P.polynomialModuleReconstruction hJ (PolynomialModule.single ℂ n v) =
      Module.AEval'.of (jLinearMap W hJ) (P.jPowSection hJ n v) := by
  apply (Module.AEval'.of (jLinearMap W hJ)).symm.injective
  simp

/-- The degree-zero coordinate vector reconstructs the corresponding normalized section. -/
theorem polynomialModuleReconstruction_single_zero (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (i : Fin d) :
    P.polynomialModuleReconstruction hJ (PolynomialModule.single ℂ 0 (Pi.single i 1)) =
      Module.AEval'.of (jLinearMap W hJ) (P.basisSection i) := by
  simp [basisSection]

/-- Scalar polynomial action is pointwise evaluation at the actual modular invariant. -/
theorem polynomialModuleReconstruction_smul_apply
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℂ[X]) (q : PolynomialModule ℂ (Fin d → ℂ)) (τ : ℍ) :
    ((Module.AEval'.of (jLinearMap W hJ)).symm
        (P.polynomialModuleReconstruction hJ (p • q)) : ℍ → Fin d → ℂ) τ =
      p.eval (TauCeti.ModularForm.j τ) •
        ((Module.AEval'.of (jLinearMap W hJ)).symm
          (P.polynomialModuleReconstruction hJ q) : ℍ → Fin d → ℂ) τ := by
  rw [P.polynomialModuleReconstruction_apply, P.polynomialModuleReconstruction_apply]
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add q r hq hr =>
      simpa only [smul_add, map_add, Submodule.coe_add, Pi.add_apply, Pi.smul_apply] using
        congrArg₂ (· + ·) hq hr
  | single m v =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simpa only [add_smul, map_add, Polynomial.eval_add, Submodule.coe_add, Pi.add_apply,
            Pi.smul_apply] using congrArg₂ (· + ·) hp hq
      | monomial n c =>
          rw [PolynomialModule.monomial_smul_single]
          simp only [polynomialModuleReconstructionEquiv_single]
          rw [map_smul, Polynomial.eval_monomial]
          ext i
          -- Reduce equality of vector values to scalar multiplication in this coordinate.
          change c * ((P.jPowSection hJ (n + m) v : ℍ → Fin d → ℂ) τ i) = _
          rw [P.jPowSection_apply, P.jPowSection_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring

/-- A monomial acting on a single coefficient reconstructs the expected shifted power section. -/
theorem polynomialModuleReconstruction_monomial_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (n m : ℕ) (c : ℂ) (v : Fin d → ℂ) :
    P.polynomialModuleReconstruction hJ
        (monomial n c • PolynomialModule.single ℂ m v) =
      c • Module.AEval'.of (jLinearMap W hJ)
        (P.jPowSection hJ (n + m) v) := by
  rw [PolynomialModule.monomial_smul_single, P.polynomialModuleReconstruction_single]
  simp

end PrincipalCoordinates

end TauCeti.VectorValuedModularForm
