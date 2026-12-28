/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.JAction
public import Mathlib.Algebra.Polynomial.Module.AEval
import TauCeti.LinearAlgebra.Basis.OfTriangular
public import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.Data.Finsupp.Pi
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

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

In namespace `TauCeti.PrincipalPartsOfVectorValuedModularForms`, the following constructions
use a subspace `W` closed under multiplication by `j`. The normalized sections times powers of
`j` reconstruct every element of `W` from a finitely supported vector polynomial
(`PrincipalCoordinates.polynomialReconstructionEquiv`), and the
inverse is the leading-cancellation algorithm `reconstructionData`. On polynomial modules this is
an isomorphism of `ℂ[X]`-modules with `X` acting on `W` by multiplication by `j`
(`PrincipalCoordinates.polynomialModuleReconstructionEquiv`).
The basis `PrincipalCoordinates.principalCoordinateBasis` consists of the principal-part
preimages `X(i;n)`, while the complex basis `PrincipalCoordinates.reconstructionBasis` consists
of the sections `jⁿ · basisSection i`. The latter's coordinates are the coefficients of the
inverse reconstruction, and its degree-zero vectors are the normalized sections `basisSection`.

For `vectorWeakForms k ρ`, `PrincipalCoordinates.ofGaugePrincipalMap` provides these coordinates
from a bijective `gaugePrincipalMap`. The basis and polynomial-module equivalence on this space
are `PrincipalCoordinates.vectorWeakFormsReconstructionBasis` and
`PrincipalCoordinates.vectorWeakFormsPolynomialModuleEquiv`.

## References

* Terry Gannon, The theory of vector-valued modular forms for the modular group,
  arXiv:1310.4458v1, Theorem 3.3(a) for free-module reconstruction, with the principal map
  from §3.2, equation (23), treated here as a chosen input.
-/

public noncomputable section

open scoped UpperHalfPlane MatrixGroups Manifold
open ModularForm Polynomial

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*}

/-- A chosen bijective principal map, bound to native Laurent coefficients of
the meromorphic gauged functions. The subspace and its cusp data are supplied. -/
structure PrincipalCoordinates (W : Submodule ℂ (ℍ → ι → ℂ))
    (B : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (exponents : ι → ℂ) where
  /-- The chosen complex-linear equivalence to finitely supported principal data. -/
  equiv : W ≃ₗ[ℂ] (ℕ →₀ (ι → ℂ))
  meromorphic : ∀ (F : W) (i : ι),
    MeromorphicAt (UpperHalfPlane.cuspFunction 1
      (gaugeComponent exponents (fun τ ↦ B ((F : ℍ → ι → ℂ) τ)) i)) 0
  coeff_eq : ∀ (F : W) (n : ℕ) (i : ι),
    equiv F n i = gaugeCoeff exponents (fun τ ↦ B ((F : ℍ → ι → ℂ) τ)) i (-(n : ℤ))

namespace PrincipalCoordinates

variable {W : Submodule ℂ (ℍ → ι → ℂ)}
    {B : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} {exponents : ι → ℂ}

/-- The unique actual section with the specified coefficient at zero and no
negative Laurent coefficients. -/
def constantSection (P : PrincipalCoordinates W B exponents) (v : ι → ℂ) : W :=
  P.equiv.symm (Finsupp.single 0 v)

/-- The coefficient-zero preimage construction is complex linear. -/
def constantSectionLinearMap (P : PrincipalCoordinates W B exponents) : (ι → ℂ) →ₗ[ℂ] W :=
  P.equiv.symm.toLinearMap.comp (Finsupp.lsingle 0)

/-- The linear normalized-section construction agrees with `constantSection`. -/
@[simp]
theorem constantSectionLinearMap_apply (P : PrincipalCoordinates W B exponents)
    (v : ι → ℂ) : P.constantSectionLinearMap v = P.constantSection v := by
  simp [constantSectionLinearMap, constantSection]

/-- The chosen principal map reads back the complete principal datum. -/
@[simp]
theorem equiv_constantSection (P : PrincipalCoordinates W B exponents) (v : ι → ℂ) :
    P.equiv (P.constantSection v) = Finsupp.single 0 v :=
  P.equiv.apply_symm_apply _

/-- Native Laurent coefficients of a normalized section at all nonpositive indices. -/
theorem constantSection_coeff (P : PrincipalCoordinates W B exponents) (v : ι → ℂ)
    (n : ℕ) (i : ι) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents
        (fun τ ↦ B ((P.constantSection v : ℍ → ι → ℂ) τ)) i)).coeff (-(n : ℤ)) =
        if n = 0 then v i else 0 := by
  rw [← gaugeCoeff_def, ← P.coeff_eq, P.equiv_constantSection]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

section

variable [DecidableEq ι]

/-- The normalized sections, one for each coordinate of the original value space. -/
def basisSection (P : PrincipalCoordinates W B exponents) (i : ι) : W :=
  P.constantSection (Pi.single i 1)

/-- A normalized basis section is the constant-section construction on the indicated
standard coordinate vector. -/
theorem basisSection_def (P : PrincipalCoordinates W B exponents) (i : ι) :
    P.basisSection i = P.constantSection (Pi.single i 1) := by
  simp only [basisSection]

/-- The complete nonpositive principal coefficients of a normalized basis section. -/
theorem basisSection_coeff (P : PrincipalCoordinates W B exponents) (i j : ι) (n : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents
        (fun τ ↦ B ((P.basisSection i : ℍ → ι → ℂ) τ)) j)).coeff (-(n : ℤ)) =
        if n = 0 then if j = i then 1 else 0 else 0 := by
  rw [basisSection, P.constantSection_coeff]
  by_cases hn : n = 0
  · simp [hn, Pi.single_apply]
  · simp [hn]

/-- The normalized gauge matrix has identity coefficient at exponent zero. -/
theorem basisSection_coeff_zero (P : PrincipalCoordinates W B exponents) :
    (fun i j : ι ↦ (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents (fun τ ↦ B ((P.basisSection j : ℍ → ι → ℂ) τ)) i)).coeff 0) =
        (1 : Matrix (ι) (ι) ℂ) := by
  ext i j
  simpa [Matrix.one_apply] using P.basisSection_coeff j i 0

end

/-- The normalized sections have analytic gauged cusp germs: all of their
negative native Laurent coefficients vanish. -/
theorem analyticAt_cuspFunction_gaugeComponent_constantSection
    (P : PrincipalCoordinates W B exponents) (v : ι → ℂ) (i : ι) :
    AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      (gaugeComponent exponents (fun τ ↦ B ((P.constantSection v : ℍ → ι → ℂ) τ)) i)) 0 := by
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
theorem tendsto_gaugeComponent_constantSection (P : PrincipalCoordinates W B exponents)
    (v : ι → ℂ) (i : ι)
    (hper : Function.Periodic
      (gaugeComponent exponents (fun τ ↦ B ((P.constantSection v : ℍ → ι → ℂ) τ)) i ∘
        _root_.UpperHalfPlane.ofComplex) 1) :
    Filter.Tendsto (gaugeComponent exponents (fun τ ↦ B ((P.constantSection v : ℍ → ι → ℂ) τ)) i)
      _root_.UpperHalfPlane.atImInfty (nhds (v i)) := by
  have hm := P.meromorphic (P.constantSection v) i
  have h0 := (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
    hm).1 (P.analyticAt_cuspFunction_gaugeComponent_constantSection v i)
  have hc := P.constantSection_coeff v 0 i
  simp only [Nat.cast_zero, neg_zero, ↓reduceIte] at hc
  have ht := UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero (by norm_num) hper hm h0
  rw [hc] at ht
  exact ht

/-- The leading coefficient of a normalized section multiplied by `jᴺ` is its prescribed
coordinate vector. This specializes the analytic-gauge formula to the chosen principal map. -/
theorem constantSection_j_pow_leading (P : PrincipalCoordinates W B exponents)
    (v : ι → ℂ) (i : ι) (N : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N • B ((P.constantSection v : ℍ → ι → ℂ) τ)) i)).coeff
        (-(N : ℤ)) = v i := by
  rw [laurentQExpansion_gaugeComponent_j_pow_leading exponents _ i
    (P.analyticAt_cuspFunction_gaugeComponent_constantSection v i)]
  have hc := P.constantSection_coeff v 0 i
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
    (P.analyticAt_cuspFunction_gaugeComponent_constantSection v i)] at hc
  simpa only [PowerSeries.coeff_coe, Nat.cast_zero, neg_zero, Int.natAbs_zero,
    lt_self_iff_false, ↓reduceIte] using hc

/-- The actual `jᴺ` section as a linear construction inside the original space. -/
def jPowSection (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) : (ι → ℂ) →ₗ[ℂ] W :=
  (jLinearMap W hJ ^ N).comp P.constantSectionLinearMap

/-- A successor power section is multiplication by the actual modular invariant. -/
theorem jPowSection_succ (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (v : ι → ℂ) :
    P.jPowSection hJ (N + 1) v = (jLinearMap W hJ) (P.jPowSection hJ N v) := by
  simp only [jPowSection, LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]

/-- The zeroth power section is the normalized section. -/
@[simp]
theorem jPowSection_zero_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (v : ι → ℂ) : P.jPowSection hJ 0 v = P.constantSection v := by
  simp [jPowSection]

/-- The power section is pointwise the actual power of `j`. -/
theorem jPowSection_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (v : ι → ℂ) :
    (P.jPowSection hJ N v : ℍ → ι → ℂ) =
      fun τ ↦ TauCeti.ModularForm.j τ ^ N • (P.constantSection v : ℍ → ι → ℂ) τ := by
  funext τ
  simpa only [jPowSection, LinearMap.comp_apply, constantSectionLinearMap_apply] using
    jLinearMap_pow_apply W hJ N (P.constantSection v) τ

/-- Every power section has exactly its chosen leading principal vector. -/
theorem equiv_jPowSection_self (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (v : ι → ℂ) : P.equiv (P.jPowSection hJ N v) N = v := by
  ext i
  rw [P.coeff_eq, gaugeCoeff_def, P.jPowSection_apply]
  simp only [map_smul]
  exact P.constantSection_j_pow_leading v i N

/-- No coefficient above the pole bound appears in a power section. -/
theorem equiv_jPowSection_of_lt (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N n : ℕ) (hn : N < n) (v : ι → ℂ) :
    P.equiv (P.jPowSection hJ N v) n = 0 := by
  ext i
  rw [P.coeff_eq, gaugeCoeff_def, P.jPowSection_apply]
  simp only [map_smul]
  exact laurentQExpansion_gaugeComponent_j_pow_coeff_of_lt exponents _ i
    (P.analyticAt_cuspFunction_gaugeComponent_constantSection v i)
    N (-(n : ℤ)) (by omega)

/-- Evaluation of finitely supported vector polynomial coefficients in the
normalized actual sections. No bound on the polynomial is assumed here. -/
def polynomialReconstruction (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    (ℕ →₀ (ι → ℂ)) →ₗ[ℂ] W := Finsupp.lsum ℂ (P.jPowSection hJ)

/-- A single polynomial coefficient is the corresponding actual power section. -/
@[simp]
theorem polynomialReconstruction_single (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (v : ι → ℂ) :
    P.polynomialReconstruction hJ (Finsupp.single N v) = P.jPowSection hJ N v :=
  Finsupp.lsum_single ℂ (P.jPowSection hJ) N v

/-- Polynomial reconstruction is the finite sum of the power sections of the coefficients. -/
theorem polynomialReconstruction_eq_sum (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℕ →₀ (ι → ℂ)) :
    P.polynomialReconstruction hJ p = p.sum fun n v ↦ P.jPowSection hJ n v :=
  Finsupp.lsum_apply ℂ (P.jPowSection hJ) p

/-- Each principal coefficient of a reconstruction is the sum of the corresponding principal
coefficients of the power sections of the polynomial's coefficients. -/
theorem equiv_polynomialReconstruction_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℕ →₀ (ι → ℂ)) (n : ℕ) :
    P.equiv (P.polynomialReconstruction hJ p) n =
      ∑ m ∈ p.support, P.equiv (P.jPowSection hJ m (p m)) n := by
  rw [polynomialReconstruction_eq_sum, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]

/-- The leading principal vector of a bounded polynomial is its top coefficient.
All lower power sections vanish at that principal index. -/
theorem equiv_polynomialReconstruction_top (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℕ →₀ (ι → ℂ)) (N : ℕ) (hp : ∀ n, N < n → p n = 0) :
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
theorem equiv_polynomialReconstruction_eq_zero_of_lt (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℕ →₀ (ι → ℂ)) (N : ℕ) (hp : ∀ n, N < n → p n = 0)
    (n : ℕ) (hn : N < n) : P.equiv (P.polynomialReconstruction hJ p) n = 0 := by
  rw [P.equiv_polynomialReconstruction_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hle : m ≤ N
  · exact P.equiv_jPowSection_of_lt hJ m n (by omega) (p m)
  · simp [hp m (by omega)]

/-- The leading-cancellation algorithm with cutoff `N`. For `n = N, …, 1` it records the
principal vector `v` of the current remainder at index `n` and subtracts `jⁿ · constantSection v`;
it then records the remaining constant vector. The result is the vector polynomial of recorded
coefficients, which reconstructs `F` when its principal coefficients vanish above `N`
(`polynomialReconstruction_reconstructionData`). -/
def reconstructionData (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    ℕ → W → ℕ →₀ (ι → ℂ)
  | 0, F => Finsupp.single 0 (P.equiv F 0)
  | N + 1, F =>
      P.reconstructionData hJ N (F - P.jPowSection hJ (N + 1) (P.equiv F (N + 1))) +
        Finsupp.single (N + 1) (P.equiv F (N + 1))

/-- At cutoff zero, the cancellation algorithm retains the constant principal vector. -/
@[simp]
theorem reconstructionData_zero (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (F : W) : P.reconstructionData hJ 0 F = Finsupp.single 0 (P.equiv F 0) := by
  simp only [reconstructionData]

/-- At a successor cutoff, the algorithm subtracts its leading section and continues one
stage lower, recording the removed principal vector. -/
theorem reconstructionData_succ (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) :
    P.reconstructionData hJ (N + 1) F =
      P.reconstructionData hJ N (F - P.jPowSection hJ (N + 1) (P.equiv F (N + 1))) +
        Finsupp.single (N + 1) (P.equiv F (N + 1)) := by
  simp only [reconstructionData]

/-- A cancellation step decreases the actual native principal bound by one. -/
theorem equiv_sub_jPowSection_eq_zero (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N + 1 < n → P.equiv F n = 0)
    (n : ℕ) (hn : N < n) :
    P.equiv (F - P.jPowSection hJ (N + 1) (P.equiv F (N + 1))) n = 0 := by
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
  by_cases heq : n = N + 1
  · subst n
    rw [P.equiv_jPowSection_self, sub_self]
  · rw [hF n (by omega), P.equiv_jPowSection_of_lt hJ (N + 1) n (by omega), sub_self]

/-- The algorithm returns a vector polynomial with the claimed degree bound. -/
theorem reconstructionData_eq_zero_of_lt (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (n : ℕ) (hn : N < n) : P.reconstructionData hJ N F n = 0 := by
  induction N generalizing F with
  | zero => simp [reconstructionData, show n ≠ 0 by omega]
  | succ N ih =>
    simp [reconstructionData, ih _ (by omega), show N + 1 ≠ n by omega]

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

/-- Leading cancellation reconstructs the actual global function, using only
its native pole bound and the chosen bijective principal map. -/
theorem polynomialReconstruction_reconstructionData (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    P.polynomialReconstruction hJ (P.reconstructionData hJ N F) = F := by
  induction N generalizing F with
  | zero =>
    rw [reconstructionData, P.polynomialReconstruction_single, P.jPowSection_zero_apply]
    exact (P.eq_constantSection_of_principal_bound_zero F hF).symm
  | succ N ih =>
    rw [reconstructionData, map_add, P.polynomialReconstruction_single,
      ih _ (P.equiv_sub_jPowSection_eq_zero hJ N F hF), sub_add_cancel]

section

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The basis of principal-part preimages `X(i;n)`, characterized by having principal datum
`q⁻ⁿ eᵢ`. -/
def principalCoordinateBasis (P : PrincipalCoordinates W B exponents) :
    Module.Basis (Σ _ : ℕ, ι) ℂ W :=
  (Finsupp.basis fun _ : ℕ ↦ Pi.basisFun ℂ ι).map P.equiv.symm

omit [DecidableEq ι] in
/-- Principal-coordinate basis coordinates are the supplied principal coefficients. -/
@[simp]
theorem principalCoordinateBasis_repr_apply (P : PrincipalCoordinates W B exponents)
    (F : W) (a : Σ _ : ℕ, ι) :
    P.principalCoordinateBasis.repr F a = P.equiv F a.1 a.2 := by
  simp only [principalCoordinateBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Finsupp.basis_repr, Pi.basisFun_repr]

/-- The principal-part preimage at index `n` and coordinate `i`. -/
@[simp]
theorem principalCoordinateBasis_apply (P : PrincipalCoordinates W B exponents)
    (n : ℕ) (i : ι) :
    P.principalCoordinateBasis ⟨n, i⟩ =
      P.equiv.symm (Finsupp.single n (Pi.single i 1)) := by
  simp only [principalCoordinateBasis, Module.Basis.map_apply, Finsupp.coe_basis,
    Pi.basisFun_apply]

/-- A power section differs from its principal-coordinate basis vector only at lower
principal indices. -/
private theorem jPowSection_sub_mem_span (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (a : Σ _ : ℕ, ι) :
    P.jPowSection hJ a.1 (Pi.single a.2 1) - (1 : ℂ) • P.principalCoordinateBasis a ∈
      Submodule.span ℂ (P.principalCoordinateBasis '' {b | b.1 < a.1}) := by
  classical
  apply (P.principalCoordinateBasis).mem_span_image.2
  intro b hb
  by_contra hn
  -- Express set exclusion as the rank inequality in the triangular-basis hypothesis.
  change ¬ b.1 < a.1 at hn
  have hzero : (P.principalCoordinateBasis).repr
      (P.jPowSection hJ a.1 (Pi.single a.2 1) - P.principalCoordinateBasis a) b = 0 := by
    rw [map_sub, sub_apply, P.principalCoordinateBasis_repr_apply,
      Module.Basis.repr_self]
    rcases a with ⟨n, i⟩
    rcases b with ⟨m, j⟩
    -- Name the principal indices to eliminate the sigma projections in the bound.
    change ¬ m < n at hn
    by_cases heq : m = n
    · subst m
      rw [P.equiv_jPowSection_self]
      simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
    · rw [P.equiv_jPowSection_of_lt hJ n m (by omega)]
      simp [heq]
  exact (Finsupp.mem_support_iff.1 hb) (by simpa only [one_smul] using hzero)

/-- A complex basis whose vectors are `jⁿ · basisSection i`, obtained by the unitriangular
change from the principal-coordinate basis, ranked by the principal index `n`. -/
def reconstructionBasis (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    Module.Basis (Σ _ : ℕ, ι) ℂ W :=
  (P.principalCoordinateBasis).ofTriangular Sigma.fst (fun _ ↦ isUnit_one)
    (P.jPowSection_sub_mem_span hJ)

/-- A basis vector is the indicated power of `j` times a normalized section. -/
@[simp]
theorem reconstructionBasis_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (n : ℕ) (i : ι) :
    P.reconstructionBasis hJ ⟨n, i⟩ = P.jPowSection hJ n (Pi.single i 1) := by
  exact Module.Basis.ofTriangular_apply _ _ _ _ _

/-- The degree-zero reconstruction basis vectors are the normalized basis sections. -/
theorem reconstructionBasis_zero_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (i : ι) : P.reconstructionBasis hJ ⟨0, i⟩ = P.basisSection i := by
  simp [basisSection]

end

/-- Polynomial reconstruction is injective. -/
theorem polynomialReconstruction_injective (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    Function.Injective (P.polynomialReconstruction hJ) := by
  intro p q hpq
  apply sub_eq_zero.mp
  by_contra hr
  let r := p - q
  have hr' : r ≠ 0 := by simpa only [r] using hr
  have hs : r.support.Nonempty := Finsupp.support_nonempty_iff.mpr hr'
  let N := r.support.max' hs
  have hNmem : N ∈ r.support := Finset.max'_mem _ _
  have hbound : ∀ n, N < n → r n = 0 := by
    intro n hn
    rw [← Finsupp.notMem_support_iff]
    intro hnmem
    exact (not_le_of_gt hn) (r.support.le_max' n hnmem)
  have hmap : P.polynomialReconstruction hJ r = 0 := by
    change P.polynomialReconstruction hJ (p - q) = 0
    rw [map_sub, hpq, sub_self]
  have htop := P.equiv_polynomialReconstruction_top hJ r N hbound
  rw [hmap, map_zero] at htop
  exact (Finsupp.mem_support_iff.mp hNmem) htop.symm

/-- Every element of `W` is the reconstruction of some finitely supported vector polynomial. -/
theorem polynomialReconstruction_surjective (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    Function.Surjective (P.polynomialReconstruction hJ) := by
  intro F
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (P.equiv F).support
  refine ⟨P.reconstructionData hJ N F,
    P.polynomialReconstruction_reconstructionData hJ N F ?_⟩
  intro n hn
  rw [← Finsupp.notMem_support_iff]
  intro hnmem
  have := hN hnmem
  simp only [Finset.mem_range] at this
  omega

/-- The linear equivalence evaluating finite vector polynomials in the normalized sections. -/
def polynomialReconstructionEquiv (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    (ℕ →₀ (ι → ℂ)) ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective (P.polynomialReconstruction hJ)
    ⟨P.polynomialReconstruction_injective hJ, P.polynomialReconstruction_surjective hJ⟩

/-- The reconstruction equivalence applies the reconstruction linear map. -/
@[simp]
theorem polynomialReconstructionEquiv_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℕ →₀ (ι → ℂ)) :
    P.polynomialReconstructionEquiv hJ p = P.polynomialReconstruction hJ p := by
  rfl

/-- Under the native pole bound `N`, the inverse reconstruction is the cancellation algorithm. -/
theorem polynomialReconstructionEquiv_symm_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    (P.polynomialReconstructionEquiv hJ).symm F = P.reconstructionData hJ N F := by
  rw [LinearEquiv.symm_apply_eq, polynomialReconstructionEquiv_apply,
    P.polynomialReconstruction_reconstructionData hJ N F hF]

section

variable [Fintype ι] [DecidableEq ι]

private theorem reconstructionBasisEquiv_toLinearMap
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    ((Finsupp.basis fun _ : ℕ ↦ Pi.basisFun ℂ ι).repr.trans
      (P.reconstructionBasis hJ).repr.symm).toLinearMap =
        P.polynomialReconstruction hJ := by
  apply Finsupp.lhom_ext'
  intro n
  apply (Pi.basisFun ℂ ι).ext
  intro i
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Pi.basisFun_apply,
    polynomialReconstruction_single, LinearEquiv.coe_toLinearMap]
  have hb : (Finsupp.basis fun _ : ℕ ↦ Pi.basisFun ℂ ι) ⟨n, i⟩ =
      Finsupp.single n (Pi.single i 1) := by
    simp only [Finsupp.coe_basis, Pi.basisFun_apply]
  rw [← hb]
  simp only [LinearEquiv.trans_apply, Module.Basis.repr_self,
    Module.Basis.repr_symm_single_one, reconstructionBasis_apply]

/-- A reconstruction-basis coordinate is the corresponding inverse polynomial coefficient. -/
@[simp]
theorem reconstructionBasis_repr_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (F : W) (n : ℕ) (i : ι) :
    (P.reconstructionBasis hJ).repr F ⟨n, i⟩ =
      (P.polynomialReconstructionEquiv hJ).symm F n i := by
  have heq : (Finsupp.basis fun _ : ℕ ↦ Pi.basisFun ℂ ι).repr.trans
      (P.reconstructionBasis hJ).repr.symm = P.polynomialReconstructionEquiv hJ := by
    apply LinearEquiv.ext
    intro p
    rw [P.polynomialReconstructionEquiv_apply]
    exact congrArg (fun f : (ℕ →₀ (ι → ℂ)) →ₗ[ℂ] W ↦ f p)
      (P.reconstructionBasisEquiv_toLinearMap hJ)
  have h : (Finsupp.basis fun _ : ℕ ↦ Pi.basisFun ℂ ι).repr
      ((P.polynomialReconstructionEquiv hJ).symm F) = (P.reconstructionBasis hJ).repr F := by
    rw [← heq]
    simp only [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_symm]
  simpa only [Finsupp.basis_repr, Pi.basisFun_repr] using
    (congrArg (fun c ↦ c ⟨n, i⟩) h).symm

end

/-- A finite degree cutoff is equivalent to the native principal cutoff of the reconstructed
element of `W`. -/
theorem forall_equiv_polynomialReconstruction_eq_zero_iff
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℕ →₀ (ι → ℂ)) (N : ℕ) :
    (∀ n, N < n → P.equiv (P.polynomialReconstruction hJ p) n = 0) ↔
      ∀ n, N < n → p n = 0 := by
  constructor
  · intro hp n hn
    have heq : P.reconstructionData hJ N (P.polynomialReconstruction hJ p) = p :=
      P.polynomialReconstruction_injective hJ
        (P.polynomialReconstruction_reconstructionData hJ N _ hp)
    rw [← heq]
    exact P.reconstructionData_eq_zero_of_lt hJ N _ n hn
  · intro hp n hn
    exact P.equiv_polynomialReconstruction_eq_zero_of_lt hJ p N hp n hn

/-- If the principal coefficients of `F` vanish above `N`, a unique vector polynomial of
degree at most `N` reconstructs `F`. -/
theorem existsUnique_polynomialReconstruction_eq_of_bound
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    ∃! p : ℕ →₀ (ι → ℂ),
      (∀ n, N < n → p n = 0) ∧ P.polynomialReconstruction hJ p = F := by
  refine ⟨P.reconstructionData hJ N F,
    ⟨fun n hn ↦ P.reconstructionData_eq_zero_of_lt hJ N F n hn,
      P.polynomialReconstruction_reconstructionData hJ N F hF⟩, ?_⟩
  intro q hq
  exact P.polynomialReconstruction_injective hJ
    (hq.2.trans (P.polynomialReconstruction_reconstructionData hJ N F hF).symm)

/-- Reconstruction evaluates to the actual finite polynomial combination of
normalized sections at every point of the upper half-plane. -/
theorem polynomialReconstruction_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℕ →₀ (ι → ℂ)) (τ : ℍ) :
    (P.polynomialReconstruction hJ p : ℍ → ι → ℂ) τ =
      p.sum fun n v ↦ TauCeti.ModularForm.j τ ^ n • (P.constantSection v : ℍ → ι → ℂ) τ := by
  have h := map_finsuppSum ((LinearMap.proj τ : (ℍ → ι → ℂ) →ₗ[ℂ] ι → ℂ).comp W.subtype)
    p (fun n v ↦ P.jPowSection hJ n v)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
    P.jPowSection_apply] at h
  rw [polynomialReconstruction_eq_sum, h]

/-- Equality of every nonpositive native Laurent coefficient gives actual global
equality in the original function subspace, by the explicitly chosen bijection. -/
theorem eq_of_principal_coeff_eq (P : PrincipalCoordinates W B exponents) (F G : W)
    (h : ∀ (n : ℕ) (i : ι),
      gaugeCoeff exponents (fun τ ↦ B ((F : ℍ → ι → ℂ) τ)) i (-(n : ℤ)) =
        gaugeCoeff exponents (fun τ ↦ B ((G : ℍ → ι → ℂ) τ)) i (-(n : ℤ))) :
    F = G := by
  apply P.equiv.injective
  ext n i
  exact (P.coeff_eq F n i).trans ((h n i).trans (P.coeff_eq G n i).symm)

/-! ### The polynomial action -/

/-- `polynomialReconstructionEquiv` as a complex-linear equivalence on the native polynomial
module; see `polynomialModuleReconstructionEquiv` for the `ℂ[X]`-linear equivalence. -/
def polynomialModuleReconstructionLinearEquivComplex (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    PolynomialModule ℂ (ι → ℂ) ≃ₗ[ℂ] W :=
  (PolynomialModule.coeffLinearEquiv ℂ ℂ).trans (P.polynomialReconstructionEquiv hJ)

/-- The complex-linear equivalence applies reconstruction to polynomial coefficients. -/
@[simp]
theorem polynomialModuleReconstructionLinearEquivComplex_apply
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    ∀ q : PolynomialModule ℂ (ι → ℂ),
      P.polynomialModuleReconstructionLinearEquivComplex hJ q =
        P.polynomialReconstruction hJ q.coeff := by
  intro q
  rw [polynomialModuleReconstructionLinearEquivComplex, LinearEquiv.trans_apply,
    PolynomialModule.coeffLinearEquiv_apply, polynomialReconstructionEquiv_apply]

/-- Reconstruction of a single vector coefficient is the corresponding `j`-power section. -/
private theorem polynomialModuleReconstructionLinearEquivComplex_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (n : ℕ) (v : ι → ℂ) :
    P.polynomialModuleReconstructionLinearEquivComplex hJ (PolynomialModule.single ℂ n v) =
      P.jPowSection hJ n v := by
  simp only [polynomialModuleReconstructionLinearEquivComplex_apply, PolynomialModule.coeff_single,
    polynomialReconstruction_single]

private theorem polynomialModuleReconstructionLinearEquivComplex_X
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (q : PolynomialModule ℂ (ι → ℂ)) :
    P.polynomialModuleReconstructionLinearEquivComplex hJ ((X : ℂ[X]) • q) =
      jLinearMap W hJ (P.polynomialModuleReconstructionLinearEquivComplex hJ q) := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add q r hq hr =>
      simpa only [smul_add, map_add] using congrArg₂ (· + ·) hq hr
  | single n v =>
      rw [← monomial_one_one_eq_X, PolynomialModule.monomial_smul_single]
      simp only [one_smul, Nat.one_add, polynomialModuleReconstructionLinearEquivComplex_single]
      rw [P.jPowSection_succ]

/-- Principal-coordinate reconstruction as an isomorphism of `ℂ[X]`-modules, `X` acting on `W`
by multiplication by `j` (`jLinearMap`). -/
def polynomialModuleReconstructionEquiv (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    PolynomialModule ℂ (ι → ℂ) ≃ₗ[ℂ[X]]
      Module.AEval' (jLinearMap W hJ) := by
  let e := P.polynomialModuleReconstructionLinearEquivComplex hJ
  let f := e.toLinearMap.toAEval' (P.polynomialModuleReconstructionLinearEquivComplex_X hJ)
  refine LinearEquiv.ofBijective f ?_
  have hf : ⇑f = (Module.AEval'.of (jLinearMap W hJ)) ∘ e :=
    funext (LinearMap.toAEval'_apply _ _)
  rw [hf]
  exact (Module.AEval'.of (jLinearMap W hJ)).bijective.comp e.bijective

/-- The polynomial-module map agrees with the original reconstruction after forgetting
the evaluation-module wrapper. -/
@[simp]
theorem polynomialModuleReconstructionEquiv_apply
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (q : PolynomialModule ℂ (ι → ℂ)) :
    (Module.AEval'.of (jLinearMap W hJ)).symm
        (P.polynomialModuleReconstructionEquiv hJ q) =
      P.polynomialModuleReconstructionLinearEquivComplex hJ q := by
  simp only [polynomialModuleReconstructionEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.toAEval'_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- The reconstruction of a single vector coefficient. -/
@[simp]
theorem polynomialModuleReconstructionEquiv_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (n : ℕ) (v : ι → ℂ) :
    P.polynomialModuleReconstructionEquiv hJ (PolynomialModule.single ℂ n v) =
      Module.AEval'.of (jLinearMap W hJ) (P.jPowSection hJ n v) := by
  apply (Module.AEval'.of (jLinearMap W hJ)).symm.injective
  simp

section

variable [DecidableEq ι]

/-- The degree-zero coordinate vector reconstructs the corresponding normalized section. -/
theorem polynomialModuleReconstructionEquiv_single_zero (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (i : ι) :
    P.polynomialModuleReconstructionEquiv hJ (PolynomialModule.single ℂ 0 (Pi.single i 1)) =
      Module.AEval'.of (jLinearMap W hJ) (P.basisSection i) := by
  simp [basisSection]

end

/-- Scalar polynomial action is pointwise evaluation at the actual modular invariant. -/
theorem polynomialModuleReconstructionEquiv_smul_apply
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℂ[X]) (q : PolynomialModule ℂ (ι → ℂ)) (τ : ℍ) :
    ((Module.AEval'.of (jLinearMap W hJ)).symm
        (P.polynomialModuleReconstructionEquiv hJ (p • q)) : ℍ → ι → ℂ) τ =
      p.eval (TauCeti.ModularForm.j τ) •
        ((Module.AEval'.of (jLinearMap W hJ)).symm
          (P.polynomialModuleReconstructionEquiv hJ q) : ℍ → ι → ℂ) τ := by
  rw [map_smul, Module.AEval.of_symm_smul]
  exact aeval_jLinearMap_apply W hJ p _ τ

variable [Fintype ι] [DecidableEq ι]

/-- A bijective principal map supplies principal coordinates on the canonical weak-form space,
in the coordinate basis in which the exponent is diagonal. -/
def ofGaugePrincipalMap {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp)) :
    PrincipalCoordinates (vectorWeakForms k ρ) (LinearEquiv.refl ℂ (ι → ℂ)) exponents where
  equiv := (LinearEquiv.ofBijective _ hP).trans (Finsupp.finsuppPiLinearEquivPiFinsupp ℂ).symm
  meromorphic F i :=
    (mem_vectorWeakForms_iff.mp F.property).meromorphicAt_cuspFunction_gaugeComponent hExp i
  coeff_eq F n i := by
    rw [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
      Finsupp.finsuppPiLinearEquivPiFinsupp_symm_apply, gaugePrincipalMap_apply]
    simp only [LinearEquiv.refl_apply]

/-- The principal coordinates from a bijective principal map are its transposed coefficients. -/
@[simp]
theorem ofGaugePrincipalMap_equiv_apply {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp))
    (F : vectorWeakForms k ρ) (n : ℕ) (i : ι) :
    (ofGaugePrincipalMap hExp hP).equiv F n i = gaugePrincipalMap k ρ exponents hExp F i n := by
  rw [ofGaugePrincipalMap, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    Finsupp.finsuppPiLinearEquivPiFinsupp_symm_apply]

/-- The complex basis of the weak-form space given a bijective principal map.
The vector at `⟨n, i⟩` is `jⁿ` times the normalized section at coordinate `i`. -/
def vectorWeakFormsReconstructionBasis {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp)) :
    Module.Basis (Σ _ : ℕ, ι) ℂ (vectorWeakForms k ρ) :=
  (ofGaugePrincipalMap hExp hP).reconstructionBasis j_smul_mem_vectorWeakForms

/-- The weak-form reconstruction basis is the reconstruction basis of the principal coordinates
supplied by the bijective principal map. -/
theorem vectorWeakFormsReconstructionBasis_def {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp)) :
    vectorWeakFormsReconstructionBasis hExp hP =
      (ofGaugePrincipalMap hExp hP).reconstructionBasis j_smul_mem_vectorWeakForms :=
  (rfl)

/-- The weak-form basis vector at `⟨n, i⟩` is `jⁿ` times the normalized section at `i`. -/
@[simp]
theorem vectorWeakFormsReconstructionBasis_apply {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp)) (n : ℕ) (i : ι) :
    vectorWeakFormsReconstructionBasis hExp hP ⟨n, i⟩ =
      (ofGaugePrincipalMap hExp hP).jPowSection j_smul_mem_vectorWeakForms n (Pi.single i 1) := by
  rw [vectorWeakFormsReconstructionBasis_def, reconstructionBasis_apply]

/-- A weak-form basis coordinate is the corresponding coefficient of the inverse reconstruction. -/
@[simp]
theorem vectorWeakFormsReconstructionBasis_repr_apply {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp))
    (F : vectorWeakForms k ρ) (n : ℕ) (i : ι) :
    (vectorWeakFormsReconstructionBasis hExp hP).repr F ⟨n, i⟩ =
      ((ofGaugePrincipalMap hExp hP).polynomialReconstructionEquiv
        j_smul_mem_vectorWeakForms).symm F n i := by
  rw [vectorWeakFormsReconstructionBasis_def, reconstructionBasis_repr_apply]

/-- The weak-form space with `X` acting by multiplication by `j` is a free polynomial module
on the normalized sections whenever the principal map is bijective. -/
def vectorWeakFormsPolynomialModuleEquiv {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp)) :
    PolynomialModule ℂ (ι → ℂ) ≃ₗ[ℂ[X]]
      Module.AEval' (jLinearMap (vectorWeakForms k ρ) j_smul_mem_vectorWeakForms) :=
  (ofGaugePrincipalMap hExp hP).polynomialModuleReconstructionEquiv j_smul_mem_vectorWeakForms

/-- The weak-form polynomial-module equivalence is the polynomial-module reconstruction of the
principal coordinates supplied by the bijective principal map. -/
theorem vectorWeakFormsPolynomialModuleEquiv_def {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp)) :
    vectorWeakFormsPolynomialModuleEquiv hExp hP =
      (ofGaugePrincipalMap hExp hP).polynomialModuleReconstructionEquiv
        j_smul_mem_vectorWeakForms :=
  (rfl)

/-- The weak-form polynomial-module equivalence sends `v Xⁿ` to `jⁿ` times the normalized
section with value `v`. -/
@[simp]
theorem vectorWeakFormsPolynomialModuleEquiv_single {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp)) (n : ℕ) (v : ι → ℂ) :
    vectorWeakFormsPolynomialModuleEquiv hExp hP (PolynomialModule.single ℂ n v) =
      Module.AEval'.of (jLinearMap (vectorWeakForms k ρ) j_smul_mem_vectorWeakForms)
        ((ofGaugePrincipalMap hExp hP).jPowSection j_smul_mem_vectorWeakForms n v) := by
  rw [vectorWeakFormsPolynomialModuleEquiv_def, polynomialModuleReconstructionEquiv_single]

/-- After forgetting the evaluation-module wrapper, the weak-form polynomial-module equivalence
reconstructs from the polynomial coefficients. -/
@[simp]
theorem vectorWeakFormsPolynomialModuleEquiv_apply {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {exponents : ι → ℂ} (hExp : IsExponent ρ exponents)
    (hP : Function.Bijective (gaugePrincipalMap k ρ exponents hExp))
    (q : PolynomialModule ℂ (ι → ℂ)) :
    (Module.AEval'.of (jLinearMap (vectorWeakForms k ρ) j_smul_mem_vectorWeakForms)).symm
        (vectorWeakFormsPolynomialModuleEquiv hExp hP q) =
      (ofGaugePrincipalMap hExp hP).polynomialReconstruction j_smul_mem_vectorWeakForms
        q.coeff := by
  rw [vectorWeakFormsPolynomialModuleEquiv_def, polynomialModuleReconstructionEquiv_apply,
    polynomialModuleReconstructionLinearEquivComplex_apply]

end PrincipalCoordinates

end TauCeti.PrincipalPartsOfVectorValuedModularForms
