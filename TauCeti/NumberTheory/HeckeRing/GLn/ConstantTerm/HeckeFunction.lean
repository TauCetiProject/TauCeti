/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import Mathlib.SetTheory.Cardinal.ENNReal
import TauCeti.Algebra.BigOperators.FiberCard
import TauCeti.Algebra.BigOperators.Finset.Pairs.Perm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.WeylInvariance
import TauCeti.NumberTheory.HeckeRing.GLn.InfiniteResidueField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Twisted Weyl invariance of the constant terms of spherical Hecke functions on `GL_m`

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and residue field of
`q` elements, let `N` be the upper unitriangular group, and let `f` be a Hecke function of level
`GL_m(R)` with values in a commutative semiring `A`. For `a : m → ℤ` put

`S_f(a) = ∑ f(ϖ ^ a n)`, the sum over `n ∈ N ⧸ N(R)`,

the coefficient at `a` of the unnormalized Satake transform of `f`. This file proves that `S_f` is
invariant under the permutations of `m` up to an explicit power of `q`. For any `A` this is an
identity with natural powers of `q` on both sides. If `q` is a unit of `A`, it says that
`q ^ (-∑_{i < j} a_i) S_f(a)` is invariant. If `q = s ^ 2` for a unit `s` of `A`, then the function
`s ^ (-∑_{i < j} (a_i - a_j)) S_f(a)` is invariant too. Its twist is `δ_B ^ {1/2} (ϖ ^ a)`, for the
modulus character `δ_B` of the upper triangular group, so this is the Weyl invariance of the
normalized Satake transform. The integral form needs no square root of `q`.

The values of `f` are arbitrary, so the statement is reduced to one about the number of cosets `n`
at which `f(ϖ ^ a n)` takes a given nonzero value. These numbers are constant terms of an invariant
kernel with values in `ℝ≥0∞`, and `HeckeRing.GLn.prod_ennAbs_mul_tsum_kernel_comp_perm` applies.
This needs a finite residue field. If the residue field is infinite, then `Nat.card` gives `q = 0`,
but both sums vanish unless `a` is constant, so the results hold in this case too. The proof is
written for a valuation subring `O` of `K`; the image of `R` in `K` is one.

## Main results

* `Subgroup.HeckeFunctionAlgebra.pow_mul_finsum_apply_diagonal_comp_perm`: the invariance over any
  commutative semiring, with natural powers of `q` on both sides.
* `Subgroup.HeckeFunctionAlgebra.zpow_mul_finsum_apply_diagonal_comp_perm`: the invariance when `q`
  is a unit.
* `Subgroup.HeckeFunctionAlgebra.zpow_mul_finsum_apply_diagonal_comp_perm_of_sq`: the normalized
  form, when `q` is the square of a unit.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963).
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.2, for the integral form.
-/

public section

open Matrix MulAction TauCeti IsLocalRing HeckeRing.GLn
open scoped ENNReal

namespace Subgroup.HeckeFunctionAlgebra

variable {m K : Type*} [Fintype m] [LinearOrder m] [Field K] {O : ValuationSubring K}

local notation "x₀" => (QuotientGroup.mk (1 : GL m K) : GL m K ⧸ integralGL O K m)

variable {A : Type*} [CommSemiring A]

local notation "N₀" => Subgroup.subgroupOf (integralGL O K m) (upperUnitriangularGroup m K)

/-- The number of cosets of `N(O)` in `N` at which `f (g n)` has the value `c` is a constant term of
an invariant kernel. -/
private theorem natCast_card_eq_tsum_kernel (f : (integralGL O K m).HeckeFunctionAlgebra A)
    (g : GL m K) (c : A) [DecidableEq A] :
    (ENat.card {n : upperUnitriangularGroup m K ⧸ N₀ // f (g * (n.out : GL m K)) = c} : ℝ≥0∞) =
      ∑' x : orbit (upperUnitriangularGroup m K) x₀,
        if f ((x₀).out⁻¹ * (g • (x : GL m K ⧸ integralGL O K m)).out) = c then 1 else 0 := by
  have hstab : N₀ = stabilizer (upperUnitriangularGroup m K) x₀ := by
    rw [← stabilizer_subgroupOf, stabilizer_quotient]
  let e : upperUnitriangularGroup m K ⧸ N₀ ≃ orbit (upperUnitriangularGroup m K) x₀ :=
    (Subgroup.quotientEquivOfEq hstab).trans (orbitEquivQuotientStabilizer _ x₀).symm
  have he (n : upperUnitriangularGroup m K ⧸ N₀) :
      (e n : GL m K ⧸ integralGL O K m) = ((n.out : GL m K) : GL m K ⧸ _) := by
    conv_lhs => rw [← QuotientGroup.out_eq' n]
    simp only [e, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
      orbitEquivQuotientStabilizer_symm_apply]
    simp [Subgroup.smul_def]
  rw [← e.tsum_eq]
  refine (ENNReal.tsum_indicator_one {n : upperUnitriangularGroup m K ⧸ N₀ |
    f (g * (n.out : GL m K)) = c}).symm.trans (tsum_congr fun n ↦ ?_)
  rw [f.isHeckeFunction.apply_out_inv_mul, he, MulAction.Quotient.smul_mk, inv_one, one_mul,
    f.apply_out, smul_eq_mul]
  simp [Set.indicator_apply]

variable [IsDiscreteValuationRing O]

section Finite

variable [Finite (ResidueField O)]

/-- The twisted symmetry for the number of cosets at which `f` has a given value. If there are
infinitely many, then `Nat.card` gives zero. -/
private theorem pow_mul_card_comp_perm (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ}
    {ϖ' : O} (hϖ : Irreducible ϖ') (h : algebraMap O K ϖ' = ϖ) (a : m → ℤ) (σ : Equiv.Perm m)
    {k l : ℕ} (hkl : (k : ℤ) - l = ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1)) (c : A) :
    Nat.card (ResidueField O) ^ l * Nat.card {n : upperUnitriangularGroup m K ⧸ N₀ //
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) = c} =
      Nat.card (ResidueField O) ^ k * Nat.card {n : upperUnitriangularGroup m K ⧸ N₀ //
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) = c} := by
  classical
  have hκ (g : GL m K) (x y : GL m K ⧸ integralGL O K m) :
      (if f ((g • x).out⁻¹ * (g • y).out) = c then (1 : ℝ≥0∞) else 0) =
        if f (x.out⁻¹ * y.out) = c then 1 else 0 := by
    rw [f.isHeckeFunction.apply_smul_out_inv_mul_smul_out]
  have key := prod_ennAbs_mul_tsum_kernel_comp_perm
    (κ := fun x y ↦ if f (x.out⁻¹ * y.out) = c then 1 else 0) hκ (fun i ↦ ϖ ^ a i) σ
  simp only [Function.comp_def] at key
  simp only [Units.val_zpow_eq_zpow_val, ← h] at key
  rw [← natCast_card_eq_tsum_kernel, ← natCast_card_eq_tsum_kernel,
    IsDiscreteValuationRing.prod_ennAbs_zpow_of_irreducible K hϖ _ fun p : m × m ↦ a (σ p.1),
    IsDiscreteValuationRing.prod_ennAbs_zpow_of_irreducible K hϖ _ fun p : m × m ↦ a p.1] at key
  rw [Finset.sum_sub_distrib] at hkl
  have hq0 : (Nat.card (ResidueField O) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hq := ENNReal.natCast_ne_top (Nat.card (ResidueField O))
  have := congrArg ((Nat.card (ResidueField O) : ℝ≥0∞) ^
    (l + ∑ p : m × m with p.1 < p.2, a (σ p.1)) * ·) key
  simp only [← mul_assoc, ← ENNReal.zpow_add hq0 hq] at this
  rw [add_neg_cancel_right, show l + ∑ p : m × m with p.1 < p.2, a (σ p.1) +
    -∑ p : m × m with p.1 < p.2, a p.1 = (k : ℤ) by linarith, zpow_natCast, zpow_natCast] at this
  -- pass from `ENat.card` to `Nat.card`
  replace this := congrArg ENNReal.toReal this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_enatCard] at this
  exact_mod_cast this

/-- The twisted symmetry over any coefficients, for a finite residue field. -/
private theorem pow_mul_finsum_apply_diagonal_comp_perm_of_finite
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : O}
    (hϖ : Irreducible ϖ') (h : algebraMap O K ϖ' = ϖ) (a : m → ℤ) (σ : Equiv.Perm m) {k l : ℕ}
    (hkl : (k : ℤ) - l = ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1)) :
    (Nat.card (ResidueField O) : A) ^ l * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      (Nat.card (ResidueField O) : A) ^ k * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  classical
  have h1 := f.finite_support_apply_mul_out (upperUnitriangularGroup m K)
    (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a (σ i))
  have h2 := f.finite_support_apply_mul_out (upperUnitriangularGroup m K)
    (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i)
  let S : Finset A := h1.toFinset.image (fun n ↦ f (GeneralLinearGroup.diagonal
      (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K))) ∪
    h2.toFinset.image fun n ↦ f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K))
  refine (congrArg _ (finsum_comp_eq_sum_natCard_smul _ id h1 S fun n hn ↦ Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (h1.mem_toFinset.2 hn)))).trans (Eq.trans ?_ (congrArg _
      (finsum_comp_eq_sum_natCard_smul _ id h2 S fun n hn ↦ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (h2.mem_toFinset.2 hn)))).symm)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have := congrArg (Nat.cast (R := A)) (pow_mul_card_comp_perm f hϖ h a σ hkl c)
  push_cast at this
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, this]

end Finite

omit [IsDiscreteValuationRing O] in
/-- If the residue field is infinite and `ϖ ^ b` is not a scalar matrix, then `f` vanishes on
`ϖ ^ b N`. -/
private theorem apply_diagonal_mul_eq_zero_of_infinite [Infinite (ResidueField O)]
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : O} (hϖ : Irreducible ϖ')
    (h : algebraMap O K ϖ' = ϖ) {b : m → ℤ} {i j : m} (hb : b i < b j)
    (n : upperUnitriangularGroup m K ⧸ N₀) :
    f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ b i) * (n.out : GL m K)) = 0 := by
  by_contra hne
  have hn := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup n.out.property
  let g : upperTriangularGroup m K := UpperTriangularGroup.diagonalHom (fun i ↦ ϖ ^ b i) * ⟨_, hn⟩
  have hg : UpperTriangularGroup.diag g = fun i ↦ ϖ ^ b i := by
    rw [map_mul, UpperTriangularGroup.diag_diagonalHom,
      (UpperTriangularGroup.diag_eq_one_iff (g := ⟨_, hn⟩)).2 n.out.property, mul_one]
  obtain ⟨c, hc⟩ := f.isHeckeFunction.inv_apply_mul_apply_mem_range_of_apply_ne_zero (g := g)
    (by simpa [g, UpperTriangularGroup.coe_diagonalHom] using hne) j j i i
  rw [val_inv_apply_self_of_mem_blockTriangularGroup Function.injective_id
      (mem_blockTriangularGroup_iff.2 (UpperTriangularGroup.mem_iff.1 g.property)),
    ← UpperTriangularGroup.diag_apply_val, ← UpperTriangularGroup.diag_apply_val, hg,
    ← Units.val_inv_eq_inv_val] at hc
  have hpow : (((ϖ ^ b j)⁻¹ : Kˣ) : K) * (ϖ ^ b i : Kˣ) = (ϖ' : K) ^ (b i - b j) := by
    rw [← O.algebraMap_apply, h, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, _root_.zpow_sub,
      mul_comm]
  have hle := O.valuation_le_one c
  rw [← O.algebraMap_apply, hc, hpow, map_zpow₀] at hle
  have hlt := (O.valuation_lt_one_iff ϖ').1 hϖ.not_isUnit
  have h0 : 0 < O.valuation (ϖ' : K) := by simpa [pos_iff_ne_zero] using hϖ.ne_zero
  exact hle.not_gt (one_lt_zpow_of_neg₀ h0 hlt (sub_neg.2 hb))

/-- `Subgroup.HeckeFunctionAlgebra.pow_mul_finsum_apply_diagonal_comp_perm` for a valuation
subring. -/
private theorem pow_mul_finsum_apply_diagonal_comp_perm_valuationSubring
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : O}
    (hϖ : Irreducible ϖ') (h : algebraMap O K ϖ' = ϖ) (a : m → ℤ) (σ : Equiv.Perm m) {k l : ℕ}
    (hkl : (k : ℤ) - l = ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1)) :
    (Nat.card (ResidueField O) : A) ^ l * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      (Nat.card (ResidueField O) : A) ^ k * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  obtain hfin | hinf := finite_or_infinite (ResidueField O)
  · exact pow_mul_finsum_apply_diagonal_comp_perm_of_finite f hϖ h a σ hkl
  -- if the residue field is infinite, both sums vanish unless `a` is constant
  by_cases ha : ∃ i j, a i < a j
  · obtain ⟨i, j, hij⟩ := ha
    simp_rw [apply_diagonal_mul_eq_zero_of_infinite f hϖ h hij,
      apply_diagonal_mul_eq_zero_of_infinite f hϖ h (b := fun i ↦ a (σ i)) (i := σ.symm i)
        (j := σ.symm j) (by simpa using hij)]
    simp
  · have ha (i j : m) : a i = a j :=
      le_antisymm (not_lt.1 fun h ↦ ha ⟨j, i, h⟩) (not_lt.1 fun h ↦ ha ⟨i, j, h⟩)
    have hkl' : k = l := by
      rw [Finset.sum_eq_zero fun p _ ↦ sub_eq_zero.2 (ha _ _), sub_eq_zero] at hkl
      exact_mod_cast hkl
    simp_rw [hkl', fun i ↦ ha (σ i) i]

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
  [IsFractionRing R K]

local notation "N(R)" => Subgroup.subgroupOf (integralGL R K m) (upperUnitriangularGroup m K)

/-- **Twisted Weyl invariance of the Satake transform of `GL_m`, over any coefficients.** Write
`S_f(a)` for the sum of `f (ϖ ^ a * n)` over `n ∈ N ⧸ N(R)`. If the natural numbers `k` and `l`
satisfy `k - l = ∑_{i < j} a_{σ i} - ∑_{i < j} a_i`, then `q ^ l * S_f(a ∘ σ) = q ^ k * S_f(a)`.
Here `q` need not be invertible in the coefficients. -/
theorem pow_mul_finsum_apply_diagonal_comp_perm
    (f : (integralGL R K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : R}
    (hϖ : Irreducible ϖ') (h : algebraMap R K ϖ' = ϖ) (a : m → ℤ) (σ : Equiv.Perm m) {k l : ℕ}
    (hkl : (k : ℤ) - l = ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1)) :
    (Nat.card (ResidueField R) : A) ^ l * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N(R),
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      (Nat.card (ResidueField R) : A) ^ k * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N(R),
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  -- `R` is isomorphic to the valuation subring `O` of its valuation, and `GL_m(R) = GL_m(O)`
  let v := ValuationRing.valuation R K
  have hv := ValuationRing.integers R K
  have hO := Valuation.valuationSubring.integers v
  let e : R ≃+* v.valuationSubring := hv.equivInteger.trans hO.equivInteger.symm
  have := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have hGL : integralGL R K m = integralGL v.valuationSubring K m :=
    hv.range_map_algebraMap_integer.symm.trans v.integralGL_integer_eq
  have hq : Nat.card (ResidueField R) = Nat.card (ResidueField v.valuationSubring) :=
    Nat.card_congr (ResidueField.mapEquiv e).toEquiv
  have he : algebraMap v.valuationSubring K (e ϖ') = ϖ := by
    rw [RingEquiv.trans_apply, hO.algebraMap_equivInteger_symm_apply, hv.coe_equivInteger_apply, h]
  revert f
  rw [hGL, hq]
  exact fun f ↦ pow_mul_finsum_apply_diagonal_comp_perm_valuationSubring f
    ((MulEquiv.irreducible_iff e).2 hϖ) he a σ hkl

/-- **Twisted Weyl invariance of the Satake transform of `GL_m`.** Write `S_f(a)` for the sum of
`f (ϖ ^ a * n)` over `n ∈ N ⧸ N(R)`. If `q` is a unit of the coefficients, then
`q ^ (-∑_{i < j} a_i) * S_f(a)` does not change when `a` is permuted. -/
theorem zpow_mul_finsum_apply_diagonal_comp_perm
    (f : (integralGL R K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : R}
    (hϖ : Irreducible ϖ') (h : algebraMap R K ϖ' = ϖ) {u : Aˣ}
    (hu : (u : A) = Nat.card (ResidueField R)) (a : m → ℤ) (σ : Equiv.Perm m) :
    ((u ^ (-∑ p : m × m with p.1 < p.2, a (σ p.1)) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N(R),
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      ((u ^ (-∑ p : m × m with p.1 < p.2, a p.1) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N(R),
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  set D := ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1) with hD
  rw [Finset.sum_sub_distrib] at hD
  have hD' := Int.toNat_sub_toNat_neg D
  -- both twists are multiples of the powers of `q` in the statement with natural exponents
  set c : Aˣ := u ^ (-∑ p : m × m with p.1 < p.2, a (σ p.1) - (-D).toNat)
  have hσ : u ^ (-∑ p : m × m with p.1 < p.2, a (σ p.1)) = c * u ^ (-D).toNat := by
    rw [← zpow_natCast, ← _root_.zpow_add, sub_add_cancel]
  have h1 : u ^ (-∑ p : m × m with p.1 < p.2, a p.1) = c * u ^ D.toNat := by
    rw [← zpow_natCast, ← _root_.zpow_add]
    congr 1
    linarith
  rw [hσ, h1]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, hu, mul_assoc]
  rw [pow_mul_finsum_apply_diagonal_comp_perm f hϖ h a σ hD']

/-- **Weyl invariance of the normalized Satake transform of `GL_m`.** Write `S_f(a)` for the sum of
`f (ϖ ^ a * n)` over `n ∈ N ⧸ N(R)`. If `s` is a unit of the coefficients with `s ^ 2 = q`, then
`s ^ (-∑_{i < j} (a_i - a_j)) * S_f(a)` does not change when `a` is permuted. The twist is the
square root of the modulus character of the upper triangular group at `ϖ ^ a`. -/
theorem zpow_mul_finsum_apply_diagonal_comp_perm_of_sq
    (f : (integralGL R K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : R}
    (hϖ : Irreducible ϖ') (h : algebraMap R K ϖ' = ϖ) {s : Aˣ}
    (hs : (s : A) ^ 2 = Nat.card (ResidueField R)) (a : m → ℤ) (σ : Equiv.Perm m) :
    ((s ^ (-∑ p : m × m with p.1 < p.2, (a (σ p.1) - a (σ p.2))) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N(R),
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      ((s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N(R),
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  have hparity := sum_filter_lt_sub_comp_perm_sub a σ
  rw [two_nsmul, Finset.sum_sub_distrib (fun p : m × m ↦ a (σ p.1)) fun p ↦ a p.1] at hparity
  -- both twists are the same multiple of the integral ones
  set c : Aˣ := s ^ (2 * ∑ p : m × m with p.1 < p.2, a p.1 -
    ∑ p : m × m with p.1 < p.2, (a p.1 - a p.2))
  have hσ : s ^ (-∑ p : m × m with p.1 < p.2, (a (σ p.1) - a (σ p.2))) =
      c * (s ^ 2) ^ (-∑ p : m × m with p.1 < p.2, a (σ p.1)) := by
    rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add]
    congr 1
    push_cast
    linarith
  have h1 : s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) =
      c * (s ^ 2) ^ (-∑ p : m × m with p.1 < p.2, a p.1) := by
    rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add]
    congr 1
    push_cast
    ring
  rw [hσ, h1]
  simp only [Units.val_mul, mul_assoc]
  rw [zpow_mul_finsum_apply_diagonal_comp_perm f hϖ h (u := s ^ 2) (by simpa using hs) a σ]

end Subgroup.HeckeFunctionAlgebra
