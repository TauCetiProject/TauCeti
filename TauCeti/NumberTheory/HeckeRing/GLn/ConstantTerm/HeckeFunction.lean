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
import TauCeti.Algebra.BigOperators.FiberCard
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.WeylInvariance

/-!
# Twisted Weyl invariance of the constant terms of spherical Hecke functions on `GL_m`

Let `O` be a valuation subring of a field `K` that is a discrete valuation ring with uniformizer `ϖ`
and residue field of `q` elements, let `N` be the upper unitriangular group, and let `f` be a
Hecke function of level `GL_m(O)` with values in a commutative semiring `A`. For `a : m → ℤ` put

`S_f(a) = ∑ f(ϖ ^ a n)`, the sum over `n ∈ N ⧸ N(O)`,

the coefficient at `a` of the unnormalized Satake transform of `f`. This file proves that `S_f` is
invariant under the permutations of `m` up to an explicit power of `q`: the function
`q ^ (-∑_{i < j} a_i) S_f(a)` is invariant. If `q = s ^ 2` in `A` then the function
`s ^ (-∑_{i < j} (a_i - a_j)) S_f(a)` is invariant too. Its twist is `δ_B ^ {1/2} (ϖ ^ a)`, for the
modulus character `δ_B` of the upper triangular group, so this is the Weyl invariance of the
normalized Satake transform. The integral form needs no square root of `q`.

The values of `f` are arbitrary, so the statement is reduced to one about the number of cosets `n`
at which `f(ϖ ^ a n)` takes a given nonzero value. These numbers are constant terms of an invariant
kernel with values in `ℝ≥0∞`, and `HeckeRing.GLn.prod_ennAbs_mul_tsum_kernel_comp_perm` applies.
This needs a finite residue field. If the residue field is infinite, then `Nat.card` gives `q = 0`,
but both sums vanish unless `a` is constant, so the results hold in this case too.

## Main results

* `Subgroup.HeckeFunctionAlgebra.pow_mul_finsum_apply_diagonal_comp_perm`: the invariance over any
  commutative semiring, with natural powers of `q` on both sides.
* `Subgroup.HeckeFunctionAlgebra.zpow_mul_finsum_apply_diagonal_comp_perm`: the invariance when `q`
  is a unit.
* `Subgroup.HeckeFunctionAlgebra.zpow_mul_finsum_apply_diagonal_comp_perm_of_sq`: the normalized
  form, when `q` is a square.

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
  rw [← e.tsum_eq, ← ENNReal.tsum_one]
  refine (tsum_subtype {n : upperUnitriangularGroup m K ⧸ N₀ | f (g * (n.out : GL m K)) = c}
    fun _ ↦ (1 : ℝ≥0∞)).trans (tsum_congr fun n ↦ ?_)
  rw [f.isHeckeFunction.apply_out_inv_mul, he, MulAction.Quotient.smul_mk, inv_one, one_mul,
    f.apply_out, smul_eq_mul]
  simp [Set.indicator_apply]

/-- If the residue field is infinite, a Hecke function of level `GL_m(O)` can only be nonzero at an
upper triangular matrix with diagonal `t` if the quotients of the entries of `t` are in `O`:
otherwise the left cosets of the products with the transvections over `O` would be infinitely many.
-/
private theorem inv_mul_mem_of_apply_ne_zero [Infinite (ResidueField O)]
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {g : upperTriangularGroup m K}
    (hg : f g ≠ 0) {i j : m} (hij : i ≠ j) :
    ((UpperTriangularGroup.diag g i)⁻¹ * UpperTriangularGroup.diag g j : K) ∈ O := by
  classical
  choose ρ hρ using residue_surjective (R := O)
  have hT (c : O) : transvectionUnit hij (c : K) ∈ integralGL O K m :=
    ⟨transvectionUnit hij c, map_transvectionUnit _ hij c⟩
  have := f.isHeckeFunction.finite_support.to_subtype
  obtain ⟨x, y, hxy, h⟩ : ∃ x y : ResidueField O, x ≠ y ∧
      ((transvectionUnit hij (ρ x : K) * g : GL m K) : GL m K ⧸ integralGL O K m) =
        (transvectionUnit hij (ρ y : K) * g : GL m K) := by
    obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite fun x : ResidueField O ↦
      (⟨((transvectionUnit hij (ρ x : K) * g : GL m K) : GL m K ⧸ integralGL O K m),
        by simpa [f.isHeckeFunction.mul_left _ (hT (ρ x))] using hg⟩ :
          {q : GL m K ⧸ integralGL O K m | f q.out ≠ 0})
    exact ⟨x, y, hxy, congrArg Subtype.val h⟩
  have hd : IsUnit (-ρ x + ρ y) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_neg, hρ, hρ, neg_add_eq_sub,
      sub_ne_zero]
    exact hxy.symm
  have hmem := QuotientGroup.eq.1 h
  rw [integralGL, O.map_algebraMap_eq_map_subtype] at hmem
  have hentry := ((GeneralLinearGroup.mem_range_map_subtype_iff O.toSubring).1 hmem).1 i j
  have hprod : (transvectionUnit hij (ρ x : K) * (g : GL m K))⁻¹ *
      (transvectionUnit hij (ρ y : K) * (g : GL m K)) =
        (g : GL m K)⁻¹ * transvectionUnit hij ((-ρ x + ρ y : O) : K) * (g : GL m K) := by
    push_cast
    rw [transvectionUnit_add, ← transvectionUnit_inv]
    simp [mul_assoc]
  rw [hprod, Units.val_mul, Units.val_mul, coe_transvectionUnit_eq_one_add_single, mul_add,
    mul_one, add_mul, Units.inv_mul, Matrix.add_apply, one_apply_ne hij, zero_add,
    mul_single_mul_apply, ← UpperTriangularGroup.diag_apply_val, ← Subgroup.coe_inv,
    ← UpperTriangularGroup.diag_apply_val, map_inv, Pi.inv_apply] at hentry
  convert O.mul_mem _ _ hentry (hd.unit⁻¹ : Oˣ).val.property using 1
  have hd' : ((-ρ x + ρ y : O) : K) * ((hd.unit⁻¹ : Oˣ) : O) = 1 :=
    congrArg Subtype.val hd.mul_val_inv
  linear_combination (norm := (push_cast; ring))
    -((UpperTriangularGroup.diag g i)⁻¹ : Kˣ).val * UpperTriangularGroup.diag g j * hd'

variable [IsDiscreteValuationRing O]

section Finite

variable [Finite (ResidueField O)]

/-- The absolute values of a family of powers of the uniformizer multiply to a power of `q`. -/
private theorem prod_ennAbs_zpow {ϖ : Kˣ} {ϖ' : O} (hϖ : Irreducible ϖ') (h : (ϖ' : K) = ϖ)
    {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    ∏ i ∈ s, O.ennAbs ((ϖ ^ a i : Kˣ) : K) =
      (Nat.card (ResidueField O) : ℝ≥0∞) ^ (-∑ i ∈ s, a i) := by
  rw [← map_prod, ← Units.coe_prod, Finset.prod_zpow_eq_zpow_sum, Units.val_zpow_eq_zpow_val, ← h,
    O.ennAbs_zpow hϖ]

/-- The twisted symmetry for the number of cosets at which `f` has a given nonzero value. -/
private theorem pow_mul_card_comp_perm (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ}
    {ϖ' : O} (hϖ : Irreducible ϖ') (h : (ϖ' : K) = ϖ) (a : m → ℤ) (σ : Equiv.Perm m) {k l : ℕ}
    (hkl : (k : ℤ) - l = ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1)) {c : A} (hc : c ≠ 0) :
    Nat.card (ResidueField O) ^ l * Nat.card {n : upperUnitriangularGroup m K ⧸ N₀ //
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) = c} =
      Nat.card (ResidueField O) ^ k * Nat.card {n : upperUnitriangularGroup m K ⧸ N₀ //
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) = c} := by
  classical
  have hκ (g : GL m K) (x y : GL m K ⧸ integralGL O K m) :
      (if f ((g • x).out⁻¹ * (g • y).out) = c then (1 : ℝ≥0∞) else 0) =
        if f (x.out⁻¹ * y.out) = c then 1 else 0 := by
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    simp only [MulAction.Quotient.smul_mk, f.isHeckeFunction.apply_out_inv_mul,
      f.isHeckeFunction.apply_mul_out, smul_eq_mul]
    simp [mul_assoc]
  have key := prod_ennAbs_mul_tsum_kernel_comp_perm
    (κ := fun x y ↦ if f (x.out⁻¹ * y.out) = c then 1 else 0) hκ (fun i ↦ ϖ ^ a i) σ
  simp only [Function.comp_def] at key
  have hfin (g : GL m K) :
      Finite {n : upperUnitriangularGroup m K ⧸ N₀ // f (g * (n.out : GL m K)) = c} :=
    Set.Finite.to_subtype (s := {n | f (g * (n.out : GL m K)) = c})
      ((f.finite_support_apply_mul_out _ g).subset fun n hn ↦
        Function.mem_support.2 (Eq.trans_ne hn hc))
  have h1 := hfin (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a (σ i))
  have h2 := hfin (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i)
  rw [← natCast_card_eq_tsum_kernel, ← natCast_card_eq_tsum_kernel, prod_ennAbs_zpow hϖ h,
    prod_ennAbs_zpow hϖ h _ fun p : m × m ↦ a p.1, ENat.card_eq_coe_natCard,
    ENat.card_eq_coe_natCard, ENat.toENNReal_coe, ENat.toENNReal_coe] at key
  rw [Finset.sum_sub_distrib] at hkl
  have hq0 : (Nat.card (ResidueField O) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hq := ENNReal.natCast_ne_top (Nat.card (ResidueField O))
  have := congrArg ((Nat.card (ResidueField O) : ℝ≥0∞) ^
    (l + ∑ p : m × m with p.1 < p.2, a (σ p.1)) * ·) key
  simp only [← mul_assoc, ← ENNReal.zpow_add hq0 hq] at this
  rw [add_neg_cancel_right, show l + ∑ p : m × m with p.1 < p.2, a (σ p.1) +
    -∑ p : m × m with p.1 < p.2, a p.1 = (k : ℤ) by linarith, zpow_natCast, zpow_natCast] at this
  exact_mod_cast this

/-- The twisted symmetry over any coefficients, for a finite residue field. -/
private theorem pow_mul_finsum_apply_diagonal_comp_perm_of_finite
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : O}
    (hϖ : Irreducible ϖ') (h : (ϖ' : K) = ϖ) (a : m → ℤ) (σ : Equiv.Perm m) {k l : ℕ}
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
  obtain rfl | hc := eq_or_ne c 0
  · simp
  · have := congrArg (Nat.cast (R := A)) (pow_mul_card_comp_perm f hϖ h a σ hkl hc)
    push_cast at this
    rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, this]

end Finite

/-- **Twisted Weyl invariance of the Satake transform of `GL_m`, over any coefficients.** Write
`S_f(a)` for the sum of `f (ϖ ^ a * n)` over `n ∈ N ⧸ N(O)`. If the natural numbers `k` and `l`
satisfy `k - l = ∑_{i < j} a_{σ i} - ∑_{i < j} a_i`, then `q ^ l * S_f(a ∘ σ) = q ^ k * S_f(a)`.
Here `q` need not be invertible in the coefficients. -/
theorem pow_mul_finsum_apply_diagonal_comp_perm
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : O}
    (hϖ : Irreducible ϖ') (h : (ϖ' : K) = ϖ) (a : m → ℤ) (σ : Equiv.Perm m) {k l : ℕ}
    (hkl : (k : ℤ) - l = ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1)) :
    (Nat.card (ResidueField O) : A) ^ l * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      (Nat.card (ResidueField O) : A) ^ k * ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
        f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  obtain hfin | hinf := finite_or_infinite (ResidueField O)
  · exact pow_mul_finsum_apply_diagonal_comp_perm_of_finite f hϖ h a σ hkl
  -- if the residue field is infinite, both sums vanish unless `a` is constant
  have hzero (b : m → ℤ) {i j : m} (hb : b i < b j) (n : upperUnitriangularGroup m K ⧸ N₀) :
      f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ b i) * (n.out : GL m K)) = 0 := by
    by_contra hne
    have hn := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup n.out.property
    let g : upperTriangularGroup m K := UpperTriangularGroup.diagonalHom (fun i ↦ ϖ ^ b i) * ⟨_, hn⟩
    have hg : UpperTriangularGroup.diag g = fun i ↦ ϖ ^ b i := by
      rw [map_mul, UpperTriangularGroup.diag_diagonalHom,
        (UpperTriangularGroup.diag_eq_one_iff (g := ⟨_, hn⟩)).2 n.out.property, mul_one]
    have hmem := inv_mul_mem_of_apply_ne_zero f (g := g)
      (by simpa [g, UpperTriangularGroup.coe_diagonalHom] using hne) (i := j) (j := i)
      (fun hij ↦ hb.ne (congrArg b hij.symm))
    rw [hg, ← O.valuation_le_one_iff, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_add,
      Units.val_zpow_eq_zpow_val, map_zpow₀, ← h, neg_add_eq_sub] at hmem
    have hlt := (O.valuation_lt_one_iff ϖ').1 hϖ.not_isUnit
    have h0 : 0 < O.valuation (ϖ' : K) := by simpa [pos_iff_ne_zero] using hϖ.ne_zero
    exact hmem.not_gt (one_lt_zpow_of_neg₀ h0 hlt (sub_neg.2 hb))
  by_cases ha : ∃ i j, a i < a j
  · obtain ⟨i, j, hij⟩ := ha
    simp_rw [hzero a hij, hzero (fun i ↦ a (σ i)) (i := σ.symm i) (j := σ.symm j)
      (by simpa using hij)]
    simp
  · have ha (i j : m) : a i = a j :=
      le_antisymm (not_lt.1 fun h ↦ ha ⟨j, i, h⟩) (not_lt.1 fun h ↦ ha ⟨i, j, h⟩)
    have hkl' : k = l := by
      rw [Finset.sum_eq_zero fun p _ ↦ sub_eq_zero.2 (ha _ _), sub_eq_zero] at hkl
      exact_mod_cast hkl
    simp_rw [hkl', fun i ↦ ha (σ i) i]

/-- **Twisted Weyl invariance of the Satake transform of `GL_m`.** Write `S_f(a)` for the sum of
`f (ϖ ^ a * n)` over `n ∈ N ⧸ N(O)`. If `q` is a unit of the coefficients, then
`q ^ (-∑_{i < j} a_i) * S_f(a)` does not change when `a` is permuted. -/
theorem zpow_mul_finsum_apply_diagonal_comp_perm
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : O}
    (hϖ : Irreducible ϖ') (h : (ϖ' : K) = ϖ) {u : Aˣ}
    (hu : (u : A) = Nat.card (ResidueField O)) (a : m → ℤ) (σ : Equiv.Perm m) :
    ((u ^ (-∑ p : m × m with p.1 < p.2, a (σ p.1)) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      ((u ^ (-∑ p : m × m with p.1 < p.2, a p.1) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  set D := ∑ p : m × m with p.1 < p.2, (a (σ p.1) - a p.1) with hD
  have key := congrArg (((u ^ (-∑ p : m × m with p.1 < p.2, a (σ p.1) - (-D).toNat) : Aˣ) : A) * ·)
    (pow_mul_finsum_apply_diagonal_comp_perm f hϖ h a σ (Int.toNat_sub_toNat_neg D))
  simp only [← hu, ← Units.val_pow_eq_pow_val, ← mul_assoc, ← Units.val_mul, ← zpow_natCast,
    ← _root_.zpow_add] at key
  rw [Finset.sum_sub_distrib] at hD
  have hD' := Int.toNat_sub_toNat_neg D
  convert key using 4
  · ring
  · linarith

/-- **Weyl invariance of the normalized Satake transform of `GL_m`.** Write `S_f(a)` for the sum of
`f (ϖ ^ a * n)` over `n ∈ N ⧸ N(O)`. If `s` is a square root of `q` in the coefficients, then
`s ^ (-∑_{i < j} (a_i - a_j)) * S_f(a)` does not change when `a` is permuted. The twist is the
square root of the modulus character of the upper triangular group at `ϖ ^ a`. -/
theorem zpow_mul_finsum_apply_diagonal_comp_perm_of_sq
    (f : (integralGL O K m).HeckeFunctionAlgebra A) {ϖ : Kˣ} {ϖ' : O}
    (hϖ : Irreducible ϖ') (h : (ϖ' : K) = ϖ) {s : Aˣ}
    (hs : (s : A) ^ 2 = Nat.card (ResidueField O)) (a : m → ℤ) (σ : Equiv.Perm m) :
    ((s ^ (-∑ p : m × m with p.1 < p.2, (a (σ p.1) - a (σ p.2))) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a (σ i)) * (n.out : GL m K)) =
      ((s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) : Aˣ) : A) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸ N₀,
          f (GeneralLinearGroup.diagonal (fun i ↦ ϖ ^ a i) * (n.out : GL m K)) := by
  have key := congrArg (((s ^ (∑ p : m × m with p.1 < p.2, (a p.1 + a p.2)) : Aˣ) : A) * ·)
    (zpow_mul_finsum_apply_diagonal_comp_perm f hϖ h (u := s ^ 2) (by simpa using hs) a σ)
  let _ : LocallyFiniteOrderTop m :=
    .ofIci m (fun a ↦ Finset.univ.filter (a ≤ ·)) fun _ _ ↦ by simp
  have hpairs (F : m → m → ℤ) :
      ∑ p : m × m with p.1 < p.2, F p.1 p.2 = ∑ i, ∑ j ∈ Finset.Ioi i, F i j :=
    Finset.sum_finset_product' _ _ _ fun p ↦ by simp
  have hsymm := (hpairs fun i j ↦ a (σ i) + a (σ j)).trans <|
    (sum_sum_Ioi_comp_perm (fun i j ↦ a i + a j) σ fun i j ↦ add_comm _ _).trans
      (hpairs fun i j ↦ a i + a j).symm
  simp only [← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_mul,
    ← _root_.zpow_add] at key
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at key hsymm ⊢
  convert key using 4
  · push_cast
    linarith
  · push_cast
    ring

end Subgroup.HeckeFunctionAlgebra
