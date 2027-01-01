/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Comparable
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RationalWeylGroup
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup

/-!
# The dominance order on coweights and weights of the general linear group

A cocharacter of the diagonal torus of `GL_(n+1)` is an integer tuple `μ = (μ₀, …, μₙ)`. For the
standard base `e_i - e_(i+1)` of `TauCeti.GeneralLinear.diagonalRootBase`, the coroot order
`ν ≤ μ` of a general reductive group says that `μ - ν` is a sum of simple coroots with natural
coefficients (`RootPairing.rootLE` for the flipped root datum and base). For `GL_(n+1)` this is
the classical partial-sum order: `μ` and `ν` have the same total degree and every leading partial
sum of `ν` is at most the corresponding one of `μ`, which is `TauCeti.Dominates ν μ` on the
underlying tuples. This identifies the order on coweights that bounds affine Schubert varieties
with the elementary partial-sum test.

For instance `(1, 1) ≤ (2, 0)`, whose difference is the simple coroot `(1, -1)`, while
`(1, 0)` and `(2, 0)` are incomparable since their totals differ. For `GL_1` the order is
equality (`TauCeti.dominates_iff_eq_fin_one`).

The same partial-sum order on the characters `x = (x₀, …, xₙ₋₁)` of the diagonal torus of `GLₙ` is
detected by the character–cocharacter pairing: `y` lies below `x` as soon as `⟨x, ψ⟩ ≤ ⟨y, ψ⟩` for
every cocharacter `ψ : t ↦ diag(t ^ ψ₀, …, t ^ ψₙ₋₁)` with `ψ₀ ≤ ⋯ ≤ ψₙ₋₁`. The scalar cocharacters
and their inverses compare the total degrees, and the cocharacter with exponents
`(-1, …, -1, 0, …, 0)` compares the leading partial sums.

On the rational weights of `GL₂`, the order of the cone of nonnegative rational multiples of the
simple root `e₀ - e₁` (`RootPairing.rootConeLE`) is read off from two cocharacters: `s ≤ s'`
exactly when `s` and `s'` have the same pairing with the cocharacter `(1, 1)` of the scalar
matrices, their central component, and the pairing of `s` with the cocharacter `(1, 0)`,
`t ↦ diag(t, 1)`, is at most that of `s'`. On an integral weight `x` these two pairings are
`x₀ + x₁` and `x₀`. Agreement on the coroots does not suffice: `(0, 0)`
and `(1, 1)` both take the value `0` on every coroot, but they are incomparable, as their central
components `0` and `2` differ.

## Main results

* `TauCeti.GeneralLinear.mem_dominantChamber_flip_diagonalRootBase_iff`: the dominant coweights of
  `GL_(n+1)` are the decreasing tuples, and
  `TauCeti.GeneralLinear.mem_dominantChamber_diagonalRootBase_iff`: so are the dominant characters.
* `TauCeti.GeneralLinear.dominates_iff_rootLE_flip`: the partial-sum dominance order on the
  coweights of `GL_(n+1)` is the coroot order of the standard base.
* `TauCeti.GeneralLinear.comp_perm_mem_saturatedSet_iff`: permuting the entries of a coweight
  of `GLₙ` does not affect membership in a saturated set for the coroot order.
* `TauCeti.GeneralLinear.dominantRepresentative_flip_diagonalRootBase`: the dominant representative
  of a cocharacter of `GL_(n+1)` sorts the coordinates.
* `TauCeti.GeneralLinear.majorizes_iff_ratLE_dominantRepresentative`: majorization is the dominance
  order of the dominant representatives.
* `TauCeti.GeneralLinear.dominates_of_forall_pairing_le`: the partial-sum dominance order on the
  characters of the diagonal torus of `GLₙ` is detected by pairing with the cocharacters with
  weakly increasing exponents.
* `TauCeti.GeneralLinear.rootConeLE_one_iff`: cone dominance on the rational weights of `GL₂`
  compares the central components and the pairings with `(1, 0)`.
* `TauCeti.GeneralLinear.forall_coroot'_eq_and_incompRel_integralWeight_zero_zero_one_one`:
  `(0, 0)` and `(1, 1)` agree on every coroot but are incomparable.

## References

* M. Rapoport, *A positivity property of the Satake isomorphism*, Manuscripta Math. 101 (2000),
  153–166, §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VI.2.
-/

public section

namespace TauCeti.GeneralLinear

open RootPairing

universe u

/-- **The dominant cocharacters of `GL_(n+1)` are the decreasing tuples**, for the standard base
`e_i - e_(i+1)`. -/
theorem mem_dominantChamber_flip_diagonalRootBase_iff {n : ℕ} {x : ULift.{u} (Fin (n + 1)) → ℤ} :
    x ∈ dominantChamber (diagonalRootDatum.{u} (n + 1)).flip (diagonalRootBase n).flip ↔
      Antitone fun i ↦ x (.up i) := by
  simp only [mem_dominantChamber_flip_iff, diagonalRootDatum_root'_apply,
    mem_diagonalRootBase_support, Fin.antitone_iff_succ_le, forall_exists_index,
    forall_apply_eq_imp_iff]
  simp

/-- **The dominant characters of the diagonal torus of `GL_(n+1)` are the decreasing tuples**, for
the standard base `e_i - e_(i+1)`. -/
theorem mem_dominantChamber_diagonalRootBase_iff {n : ℕ} {x : ULift.{u} (Fin (n + 1)) →₀ ℤ} :
    x ∈ dominantChamber (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n) ↔
      Antitone fun i ↦ x (.up i) := by
  simp only [mem_dominantChamber, diagonalRootDatum_coroot'_apply, mem_diagonalRootBase_support,
    Fin.antitone_iff_succ_le, forall_exists_index, forall_apply_eq_imp_iff]
  simp

/-- **The dominance order on the coweights of `GL_(n+1)` is the coroot order.** A coweight `ν` of
the diagonal torus lies below `μ` for the standard base, that is, `μ - ν` is a sum of the simple
coroots `e_i - e_(i+1)` with natural coefficients, exactly when `μ` and `ν` have the same total
degree and every leading partial sum of `ν` is at most that of `μ`. -/
theorem dominates_iff_rootLE_flip {n : ℕ} {ν μ : ULift.{u} (Fin (n + 1)) → ℤ} :
    Dominates (fun i ↦ ν (ULift.up i)) (fun i ↦ μ (ULift.up i)) ↔
      (diagonalRootDatum.{u} (n + 1)).flip.rootLE (diagonalRootBase.{u} n).flip ν μ := by
  rw [dominates_iff_exists_nat_sub_eq_sum, rootLE_iff_sub_mem_posRootCone,
    mem_posRootCone_iff_exists_nat_of_bijOn _ (diagonalRootBase n).flip
      (bijOn_diagonalSimpleRootIndex n)]
  refine exists_congr fun c ↦ ?_
  have hcoroot : ∑ i, c i • (diagonalRootDatum.{u} (n + 1)).flip.root
      (diagonalSimpleRootIndex n i) = fun j ↦ (∑ i, c i •
        (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ)) j.down := by
    funext ⟨j⟩
    simp only [RootPairing.flip_root, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg _ (diagonalRootDatum_coroot_diagonalSimpleRootIndex_apply n i j)
  rw [hcoroot]
  exact ⟨fun h ↦ funext fun j ↦ congrFun h j.down, fun h ↦ funext fun j ↦ congrFun h (ULift.up j)⟩

/-- **Permuting the entries of a coweight of `GLₙ` does not affect membership in a saturated
set.** -/
@[simp]
theorem comp_perm_mem_saturatedSet_iff {n : ℕ} {b : (diagonalRootDatum.{u} n).flip.Base}
    {μ lam : ULift.{u} (Fin n) → ℤ} (σ : Equiv.Perm (ULift.{u} (Fin n))) :
    lam ∘ σ ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ ↔
      lam ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ := by
  obtain ⟨w, hw⟩ := comp_perm_mem_orbit lam σ
  exact hw ▸ weylGroup_smul_mem_saturatedSet_iff w

/-- **The dominant representative of a cocharacter** of `GL_(n+1)` for the standard base is obtained
by sorting the coordinates in decreasing order. -/
theorem dominantRepresentative_flip_diagonalRootBase {n : ℕ} (x : ULift.{u} (Fin (n + 1)) → ℤ) :
    (diagonalRootDatum.{u} (n + 1)).flip.dominantRepresentative (diagonalRootBase n).flip x =
      fun i ↦ x (.up (Tuple.sortDesc (fun j ↦ x (.up j)) i.down)) := by
  have h : (fun i ↦ x (.up (Tuple.sortDesc (fun j ↦ x (.up j)) i.down))) =
      x ∘ Equiv.ulift.symm.permCongr (Tuple.sortDesc fun j ↦ x (.up j)) := by
    ext i
    simp [Equiv.permCongr_apply]
  refine (eq_dominantRepresentative_iff.mpr ⟨h ▸ comp_perm_mem_orbit x _, ?_⟩).symm
  rw [mem_dominantChamber_flip_diagonalRootBase_iff]
  simpa only [Function.comp_def] using Tuple.antitone_sortDesc fun j ↦ x (.up j)

/-- **Majorization is the dominance order of the dominant representatives**: a cocharacter `y` of
`GL_(n+1)` majorizes `x` exactly when the difference of their dominant representatives is a
combination of simple coroots with nonnegative rational coefficients. -/
theorem majorizes_iff_ratLE_dominantRepresentative {n : ℕ} {x y : ULift.{u} (Fin (n + 1)) → ℤ} :
    Majorizes (fun i ↦ x (.up i)) (fun i ↦ y (.up i)) ↔
      (diagonalRootBase n).flip.RatLE
        ((diagonalRootDatum.{u} (n + 1)).flip.dominantRepresentative (diagonalRootBase n).flip x)
        ((diagonalRootDatum.{u} (n + 1)).flip.dominantRepresentative
          (diagonalRootBase n).flip y) := by
  rw [← Base.rootLE_iff_ratLE, ← dominates_iff_rootLE_flip, majorizes_iff_dominates,
    dominantRepresentative_flip_diagonalRootBase, dominantRepresentative_flip_diagonalRootBase]
  simp only [Function.comp_def]

/-- **The dominance order on the characters of the diagonal torus of `GLₙ` is detected by the
cocharacters with weakly increasing exponents.** Let `x = (x₀, …, xₙ₋₁)` and `y` be characters
of the diagonal torus with `⟨x, ψ⟩ ≤ ⟨y, ψ⟩` for every cocharacter
`ψ : t ↦ diag(t ^ ψ₀, …, t ^ ψₙ₋₁)` with `ψ₀ ≤ ⋯ ≤ ψₙ₋₁`. Then `x` and `y` have the same
total degree and `y₀ + ⋯ + yⱼ₋₁ ≤ x₀ + ⋯ + xⱼ₋₁` for every `j`. -/
theorem dominates_of_forall_pairing_le {n : ℕ} {x y : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (h : ∀ ψ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ,
      (Monotone fun a : Fin n ↦ SplitTorus.cocharEquiv ψ (ULift.up a)) →
        DiagonalizableGroup.pairing x ψ ≤ DiagonalizableGroup.pairing y ψ) :
    Dominates (fun a ↦ y.toAdd (ULift.up a)) fun a ↦ x.toAdd (ULift.up a) := by
  -- The pairing with `t ↦ diag(t ^ c₀, …, t ^ cₙ₋₁)` is `∑ₐ xₐ cₐ`.
  have hc (c : Fin n → ℤ) (hc : Monotone c) :
      ∑ a, x.toAdd (ULift.up a) * c a ≤ ∑ a, y.toAdd (ULift.up a) * c a := by
    have hψ := h (SplitTorus.cocharEquiv.symm fun a ↦ c a.down)
      (by simpa only [Equiv.apply_symm_apply] using hc)
    rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, SplitTorus.pairing_ofAdd_cocharEquiv_symm,
      SplitTorus.pairing_ofAdd_cocharEquiv_symm] at hψ
    exact (Equiv.sum_comp Equiv.ulift fun a ↦ x.toAdd (ULift.up a) * c a).symm.trans_le
      (hψ.trans_eq (Equiv.sum_comp Equiv.ulift fun a ↦ y.toAdd (ULift.up a) * c a))
  refine dominates_iff_forall_prefixSum_le.mpr ⟨le_antisymm ?_ ?_, fun j ↦ ?_⟩
  · -- The scalar matrices `t ↦ diag(t, …, t)` compare the total degrees,
    simpa only [mul_one] using hc (fun _ ↦ 1) monotone_const
  · -- as do their inverses `t ↦ diag(t⁻¹, …, t⁻¹)`.
    simpa only [mul_neg, mul_one, Finset.sum_neg_distrib, neg_le_neg_iff]
      using hc (fun _ ↦ -1) monotone_const
  · -- The cocharacter `t ↦ diag(t⁻¹, …, t⁻¹, 1, …, 1)` with `j` entries `t⁻¹` compares the sums
    -- of the first `j` coordinates.
    have hj := hc (fun a ↦ if a.val < j then -1 else 0) fun a b hab ↦ by
      dsimp only
      split_ifs with ha hb hb
      exacts [le_rfl, neg_one_lt_zero.le,
        absurd ((Fin.le_iff_val_le_val.mp hab).trans_lt hb) ha, le_rfl]
    simpa only [prefixSum_def, mul_ite, mul_neg, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.sum_neg_distrib, neg_le_neg_iff] using hj

/-! ### Cone dominance on the rational weights of `GL₂` -/

open scoped TensorProduct

/-- The pairing of a weight `x` of `GL₂` with the cocharacter `(1, 1)` of the scalar matrices, its
central component, is `x₀ + x₁`. -/
theorem toLinearMap_integralWeight_one_tmul_one (x : Fin 2 → ℤ) :
    (rationalRootPairing.{u} 1).toLinearMap (integralWeight x) (1 ⊗ₜ 1) = x 0 + x 1 := by
  rw [toLinearMap_integralWeight_tmul]
  simp [Fin.sum_univ_succ]

/-- The pairing of a weight `x` of `GL₂` with the cocharacter `(1, 0)`, `t ↦ diag(t, 1)`, is
`x₀`. -/
theorem toLinearMap_integralWeight_one_tmul_single_zero (x : Fin 2 → ℤ) :
    (rationalRootPairing.{u} 1).toLinearMap (integralWeight x)
      (1 ⊗ₜ Pi.single (ULift.up 0) 1) = x 0 := by
  rw [toLinearMap_integralWeight_tmul]
  simp [Pi.single_apply]

/-- **Cone dominance on the rational weights of `GL₂`**: `s ≤ s'` exactly when `s` and `s'` have the
same central component, their pairing with the cocharacter `(1, 1)` of the scalar matrices, and the
pairing of `s` with the cocharacter `(1, 0)`, `t ↦ diag(t, 1)`, is at most that of `s'`. Both
cocharacters are nonnegative on the simple root `e₀ - e₁`, and the first vanishes on it. -/
theorem rootConeLE_one_iff (s s' : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    (rationalRootPairing.{u} 1).rootConeLE (rationalRootBase 1) s s' ↔
      (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) =
          (rationalRootPairing.{u} 1).toLinearMap s' (1 ⊗ₜ 1) ∧
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) ≤
          (rationalRootPairing.{u} 1).toLinearMap s' (1 ⊗ₜ Pi.single (ULift.up 0) 1) := by
  constructor
  · intro h
    refine ⟨toLinearMap_apply_eq_of_rootConeLE _ _ h fun i hi ↦ ?_,
      toLinearMap_apply_le_of_rootConeLE _ _ h fun i hi ↦ ?_⟩ <;>
    · rw [support_rationalRootBase_one, Finset.mem_singleton] at hi
      rw [hi, root'_tmul]
      simp
  · rintro ⟨h₁, h₂⟩
    obtain ⟨c, rfl⟩ := exists_eq_sum_smul_integralWeight_single s
    obtain ⟨c', rfl⟩ := exists_eq_sum_smul_integralWeight_single s'
    -- In coordinates, `h₁` and `h₂` read `c₀ + c₁ = c'₀ + c'₁` and `c₀ ≤ c'₀`,
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      toLinearMap_integralWeight_one_tmul_one, toLinearMap_integralWeight_one_tmul_single_zero]
      at h₁ h₂
    norm_num [Pi.single_apply] at h₁ h₂
    -- so `s' - s = (c'₀ - c₀) (e₀ - e₁)` is a nonnegative multiple of the simple root.
    refine (rootConeLE_iff_exists_nonneg _ _).2 ⟨fun _ ↦ c' 0 - c 0, fun _ _ ↦ by linarith, ?_⟩
    have hα : integralWeight.{u} ![1, -1] =
        integralWeight (Pi.single 0 1) - integralWeight (Pi.single 1 1) := by
      rw [← map_sub]
      congr 1
      funext a
      fin_cases a <;> simp
    rw [support_rationalRootBase_one, Finset.sum_singleton, root_diagonalSimpleRootIndex_one, hα]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one]
    rw [show c' 1 = c 0 + c 1 - c' 0 by linarith]
    module

/-- **Agreement on the coroots does not make weights comparable**: the weights `(0, 0)` and
`(1, 1)` of `GL₂` take the same value `0` on every coroot, but neither lies below the other in
cone dominance, as their central components `0` and `2` differ. -/
theorem forall_coroot'_eq_and_incompRel_integralWeight_zero_zero_one_one :
    (∀ p, (rationalRootPairing.{u} 1).coroot' p (integralWeight ![0, 0]) =
        (rationalRootPairing.{u} 1).coroot' p (integralWeight ![1, 1])) ∧
      IncompRel ((rationalRootPairing.{u} 1).rootConeLE (rationalRootBase 1))
        (integralWeight ![0, 0]) (integralWeight ![1, 1]) := by
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · -- Both weights are constant, so they pair to `0` with every coroot `e_i - e_j`.
    obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, -⟩ := p
    rw [coroot'_integralWeight, coroot'_integralWeight]
    fin_cases i <;> fin_cases j <;> simp
  all_goals
    rw [rootConeLE_one_iff, toLinearMap_integralWeight_one_tmul_one,
      toLinearMap_integralWeight_one_tmul_one, toLinearMap_integralWeight_one_tmul_single_zero,
      toLinearMap_integralWeight_one_tmul_single_zero]
    norm_num

end TauCeti.GeneralLinear
