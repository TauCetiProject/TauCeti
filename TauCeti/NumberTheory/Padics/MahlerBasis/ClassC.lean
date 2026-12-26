/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Functions of class `C^r` on `ℤ_p`

Let `E` be a complete ultrametric normed `ℤ_p`-module. By Mahler's theorem
(`PadicInt.mahlerEquiv`) a continuous function `f : ℤ_p → E` is the sum of its Mahler series
`∑ₙ (x choose n) • aₙ(f)`, where the Mahler coefficients `aₙ(f) = Δⁿ f (0)` tend to zero, and
`‖f‖ = supₙ ‖aₙ(f)‖`.

Write `ℓ(n)` for the number of base-`p` digits of `n` (so `ℓ(0) = 0`). For a real `r ≥ 0`, a
continuous function `f` is *of class `C^r`* when its Mahler coefficients decay faster than
`p ^ (-r ℓ(n))`:

`p ^ (r ℓ(n)) ‖aₙ(f)‖ → 0`, that is, `v_p(aₙ(f)) - r ℓ(n) → +∞`.

These functions form the space `TauCeti.ClassC p E r`, normed by

`‖f‖_{C^r} = supₙ p ^ (r ℓ(n)) ‖aₙ(f)‖`,

which is Colmez's valuation `v_{C^r}(f) = infₙ (v_p(aₙ(f)) - r ℓ(n))` written multiplicatively.
Colmez defines `C^r` by Taylor expansions of order `⌊r⌋` with remainders that are `o(p^(-rh))` on
the discs of radius `p⁻ʰ`, and proves that this is equivalent to the decay condition on Mahler
coefficients used here (Colmez, Theorem I.5.14); that equivalence is not formalized here.

The space `C^r(ℤ_p, E)` is a Banach space with an ultrametric norm. The Mahler terms
`x ↦ (x choose n) • a` are of class `C^r` with norm `p ^ (r ℓ(n)) ‖a‖`, and the Mahler series of a
function of class `C^r` converges to it in the `C^r` norm, so the polynomial functions are dense in
`C^r(ℤ_p, E)`. The condition becomes stronger as `r` grows: `C^s ⊆ C^r` for `r ≤ s`, contractively,
and `C^0` is the space of all continuous functions, isometrically.

Dually, for a complete ultrametric field `K`, a continuous linear map `L` from `C^r(ℤ_p, K)` to a
Hausdorff topological `K`-module `F` is determined by its *moments* `bₙ = L(x ↦ (x choose n))`: it
takes the value `∑ₙ aₙ(f) • bₙ` on `f`. When `F` is an ultrametric normed space, the norm of `L`
is `supₙ ‖bₙ‖ / p ^ (r ℓ(n))`, and, when `F` is moreover complete, every sequence with
`‖bₙ‖ = O(p ^ (r ℓ(n)))` is the sequence of moments of a continuous linear map. For `F = K` this is
the form in which the distributions of order `r` are identified with the dual of `C^r`.

## Main definitions

* `TauCeti.ClassC.weight p r n`: the weight `p ^ (r ℓ(n))`.
* `TauCeti.ClassC p E r`: the functions `ℤ_p → E` of class `C^r`, a complete ultrametric normed
  group, and a normed space over every normed field acting boundedly on `E`.
* `TauCeti.ClassC.toContinuousMapCLM S`: the inclusion `C^r(ℤ_p, E) → C(ℤ_p, E)`.
* `TauCeti.ClassC.ofLE S`: the inclusion `C^s(ℤ_p, E) → C^r(ℤ_p, E)` for `r ≤ s`.
* `TauCeti.ClassC.zeroLinearIsometryEquiv S`: `C^0(ℤ_p, E) ≃ C(ℤ_p, E)`.
* `TauCeti.ClassC.mahlerTerm r a n`: the Mahler term `x ↦ (x choose n) • a` as a function of
  class `C^r`.
* `TauCeti.ClassC.ofMahlerMoments r b hb`: the continuous linear map on `C^r(ℤ_p, K)` with
  moments `bₙ`, when `‖bₙ‖ = O(p ^ (r ℓ(n)))`.

## Main results

* `TauCeti.ClassC.range_toContinuousMap`: a continuous function is of class `C^r` exactly when
  `p ^ (r ℓ(n)) ‖aₙ(f)‖ → 0`.
* `TauCeti.ClassC.norm_le_iff`: `‖f‖_{C^r} ≤ C` exactly when `p ^ (r ℓ(n)) ‖aₙ(f)‖ ≤ C` for all
  `n`.
* `TauCeti.ClassC.norm_toContinuousMap_le`: the sup norm is at most the `C^r` norm.
* `TauCeti.ClassC.norm_mahlerTerm` and `TauCeti.ClassC.hasSum_mahlerTerm`: the Mahler terms have
  norm `p ^ (r ℓ(n)) ‖a‖`, and the Mahler series converges in `C^r`.
* `TauCeti.ClassC.hasSum_mahlerEquiv_smul_apply_mahlerTerm`: a continuous linear map on
  `C^r(ℤ_p, K)` is the series of the Mahler coefficients against its moments.
* `TauCeti.ClassC.opNorm_eq_iSup_norm_apply_mahlerTerm_div_weight`: its norm is
  `supₙ ‖bₙ‖ / p ^ (r ℓ(n))`.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.5.1 and
  Theorem I.5.14.
-/

public noncomputable section

open Filter Topology PadicInt
open scoped NNReal ZeroAtInfty

namespace TauCeti

namespace ClassC

section Weight

variable {p : ℕ}

variable (p) in
/-- The weight `p ^ (r ℓ(n))` of the `n`-th Mahler coefficient in the `C^r` norm, where `ℓ(n)` is
the number of base-`p` digits of `n`. -/
def weight (r : ℝ≥0) (n : ℕ) : ℝ :=
  (p : ℝ) ^ ((r : ℝ) * (p.digits n).length)

theorem weight_def (r : ℝ≥0) (n : ℕ) :
    weight p r n = (p : ℝ) ^ ((r : ℝ) * (p.digits n).length) :=
  (rfl)

@[simp]
theorem weight_zero_left (n : ℕ) : weight p 0 n = 1 := by
  simp [weight]

@[simp]
theorem weight_one_left (n : ℕ) : weight p 1 n = (p : ℝ) ^ (p.digits n).length := by
  simp [weight]

variable [hp : Fact p.Prime]

theorem one_le_weight (r : ℝ≥0) (n : ℕ) : 1 ≤ weight p r n :=
  Real.one_le_rpow (by exact_mod_cast hp.out.one_lt.le) (by positivity)

theorem weight_pos (r : ℝ≥0) (n : ℕ) : 0 < weight p r n :=
  zero_lt_one.trans_le (one_le_weight r n)

theorem weight_le_weight {r s : ℝ≥0} (hrs : r ≤ s) (n : ℕ) : weight p r n ≤ weight p s n :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hrs) (Nat.cast_nonneg _))

/-- The weight `p ^ (r ℓ(n))` increases with `n`, since `ℓ(n)` does. -/
theorem weight_monotone (r : ℝ≥0) : Monotone (weight p r) := fun m n hmn ↦
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le) <|
    mul_le_mul_of_nonneg_left (by
      exact_mod_cast (Nat.digits_length_le_iff hp.out.one_lt m).2
        (hmn.trans_lt (Nat.lt_base_pow_length_digits hp.out.one_lt))) r.coe_nonneg

/-- The weights are multiplicative in the order:
`p ^ ((r + s) ℓ(n)) = p ^ (r ℓ(n)) p ^ (s ℓ(n))`. -/
theorem weight_add (r s : ℝ≥0) (n : ℕ) : weight p (r + s) n = weight p r n * weight p s n := by
  rw [weight, weight, weight, NNReal.coe_add, add_mul,
    Real.rpow_add (by exact_mod_cast hp.out.pos)]

/-- Dividing by `m` costs at most `p ^ (ℓ(m) - 1)`: `p ‖1 / m‖ ≤ p ^ ℓ(m)`. -/
theorem natCast_mul_norm_inv_natCast_le_weight_one (m : ℕ) :
    (p : ℝ) * ‖(m : ℚ_[p])⁻¹‖ ≤ weight p 1 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.out.ne_one
  have hu' : ‖(u : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hu)
  have hv : v + 1 ≤ (p.digits (p ^ v * u)).length :=
    (Nat.lt_digits_length_iff hp.out.one_lt _).2
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h ↦ hu (h ▸ dvd_zero p)))
  simpa [hu', ← pow_succ'] using
    pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le : (1 : ℝ) ≤ p) hv

end Weight

end ClassC

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- **Functions of class `C^r`** on `ℤ_p` with values in a complete ultrametric normed
`ℤ_p`-module `E`: the continuous functions whose Mahler coefficients `aₙ` satisfy
`p ^ (r ℓ(n)) ‖aₙ‖ → 0`, where `ℓ(n)` is the number of base-`p` digits of `n`. -/
structure ClassC (E : Type*) [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
    [IsUltrametricDist E] [CompleteSpace E] (r : ℝ≥0) where
  /-- The underlying continuous function. -/
  toContinuousMap : C(ℤ_[p], E)
  /-- The weighted Mahler coefficients tend to zero. -/
  tendsto_weight_mul_norm_mahlerEquiv' :
    Tendsto (fun n ↦ ClassC.weight p r n * ‖mahlerEquiv E toContinuousMap n‖) atTop (𝓝 0)

namespace ClassC

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E] {r s : ℝ≥0}

/-! ### Functions of class `C^r` as functions -/

theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : ClassC p E r → C(ℤ_[p], E)) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ (rfl : f = g)
  rfl

instance : FunLike (ClassC p E r) ℤ_[p] E where
  coe f := f.toContinuousMap
  coe_injective _ _ h := toContinuousMap_injective (ContinuousMap.coe_injective h)

instance : ContinuousMapClass (ClassC p E r) ℤ_[p] E where
  map_continuous f := f.toContinuousMap.continuous

@[simp]
theorem coe_toContinuousMap (f : ClassC p E r) : ⇑f.toContinuousMap = f :=
  (rfl)

@[simp]
theorem coe_mk (f : C(ℤ_[p], E))
    (hf : Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E f n‖) atTop (𝓝 0)) :
    ⇑(⟨f, hf⟩ : ClassC p E r) = f :=
  (rfl)

@[ext]
theorem ext {f g : ClassC p E r} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- The weighted Mahler coefficients `p ^ (r ℓ(n)) ‖aₙ(f)‖` of a function of class `C^r` tend to
zero. -/
theorem tendsto_weight_mul_norm_mahlerEquiv (f : ClassC p E r) :
    Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖) atTop (𝓝 0) :=
  f.tendsto_weight_mul_norm_mahlerEquiv'

/-- For every `ε > 0`, the weighted Mahler coefficients `p ^ (r ℓ(n)) ‖aₙ(f)‖` of a function of
class `C^r` are eventually smaller than `ε`. -/
theorem exists_weight_mul_norm_mahlerEquiv_lt (f : ClassC p E r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖ < ε :=
  eventually_atTop.1 (f.tendsto_weight_mul_norm_mahlerEquiv.eventually (gt_mem_nhds hε))

/-- A continuous function `f : ℤ_p → E` underlies a function of class `C^r` exactly when its
Mahler coefficients satisfy `p ^ (r ℓ(n)) ‖aₙ(f)‖ → 0`. -/
theorem range_toContinuousMap :
    Set.range (toContinuousMap : ClassC p E r → C(ℤ_[p], E)) =
      {f | Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E f n‖) atTop (𝓝 0)} := by
  ext f
  exact ⟨by rintro ⟨g, rfl⟩; exact g.tendsto_weight_mul_norm_mahlerEquiv, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

/-! ### The vector space structure -/

section Algebra

/-- A continuous function whose Mahler coefficients are dominated by a multiple of those of a
function of class `C^r` is of class `C^r`. -/
theorem tendsto_weight_mul_norm_mahlerEquiv_of_le_mul {f g : C(ℤ_[p], E)} (C : ℝ)
    (hf : Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E f n‖) atTop (𝓝 0))
    (h : ∀ n, ‖mahlerEquiv E g n‖ ≤ C * ‖mahlerEquiv E f n‖) :
    Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E g n‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ mul_nonneg (weight_pos r n).le (norm_nonneg _)) (fun n ↦ ?_)
    (by simpa using hf.const_mul C)
  calc weight p r n * ‖mahlerEquiv E g n‖
      ≤ weight p r n * (C * ‖mahlerEquiv E f n‖) :=
        mul_le_mul_of_nonneg_left (h n) (weight_pos r n).le
    _ = C * (weight p r n * ‖mahlerEquiv E f n‖) := by ring

/-- A continuous function whose Mahler coefficients are dominated by the sum of those of two
functions of class `C^r` is of class `C^r`. -/
theorem tendsto_weight_mul_norm_mahlerEquiv_of_le_add {f₁ f₂ g : C(ℤ_[p], E)}
    (h₁ : Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E f₁ n‖) atTop (𝓝 0))
    (h₂ : Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E f₂ n‖) atTop (𝓝 0))
    (h : ∀ n, ‖mahlerEquiv E g n‖ ≤ ‖mahlerEquiv E f₁ n‖ + ‖mahlerEquiv E f₂ n‖) :
    Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E g n‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ mul_nonneg (weight_pos r n).le (norm_nonneg _)) (fun n ↦ ?_)
    (by simpa using h₁.add h₂)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h n) (weight_pos r n).le

instance : Zero (ClassC p E r) :=
  ⟨⟨0, by simp⟩⟩

instance : IsZeroApply (ClassC p E r) where

instance : Add (ClassC p E r) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap + g.toContinuousMap,
    tendsto_weight_mul_norm_mahlerEquiv_of_le_add f.tendsto_weight_mul_norm_mahlerEquiv
      g.tendsto_weight_mul_norm_mahlerEquiv fun n ↦ by
        rw [map_add, add_apply]
        exact norm_add_le _ _⟩⟩

instance : IsAddApply (ClassC p E r) where

instance : Neg (ClassC p E r) :=
  ⟨fun f ↦ ⟨-f.toContinuousMap,
    tendsto_weight_mul_norm_mahlerEquiv_of_le_mul 1 f.tendsto_weight_mul_norm_mahlerEquiv
      fun n ↦ by rw [map_neg, neg_apply, norm_neg, one_mul]⟩⟩

instance : IsNegApply (ClassC p E r) where

instance : Sub (ClassC p E r) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap - g.toContinuousMap,
    tendsto_weight_mul_norm_mahlerEquiv_of_le_add f.tendsto_weight_mul_norm_mahlerEquiv
      g.tendsto_weight_mul_norm_mahlerEquiv fun n ↦ by
        rw [map_sub, sub_apply]
        exact norm_sub_le _ _⟩⟩

instance : IsSubApply (ClassC p E r) where

instance : SMul ℕ (ClassC p E r) :=
  ⟨fun k f ↦ ⟨k • f.toContinuousMap,
    tendsto_weight_mul_norm_mahlerEquiv_of_le_mul k f.tendsto_weight_mul_norm_mahlerEquiv
      fun n ↦ by
        rw [map_nsmul, smul_apply]
        exact norm_nsmul_le⟩⟩

instance : IsSMulApply ℕ (ClassC p E r) where

instance : SMul ℤ (ClassC p E r) :=
  ⟨fun k f ↦ ⟨k • f.toContinuousMap,
    tendsto_weight_mul_norm_mahlerEquiv_of_le_mul ‖k‖ f.tendsto_weight_mul_norm_mahlerEquiv
      fun n ↦ by
        rw [map_zsmul, smul_apply]
        exact norm_zsmul_le _ _⟩⟩

instance : IsSMulApply ℤ (ClassC p E r) where

variable {S : Type*} [SeminormedRing S] [Module S E] [IsBoundedSMul S E]

instance : SMul S (ClassC p E r) :=
  ⟨fun c f ↦ ⟨c • f.toContinuousMap,
    tendsto_weight_mul_norm_mahlerEquiv_of_le_mul ‖c‖ f.tendsto_weight_mul_norm_mahlerEquiv
      fun n ↦ by
        rw [mahlerEquiv_smul, smul_apply]
        exact norm_smul_le _ _⟩⟩

instance : IsSMulApply S (ClassC p E r) where

instance : AddCommGroup (ClassC p E r) := fast_instance% FunLike.addCommGroup

instance : Module S (ClassC p E r) := fast_instance% FunLike.module

@[simp]
theorem toContinuousMap_zero : (0 : ClassC p E r).toContinuousMap = 0 :=
  (rfl)

@[simp]
theorem toContinuousMap_add (f g : ClassC p E r) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap :=
  (rfl)

@[simp]
theorem toContinuousMap_neg (f : ClassC p E r) : (-f).toContinuousMap = -f.toContinuousMap :=
  (rfl)

@[simp]
theorem toContinuousMap_sub (f g : ClassC p E r) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap :=
  (rfl)

@[simp]
theorem toContinuousMap_nsmul (k : ℕ) (f : ClassC p E r) :
    (k • f).toContinuousMap = k • f.toContinuousMap :=
  (rfl)

@[simp]
theorem toContinuousMap_zsmul (k : ℤ) (f : ClassC p E r) :
    (k • f).toContinuousMap = k • f.toContinuousMap :=
  (rfl)

@[simp]
theorem toContinuousMap_smul (c : S) (f : ClassC p E r) :
    (c • f).toContinuousMap = c • f.toContinuousMap :=
  (rfl)

@[simp]
theorem toContinuousMap_sum {ι : Type*} (t : Finset ι) (f : ι → ClassC p E r) :
    (∑ i ∈ t, f i).toContinuousMap = ∑ i ∈ t, (f i).toContinuousMap :=
  map_sum ({ toFun := toContinuousMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    ClassC p E r →+ C(ℤ_[p], E)) f t

end Algebra

/-! ### The `C^r` norm -/

section Norm

/-- The weighted Mahler coefficients of a function of class `C^r` are bounded. -/
private theorem bddAbove_range_weight_mul_norm (f : ClassC p E r) :
    BddAbove (Set.range fun n ↦ weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖) :=
  f.tendsto_weight_mul_norm_mahlerEquiv.bddAbove_range

/-- The `C^r` norm `‖f‖_{C^r} = supₙ p ^ (r ℓ(n)) ‖aₙ(f)‖`. -/
instance : NormedAddCommGroup (ClassC p E r) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun f := ⨆ n, weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖
      map_zero' := by simp
      add_le' f g := ciSup_le fun n ↦ by
        calc weight p r n * ‖mahlerEquiv E (f + g).toContinuousMap n‖
            ≤ weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖ +
                weight p r n * ‖mahlerEquiv E g.toContinuousMap n‖ := by
              rw [toContinuousMap_add, map_add, add_apply, ← mul_add]
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos r n).le
          _ ≤ _ := add_le_add (le_ciSup (bddAbove_range_weight_mul_norm f) n)
                (le_ciSup (bddAbove_range_weight_mul_norm g) n)
      neg' f := by simp
      eq_zero_of_map_eq_zero' f hf := by
        refine toContinuousMap_injective <| (mahlerEquiv E).injective <|
          ZeroAtInftyContinuousMap.ext fun n ↦ ?_
        have hn := (le_ciSup (bddAbove_range_weight_mul_norm f) n).trans_eq hf
        have hw := weight_pos (p := p) r n
        have hnorm : ‖mahlerEquiv E f.toContinuousMap n‖ ≤ 0 := by
          nlinarith [norm_nonneg (mahlerEquiv E f.toContinuousMap n)]
        simpa using norm_le_zero_iff.mp hnorm }

theorem norm_def (f : ClassC p E r) :
    ‖f‖ = ⨆ n, weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖ :=
  (rfl)

/-- Each weighted Mahler coefficient is bounded by the `C^r` norm. -/
theorem weight_mul_norm_mahlerEquiv_le_norm (f : ClassC p E r) (n : ℕ) :
    weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖ ≤ ‖f‖ :=
  le_ciSup (bddAbove_range_weight_mul_norm f) n

/-- The `C^r` norm is at most `C` exactly when every weighted Mahler coefficient is. -/
theorem norm_le_iff {f : ClassC p E r} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ n, weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖ ≤ C :=
  ⟨fun h n ↦ (weight_mul_norm_mahlerEquiv_le_norm f n).trans h, ciSup_le⟩

/-- Each Mahler coefficient is bounded by the `C^r` norm. -/
theorem norm_mahlerEquiv_le_norm (f : ClassC p E r) (n : ℕ) :
    ‖mahlerEquiv E f.toContinuousMap n‖ ≤ ‖f‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight r n)).trans
    (weight_mul_norm_mahlerEquiv_le_norm f n)

/-- The sup norm of a function of class `C^r` is at most its `C^r` norm. -/
theorem norm_toContinuousMap_le (f : ClassC p E r) : ‖f.toContinuousMap‖ ≤ ‖f‖ := by
  rw [← (mahlerEquiv E).norm_map, ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)]
  exact norm_mahlerEquiv_le_norm f

instance : IsUltrametricDist (ClassC p E r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g ↦
    norm_le_iff.2 fun n ↦ by
      rw [toContinuousMap_add, map_add, add_apply]
      calc weight p r n * ‖mahlerEquiv E f.toContinuousMap n + mahlerEquiv E g.toContinuousMap n‖
          ≤ weight p r n * max ‖mahlerEquiv E f.toContinuousMap n‖
              ‖mahlerEquiv E g.toContinuousMap n‖ :=
            mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (weight_pos r n).le
        _ = max (weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖)
              (weight p r n * ‖mahlerEquiv E g.toContinuousMap n‖) :=
            mul_max_of_nonneg _ _ (weight_pos r n).le
        _ ≤ max ‖f‖ ‖g‖ := max_le_max (weight_mul_norm_mahlerEquiv_le_norm f n)
              (weight_mul_norm_mahlerEquiv_le_norm g n)

instance {S : Type*} [SeminormedRing S] [Module S E] [IsBoundedSMul S E] :
    IsBoundedSMul S (ClassC p E r) :=
  IsBoundedSMul.of_norm_smul_le fun c f ↦ norm_le_iff.2 fun n ↦ by
    rw [toContinuousMap_smul, mahlerEquiv_smul, smul_apply]
    calc weight p r n * ‖c • mahlerEquiv E f.toContinuousMap n‖
        ≤ weight p r n * (‖c‖ * ‖mahlerEquiv E f.toContinuousMap n‖) :=
          mul_le_mul_of_nonneg_left (norm_smul_le _ _) (weight_pos r n).le
      _ = ‖c‖ * (weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖) := by ring
      _ ≤ ‖c‖ * ‖f‖ :=
          mul_le_mul_of_nonneg_left (weight_mul_norm_mahlerEquiv_le_norm f n) (norm_nonneg c)

instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] : NormedSpace 𝕜 (ClassC p E r) where
  norm_smul_le := norm_smul_le

/-- **`C^r(ℤ_p, E)` is a Banach space**: it is complete for the `C^r` norm. -/
instance : CompleteSpace (ClassC p E r) := by
  -- A Cauchy sequence for the `C^r` norm is Cauchy for the sup norm, so it converges uniformly;
  -- passing to the limit in the bounds on the weighted Mahler coefficients of the differences
  -- shows that the limit is of class `C^r` and that the convergence holds in the `C^r` norm.
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hdist (f g : ClassC p E r) : dist f.toContinuousMap g.toContinuousMap ≤ dist f g := by
    rw [dist_eq_norm, dist_eq_norm, ← toContinuousMap_sub]
    exact norm_toContinuousMap_le _
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε hε ↦
    (Metric.cauchySeq_iff.1 hu ε hε).imp fun N hN m hm n hn ↦ (hdist _ _).trans_lt (hN m hm n hn)
  -- The Mahler coefficients converge.
  have hcoeff (n : ℕ) : Tendsto (fun k ↦ mahlerEquiv E (u k).toContinuousMap n) atTop
      (𝓝 (mahlerEquiv E F n)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hF)
    rw [← sub_apply, ← map_sub, ← (mahlerEquiv E).norm_map]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ n
  -- Passing to the limit in the Cauchy condition bounds the weighted coefficients of `u m - F`.
  have hkey (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n,
      weight p r n * ‖mahlerEquiv E (u m).toContinuousMap n - mahlerEquiv E F n‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n ↦ le_of_tendsto (((hcoeff n).const_sub _).norm.const_mul _) ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    have := weight_mul_norm_mahlerEquiv_le_norm (u m - u k) n
    rw [toContinuousMap_sub, map_sub, sub_apply] at this
    exact this.trans (dist_eq_norm (u m) (u k) ▸ (hN m hm k hk).le)
  have hFr : Tendsto (fun n ↦ weight p r n * ‖mahlerEquiv E F n‖) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
      ha.trans_le (mul_nonneg (weight_pos r n).le (norm_nonneg _)), fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hkey (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := (u N).exists_weight_mul_norm_mahlerEquiv_lt (half_pos hε)
    filter_upwards [eventually_ge_atTop M] with n hn
    calc weight p r n * ‖mahlerEquiv E F n‖
        ≤ weight p r n * ‖mahlerEquiv E (u N).toContinuousMap n‖ +
            weight p r n * ‖mahlerEquiv E (u N).toContinuousMap n - mahlerEquiv E F n‖ := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (weight_pos r n).le
          rw [norm_sub_rev]
          exact norm_le_norm_add_norm_sub' _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hM n hn) (hN N le_rfl n)
      _ = ε := add_halves ε
  refine ⟨⟨F, hFr⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hkey (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ (dist_eq_norm _ _).trans_lt ((norm_le_iff.2 fun n ↦ ?_).trans_lt
    (half_lt_self hε))⟩
  rw [toContinuousMap_sub, map_sub, sub_apply]
  exact hN m hm n

end Norm

/-! ### Inclusions -/

section Inclusion

variable (S : Type*) [SeminormedRing S] [Module S E] [IsBoundedSMul S E]

/-- The inclusion `C^r(ℤ_p, E) → C(ℤ_p, E)`; it does not increase norms. -/
def toContinuousMapCLM : ClassC p E r →L[S] C(ℤ_[p], E) :=
  LinearMap.mkContinuous
    { toFun := toContinuousMap
      map_add' := toContinuousMap_add
      map_smul' := toContinuousMap_smul } 1
    fun f ↦ (norm_toContinuousMap_le f).trans_eq (one_mul _).symm

@[simp]
theorem toContinuousMapCLM_apply (f : ClassC p E r) :
    toContinuousMapCLM S f = f.toContinuousMap :=
  (rfl)

omit [IsBoundedSMul S E] in
/-- A series converging in `C^r(ℤ_p, E)` converges pointwise. -/
theorem hasSum_apply {ι : Type*} {g : ι → ClassC p E r} {G : ClassC p E r} (h : HasSum g G)
    (x : ℤ_[p]) : HasSum (fun i ↦ g i x) (G x) := by
  simpa using ((ContinuousMap.evalCLM ℤ_[p] x).comp (toContinuousMapCLM ℤ_[p])).hasSum h

/-- For `r ≤ s`, the `C^s` norm bounds the coefficients weighted for the `C^r` norm. -/
private theorem weight_mul_norm_mahlerEquiv_le_norm_of_le (hrs : r ≤ s) (f : ClassC p E s)
    (n : ℕ) : weight p r n * ‖mahlerEquiv E f.toContinuousMap n‖ ≤ ‖f‖ :=
  (mul_le_mul_of_nonneg_right (weight_le_weight hrs n) (norm_nonneg _)).trans
    (weight_mul_norm_mahlerEquiv_le_norm f n)

/-- For `r ≤ s`, a function of class `C^s` is of class `C^r`. -/
def ofLE (hrs : r ≤ s) : ClassC p E s →L[S] ClassC p E r :=
  LinearMap.mkContinuous
    { toFun f := ⟨f.toContinuousMap, squeeze_zero
        (fun n ↦ mul_nonneg (weight_pos r n).le (norm_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (weight_le_weight hrs n) (norm_nonneg _))
        f.tendsto_weight_mul_norm_mahlerEquiv⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1
    fun f ↦ (norm_le_iff.2 (weight_mul_norm_mahlerEquiv_le_norm_of_le hrs f)).trans_eq
      (one_mul _).symm

@[simp]
theorem toContinuousMap_ofLE (hrs : r ≤ s) (f : ClassC p E s) :
    (ofLE S hrs f).toContinuousMap = f.toContinuousMap :=
  (rfl)

@[simp]
theorem coe_ofLE (hrs : r ≤ s) (f : ClassC p E s) : ⇑(ofLE S hrs f) = f :=
  (rfl)

theorem norm_ofLE_apply_le (hrs : r ≤ s) (f : ClassC p E s) : ‖ofLE S hrs f‖ ≤ ‖f‖ :=
  norm_le_iff.2 (weight_mul_norm_mahlerEquiv_le_norm_of_le hrs f)

/-- **`C^0` is the space of continuous functions**: every continuous function is of class `C^0`,
and the `C^0` norm is the sup norm. -/
def zeroLinearIsometryEquiv : ClassC p E 0 ≃ₗᵢ[S] C(ℤ_[p], E) where
  toFun := toContinuousMap
  invFun f := ⟨f, by
    simpa [Nat.cofinite_eq_atTop] using
      tendsto_zero_iff_norm_tendsto_zero.1 (mahlerEquiv E f).tendsto_cofinite⟩
  map_add' := toContinuousMap_add
  map_smul' := toContinuousMap_smul
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' f := by
    rw [norm_def, ← (mahlerEquiv E).norm_map, ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
    simp

@[simp]
theorem zeroLinearIsometryEquiv_apply (f : ClassC p E 0) :
    zeroLinearIsometryEquiv S f = f.toContinuousMap :=
  (rfl)

@[simp]
theorem toContinuousMap_zeroLinearIsometryEquiv_symm (f : C(ℤ_[p], E)) :
    ((zeroLinearIsometryEquiv S).symm f).toContinuousMap = f :=
  (rfl)

end Inclusion

/-! ### Mahler terms and Mahler series -/

section Mahler

variable (r) in
/-- The Mahler term `x ↦ (x choose n) • a` as a function of class `C^r`: its only nonzero Mahler
coefficient is the `n`-th one. -/
def mahlerTerm (a : E) (n : ℕ) : ClassC p E r :=
  ⟨PadicInt.mahlerTerm a n, tendsto_const_nhds.congr' <| eventually_atTop.2 ⟨n + 1, fun k hk ↦ by
    simp [mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.single_apply, show k ≠ n by omega]⟩⟩

@[simp]
theorem toContinuousMap_mahlerTerm (a : E) (n : ℕ) :
    (mahlerTerm (p := p) r a n).toContinuousMap = PadicInt.mahlerTerm a n :=
  (rfl)

@[simp]
theorem mahlerTerm_apply (a : E) (n : ℕ) (x : ℤ_[p]) :
    mahlerTerm (p := p) r a n x = Ring.choose x n • a := by
  rw [← coe_toContinuousMap, toContinuousMap_mahlerTerm, PadicInt.mahlerTerm_apply, mahler_apply]

/-- The Mahler term `x ↦ (x choose n) • a` has `C^r` norm `p ^ (r ℓ(n)) ‖a‖`. -/
theorem norm_mahlerTerm (a : E) (n : ℕ) :
    ‖mahlerTerm (p := p) r a n‖ = weight p r n * ‖a‖ := by
  refine le_antisymm (norm_le_iff.2 fun k ↦ ?_) ?_
  · rw [toContinuousMap_mahlerTerm, mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.single_apply]
    split_ifs with hk
    · rw [hk]
    · rw [norm_zero, mul_zero]
      exact mul_nonneg (weight_pos r n).le (norm_nonneg a)
  · simpa [mahlerEquiv_mahlerTerm] using weight_mul_norm_mahlerEquiv_le_norm
      (mahlerTerm (p := p) r a n) n

/-- **The Mahler series converges in `C^r`.** A function of class `C^r` is the sum, for the `C^r`
norm, of its Mahler terms `x ↦ (x choose n) • aₙ(f)`. -/
theorem hasSum_mahlerTerm (f : ClassC p E r) :
    HasSum (fun n ↦ mahlerTerm r (mahlerEquiv E f.toContinuousMap n) n) f := by
  classical
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := f.exists_weight_mul_norm_mahlerEquiv_lt (half_pos hε)
  refine ⟨Finset.range N, fun t ht ↦ (dist_eq_norm _ _).trans_lt
    ((norm_le_iff.2 fun n ↦ ?_).trans_lt (half_lt_self hε))⟩
  rw [toContinuousMap_sub, toContinuousMap_sum, map_sub, map_sum,
    sub_apply]
  simp only [toContinuousMap_mahlerTerm, mahlerEquiv_mahlerTerm]
  rw [ZeroAtInftyContinuousMap.sum_single_apply]
  split_ifs with hn
  · rw [sub_self, norm_zero, mul_zero]
    exact (half_pos hε).le
  · have hNn : N ≤ n := by
      by_contra h
      exact hn (ht (Finset.mem_range.2 (not_le.1 h)))
    rw [zero_sub, norm_neg]
    exact (hN n hNn).le

/-- With values in a normed ring, the Mahler term with coefficient `a` is `a` times the Mahler
term `x ↦ (x choose n)`. -/
theorem mahlerTerm_eq_smul {R : Type*} [NormedRing R] [Module ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R] [SMulCommClass ℤ_[p] R R] (a : R) (n : ℕ) :
    mahlerTerm r a n = a • mahlerTerm (p := p) r 1 n :=
  toContinuousMap_injective <| by
    rw [toContinuousMap_smul, toContinuousMap_mahlerTerm, toContinuousMap_mahlerTerm,
      PadicInt.mahlerTerm_eq_smul, PadicInt.mahlerTerm_eq_smul, one_smul]

end Mahler

/-! ### Continuous linear maps on `C^r` -/

section Dual

variable {K : Type*} [NormedField K] [Module ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

section Moments

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace K F]

/-- The terms `aₙ(f) • bₙ` of the pairing of `f ∈ C^r(ℤ_p, K)` with moments
`‖bₙ‖ ≤ C p ^ (r ℓ(n))` are bounded by `C p ^ (r ℓ(n)) ‖aₙ(f)‖`. -/
private theorem norm_mahlerEquiv_smul_le {b : ℕ → F} {C : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ C * weight p r n) (f : ClassC p K r) (n : ℕ) :
    ‖mahlerEquiv K f.toContinuousMap n • b n‖ ≤ C * (weight p r n *
      ‖mahlerEquiv K f.toContinuousMap n‖) := by
  rw [norm_smul]
  calc ‖mahlerEquiv K f.toContinuousMap n‖ * ‖b n‖
      ≤ ‖mahlerEquiv K f.toContinuousMap n‖ * (C * weight p r n) :=
        mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)
    _ = C * (weight p r n * ‖mahlerEquiv K f.toContinuousMap n‖) := by ring

variable [IsUltrametricDist F] [CompleteSpace F]

/-- The pairing of `f ∈ C^r(ℤ_p, K)` with moments `‖bₙ‖ = O(p ^ (r ℓ(n)))` converges. -/
private theorem summable_mahlerEquiv_smul {b : ℕ → F} (hb : ∃ C, ∀ n, ‖b n‖ ≤ C * weight p r n)
    (f : ClassC p K r) : Summable fun n ↦ mahlerEquiv K f.toContinuousMap n • b n := by
  obtain ⟨C, hC⟩ := hb
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_mahlerEquiv_smul_le hC f) ?_
  simpa using f.tendsto_weight_mul_norm_mahlerEquiv.const_mul C

variable (r) in
/-- **Continuous linear maps on `C^r` with prescribed moments.** For a sequence `bₙ` in a complete
ultrametric normed `K`-space `F` with `‖bₙ‖ = O(p ^ (r ℓ(n)))`, where `ℓ(n)` is the number of
base-`p` digits of `n`, the continuous linear map `f ↦ ∑ₙ aₙ(f) • bₙ` from `C^r(ℤ_p, K)` to `F`,
which takes the value `bₙ` on the Mahler term `x ↦ (x choose n)`
(`TauCeti.ClassC.ofMahlerMoments_mahlerTerm`). -/
def ofMahlerMoments (b : ℕ → F) (hb : ∃ C, ∀ n, ‖b n‖ ≤ C * weight p r n) :
    ClassC p K r →L[K] F :=
  LinearMap.mkContinuousOfExistsBound
    { toFun f := ∑' n, mahlerEquiv K f.toContinuousMap n • b n
      map_add' f g := by
        simp only [toContinuousMap_add, map_add, add_apply, add_smul]
        exact (summable_mahlerEquiv_smul hb f).tsum_add (summable_mahlerEquiv_smul hb g)
      map_smul' a f := by
        simp only [toContinuousMap_smul, mahlerEquiv_smul, smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply]
        exact (summable_mahlerEquiv_smul hb f).tsum_const_smul a } <| by
    obtain ⟨C, hC⟩ := hb
    refine ⟨max C 0, fun f ↦ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (by positivity) fun n ↦ (norm_mahlerEquiv_smul_le hC f n).trans ?_⟩
    exact mul_le_mul (le_max_left C 0) (weight_mul_norm_mahlerEquiv_le_norm f n)
      (mul_nonneg (weight_pos r n).le (norm_nonneg _)) (le_max_right C 0)

/-- The continuous linear map with moments `bₙ` takes the value `∑ₙ aₙ(f) • bₙ` on `f`, a
convergent series in the Mahler coefficients `aₙ(f)` of `f`. -/
theorem hasSum_ofMahlerMoments {b : ℕ → F} (hb : ∃ C, ∀ n, ‖b n‖ ≤ C * weight p r n)
    (f : ClassC p K r) :
    HasSum (fun n ↦ mahlerEquiv K f.toContinuousMap n • b n) (ofMahlerMoments r b hb f) :=
  (summable_mahlerEquiv_smul hb f).hasSum

/-- The continuous linear map with moments `bₙ` takes the value `bₙ` on the Mahler term
`x ↦ (x choose n)`. -/
@[simp]
theorem ofMahlerMoments_mahlerTerm {b : ℕ → F} (hb : ∃ C, ∀ n, ‖b n‖ ≤ C * weight p r n)
    (n : ℕ) : ofMahlerMoments r b hb (mahlerTerm r (1 : K) n) = b n := by
  classical
  refine (hasSum_ofMahlerMoments hb _).unique ?_
  convert hasSum_single n fun k hk ↦ ?_ using 1
  · simp
  · simp [ZeroAtInftyContinuousMap.single_apply, hk]

end Moments

variable [SMulCommClass ℤ_[p] K K]

/-- **Mahler expansion of a continuous linear map on `C^r`.** A continuous linear map `L` from
`C^r(ℤ_p, K)` to a Hausdorff topological `K`-module takes the value
`∑ₙ aₙ(f) • L(x ↦ (x choose n))` on `f`, where `aₙ(f)` are the Mahler coefficients of `f`, and the
series converges. -/
theorem hasSum_mahlerEquiv_smul_apply_mahlerTerm {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [Module K F] (L : ClassC p K r →L[K] F) (f : ClassC p K r) :
    HasSum (fun n ↦ mahlerEquiv K f.toContinuousMap n • L (mahlerTerm r 1 n)) (L f) := by
  convert (hasSum_mahlerTerm f).mapL L using 2 with n
  rw [mahlerTerm_eq_smul (mahlerEquiv K f.toContinuousMap n), map_smul]

/-- A continuous linear map from `C^r(ℤ_p, K)` to a Hausdorff topological `K`-module is
determined by its values on the Mahler terms `x ↦ (x choose n)`. -/
theorem continuousLinearMap_ext_mahlerTerm {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [Module K F] [T2Space F] {L L' : ClassC p K r →L[K] F}
    (h : ∀ n, L (mahlerTerm r 1 n) = L' (mahlerTerm r 1 n)) : L = L' :=
  ContinuousLinearMap.ext fun f ↦ (hasSum_mahlerEquiv_smul_apply_mahlerTerm L f).unique <| by
    simpa only [h] using hasSum_mahlerEquiv_smul_apply_mahlerTerm L' f

end Dual

section OpNorm

variable {K : Type*} [NontriviallyNormedField K] [Module ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K] [SMulCommClass ℤ_[p] K K]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F]

/-- **Norm of a continuous linear map on `C^r`.** A continuous linear map `L` from `C^r(ℤ_p, K)`
to an ultrametric normed `K`-space has norm at most `C` exactly when
`‖L(x ↦ (x choose n))‖ ≤ C p ^ (r ℓ(n))` for every `n`, where `ℓ(n)` is the number of base-`p`
digits of `n`. -/
theorem opNorm_le_iff_forall_norm_apply_mahlerTerm_le {L : ClassC p K r →L[K] F} {C : ℝ} :
    ‖L‖ ≤ C ↔ ∀ n, ‖L (mahlerTerm r 1 n)‖ ≤ C * weight p r n := by
  refine ⟨fun hL n ↦ (L.le_opNorm _).trans ?_, fun h ↦ ?_⟩
  · rw [norm_mahlerTerm, norm_one, mul_one]
    exact mul_le_mul_of_nonneg_right hL (weight_pos r n).le
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (weight_pos r 0)
  refine L.opNorm_le_bound hC fun f ↦ ?_
  rw [← (hasSum_mahlerEquiv_smul_apply_mahlerTerm L f).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦
    (norm_mahlerEquiv_smul_le h f n).trans
      (mul_le_mul_of_nonneg_left (weight_mul_norm_mahlerEquiv_le_norm f n) hC)

/-- The norm of a continuous linear map `L` from `C^r(ℤ_p, K)` to an ultrametric normed `K`-space
is `supₙ ‖L(x ↦ (x choose n))‖ / p ^ (r ℓ(n))`, where `ℓ(n)` is the number of base-`p` digits
of `n`. -/
theorem opNorm_eq_iSup_norm_apply_mahlerTerm_div_weight (L : ClassC p K r →L[K] F) :
    ‖L‖ = ⨆ n, ‖L (mahlerTerm r 1 n)‖ / weight p r n := by
  have hle (n : ℕ) : ‖L (mahlerTerm r 1 n)‖ / weight p r n ≤ ‖L‖ :=
    (div_le_iff₀ (weight_pos r n)).2 (opNorm_le_iff_forall_norm_apply_mahlerTerm_le.1 le_rfl n)
  refine le_antisymm (opNorm_le_iff_forall_norm_apply_mahlerTerm_le.2 fun n ↦ ?_) (ciSup_le hle)
  exact (div_le_iff₀ (weight_pos r n)).1 (le_ciSup ⟨‖L‖, Set.forall_mem_range.2 hle⟩ n)

end OpNorm

end ClassC

end TauCeti
