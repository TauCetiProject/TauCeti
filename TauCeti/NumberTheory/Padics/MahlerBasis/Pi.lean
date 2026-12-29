/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.MahlerBasis

import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Group.ForwardDiff.Reflection

/-!
# Mahler's theorem in several variables

For a finite set of variables `ι`, the binomial functions
`x ↦ ∏ i, (x i choose α i)` on `ℤ_[p]^ι`, indexed by multi-indices `α : ι → ℕ`, are an
orthonormal basis of the continuous functions on `ℤ_[p]^ι` with values in a complete ultrametric
normed `ℤ_[p]`-module `E`: every continuous `f : ℤ_[p]^ι → E` is the sum of a unique series
`∑ α, (∏ i, x i choose α i) • aα` whose coefficients tend to zero along the cofinite filter, and
`‖f‖ = sup α, ‖aα‖`. The coefficient `aα` is the mixed iterated forward difference `Δ^α f (0)`,
an alternating sum of the values of `f` at the natural points `β ≤ α`.

This is the expansion in binomial coordinates used for functions on a uniform pro-`p` group
through its coordinates `ℤ_[p]^d ≃ G`, where Lazard's criterion characterises the locally analytic
functions by the exponential decay of these coefficients.

The one-variable theorem is Mathlib's `PadicInt.mahlerEquiv`, whose construction of the isometric
equivalence from the coefficient bound, the decay of the coefficients and interpolation at the
natural points we follow. We do not iterate the one-variable theorem formally. Instead the
coefficients are given by the closed formula `TauCeti.PadicInt.mvMahlerCoeff`. Recovering the
coefficients of a single term and the Gregory–Newton interpolation formula reduce, coordinate by
coordinate, to the one-variable binomial identities
`TauCeti.sum_range_neg_one_pow_sub_mul_choose_mul_choose` and
`TauCeti.sum_range_choose_mul_neg_one_pow_sub_mul_choose`, proved from
`Mathlib.Algebra.Group.ForwardDiff`. The only analytic input is the decay of the coefficients
of a continuous function. In the direction of a coordinate `i`, `Δ^α f (0)` is a mixed difference
in the other coordinates of the `α i`-th forward difference of `f` along `i`
(`TauCeti.PadicInt.mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter`), so it is bounded by the
one-variable Mahler coefficients of `f`, viewed as a continuous function of the `i`-th coordinate
with values in `C(ℤ_[p]^ι, E)`. These tend to zero by Mahler's theorem, for every coordinate.

## Main definitions

* `TauCeti.PadicInt.mvMahler α`: the binomial function `x ↦ ∏ i, (x i choose α i)`.
* `TauCeti.PadicInt.mvMahlerTerm a α` and `TauCeti.PadicInt.mvMahlerSeries a`: a term and a
  series in these functions.
* `TauCeti.PadicInt.mvMahlerCoeff f α`: the mixed iterated forward difference `Δ^α f (0)`.
* `TauCeti.PadicInt.sumAdd`: the group law of `ℤ_[p]^ι` in the coordinates `ι ⊕ ι` of
  `ℤ_[p]^ι × ℤ_[p]^ι`.
* `TauCeti.PadicInt.mvMahlerEquiv S E : C(ι → ℤ_[p], E) ≃ₗᵢ[S] C₀(ι → ℕ, E)`: Mahler's theorem,
  linear over any semiring `S` acting on `E` by continuous maps.

## Main results

* `TauCeti.PadicInt.mvMahlerCoeff_mvMahlerTerm`: the coefficients of a single term.
* `TauCeti.PadicInt.apply_natCast_eq_sum_mvMahlerCoeff`: the Gregory–Newton formula at natural
  points.
* `TauCeti.PadicInt.mvMahlerCoeff_fwdDiff_iter`: differencing along a coordinate shifts the
  coefficients.
* `TauCeti.PadicInt.mvMahlerCoeff_comp_sumAdd`: Vandermonde's identity, the coefficients of
  `(x, y) ↦ f (x + y)` in the coordinates `ι ⊕ ι` of `ℤ_[p]^ι × ℤ_[p]^ι`.
* `TauCeti.PadicInt.norm_mvMahlerCoeff_comp_sub_left_le`: the coefficient of `x ↦ f (c - x)` at
  `γ` is bounded by the coefficients of `f` at the multi-indices above `γ`.
* `TauCeti.PadicInt.tendsto_mvMahlerCoeff`: the coefficients of a continuous function tend to
  zero.
* `TauCeti.PadicInt.hasSum_mvMahler`: a continuous function is the sum of its Mahler series.
* `TauCeti.PadicInt.norm_eq_iSup_norm_mvMahlerCoeff`: its norm is the supremum of the norms of
  its coefficients.
* `TauCeti.PadicInt.norm_le_of_forall_norm_mvMahlerCoeff_le`: the bound of a function by its
  coefficients, without completeness.

## References

* K. Mahler, *An interpolation series for continuous functions of a p-adic variable*,
  J. Reine Angew. Math. 199 (1958), 23–34.
* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Chapitre III, §1.3.
-/

public section

open Finset Filter Function Topology PadicInt
open scoped fwdDiff ZeroAtInfty

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

namespace TauCeti.PadicInt

/-! ### The binomial functions -/

/-- The multivariable Mahler function `x ↦ ∏ i, (x i choose α i)` on `ℤ_[p]^ι`. -/
noncomputable def mvMahler (α : ι → ℕ) : C(ι → ℤ_[p], ℤ_[p]) :=
  ∏ i, (mahler (α i)).comp (ContinuousMap.eval i)

theorem mvMahler_apply (α : ι → ℕ) (x : ι → ℤ_[p]) :
    mvMahler α x = ∏ i, mahler (α i) (x i) := by
  simp [mvMahler]

/-- At a natural point `n`, the function `mvMahler α` takes the value `∏ i, (n i choose α i)`. -/
theorem mvMahler_natCast_apply (α n : ι → ℕ) :
    mvMahler α (fun i ↦ (n i : ℤ_[p])) = ((∏ i, (n i).choose (α i) : ℕ) : ℤ_[p]) := by
  simp [mvMahler_apply, mahler_natCast_eq]

/-- The multivariable Mahler functions take values in the unit ball of `ℤ_[p]`. -/
theorem norm_mvMahler_apply_le (α : ι → ℕ) (x : ι → ℤ_[p]) : ‖mvMahler α x‖ ≤ 1 := by
  rw [mvMahler_apply, norm_prod]
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_le_one _

/-! ### Mixed forward differences -/

section Coeff

variable {E : Type*} [AddCommGroup E] [DecidableEq ι]

/-- The `α`-th Mahler coefficient of a function `f` on `ℤ_[p]^ι`: the mixed iterated forward
difference `Δ^α f (0)`, the alternating sum
`∑ β ≤ α, (∏ i, (-1) ^ (α i - β i) * (α i choose β i)) • f β` over the natural points `β ≤ α`. -/
noncomputable def mvMahlerCoeff (f : (ι → ℤ_[p]) → E) (α : ι → ℕ) : E :=
  ∑ β ∈ Fintype.piFinset fun i ↦ range (α i + 1),
    (∏ i, (-1 : ℤ) ^ (α i - β i) * (α i).choose (β i)) • f fun i ↦ (β i : ℤ_[p])

/-- The defining alternating sum of `mvMahlerCoeff f α` over the natural points `β ≤ α`. -/
theorem mvMahlerCoeff_def (f : (ι → ℤ_[p]) → E) (α : ι → ℕ) :
    mvMahlerCoeff f α = ∑ β ∈ Fintype.piFinset fun i ↦ range (α i + 1),
      (∏ i, (-1 : ℤ) ^ (α i - β i) * (α i).choose (β i)) • f fun i ↦ (β i : ℤ_[p]) :=
  (rfl)

/-- The `0`-th Mahler coefficient of `f` is its value at `0`. -/
@[simp]
theorem mvMahlerCoeff_zero_right (f : (ι → ℤ_[p]) → E) : mvMahlerCoeff f 0 = f 0 := by
  simp [mvMahlerCoeff_def, Pi.zero_def]

@[simp]
theorem mvMahlerCoeff_add (f g : (ι → ℤ_[p]) → E) (α : ι → ℕ) :
    mvMahlerCoeff (f + g) α = mvMahlerCoeff f α + mvMahlerCoeff g α := by
  simp [mvMahlerCoeff, sum_add_distrib]

@[simp]
theorem mvMahlerCoeff_smul {S : Type*} [Monoid S] [DistribMulAction S E] (c : S)
    (f : (ι → ℤ_[p]) → E) (α : ι → ℕ) :
    mvMahlerCoeff (c • f) α = c • mvMahlerCoeff f α := by
  simp [mvMahlerCoeff, smul_sum, smul_comm _ c]

/-- The Mahler coefficients of the zero function vanish. -/
@[simp]
theorem mvMahlerCoeff_zero (α : ι → ℕ) : mvMahlerCoeff (0 : (ι → ℤ_[p]) → E) α = 0 := by
  simp [mvMahlerCoeff]

/-- The Mahler coefficients of `-f` are the negatives of those of `f`. -/
@[simp]
theorem mvMahlerCoeff_neg (f : (ι → ℤ_[p]) → E) (α : ι → ℕ) :
    mvMahlerCoeff (-f) α = -mvMahlerCoeff f α := by
  simp [mvMahlerCoeff, sum_neg_distrib]

/-- The Mahler coefficients of `f - g` are the differences of those of `f` and `g`. -/
@[simp]
theorem mvMahlerCoeff_sub (f g : (ι → ℤ_[p]) → E) (α : ι → ℕ) :
    mvMahlerCoeff (f - g) α = mvMahlerCoeff f α - mvMahlerCoeff g α := by
  simp [sub_eq_add_neg]

/-- In the direction of a coordinate `i`, the Mahler coefficient `Δ^α f (0)` is the mixed
difference, in the other coordinates, of the `α i`-th forward difference of `f` along `i`. -/
theorem mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter (f : (ι → ℤ_[p]) → E) (α : ι → ℕ) (i : ι) :
    mvMahlerCoeff f α = mvMahlerCoeff (Δ_[Pi.single i 1]^[α i] f) (update α i 0) := by
  simp only [mvMahlerCoeff, fwdDiff_iter_eq_sum_shift, smul_sum, smul_smul]
  rw [← sum_product']
  symm
  refine sum_nbij' (fun q ↦ update q.1 i q.2) (fun β ↦ (update β i 0, β i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨β, b⟩ hq
    simp only [mem_product, Fintype.mem_piFinset, mem_range] at hq ⊢
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using hq.2
    · simpa [hj] using hq.1 j
  · intro β hβ
    simp only [mem_product, Fintype.mem_piFinset, mem_range] at hβ ⊢
    refine ⟨fun j ↦ ?_, hβ i⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj] using hβ j
  · rintro ⟨β, b⟩ hq
    simp only [mem_product, Fintype.mem_piFinset, mem_range] at hq
    have hβi : β i = 0 := by simpa using hq.1 i
    simp [← hβi]
  · intro β _
    simp
  · rintro ⟨β, b⟩ hq
    simp only [mem_product, Fintype.mem_piFinset, mem_range] at hq
    have hβi : β i = 0 := by simpa using hq.1 i
    dsimp only
    congr 1
    · -- Split off the factor of the coordinate `i` in both weights.
      have hP : ∏ j ∈ {i}ᶜ, (-1 : ℤ) ^ (update α i 0 j - β j) * (update α i 0 j).choose (β j) =
          ∏ j ∈ {i}ᶜ, (-1 : ℤ) ^ (α j - update β i b j) * (α j).choose (update β i b j) :=
        prod_congr rfl fun j hj ↦ by
          rw [update_of_ne (by simpa using hj), update_of_ne (by simpa using hj)]
      rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, hP]
      simp only [update_self, hβi, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
      ring
    · congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hβi]
      · simp [hj]

/-- For a multi-index `α'` vanishing at `i`, the Mahler coefficient at `α'` of the `a`-th forward
difference of `f` along the coordinate `i` is the Mahler coefficient of `f` at the multi-index
obtained from `α'` by setting its `i`-th entry to `a`. -/
theorem mvMahlerCoeff_fwdDiff_iter_of_eq_zero (f : (ι → ℤ_[p]) → E) {α' : ι → ℕ} {i : ι}
    (hi : α' i = 0) (a : ℕ) :
    mvMahlerCoeff (Δ_[Pi.single i 1]^[a] f) α' = mvMahlerCoeff f (update α' i a) := by
  rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter f (update α' i a) i, update_self, update_idem,
    update_eq_self_iff.2 hi.symm]

/-- The Mahler coefficients of the `a`-th forward difference of `f` along the coordinate `i` are
those of `f` with the `i`-th entry of the multi-index raised by `a`:
`Δ^α (Δᵢᵃ f) (0) = Δ^(α + a eᵢ) f (0)`. -/
theorem mvMahlerCoeff_fwdDiff_iter (f : (ι → ℤ_[p]) → E) (i : ι) (a : ℕ) (α : ι → ℕ) :
    mvMahlerCoeff (Δ_[Pi.single i 1]^[a] f) α = mvMahlerCoeff f (α + Pi.single i a) := by
  rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter _ α i, ← iterate_add_apply,
    mvMahlerCoeff_fwdDiff_iter_of_eq_zero _ (update_self i 0 α)]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [add_comm]
  · simp [hj]

/-- The Mahler coefficients of a constant function `c` are `c` at `0` and vanish elsewhere. -/
@[simp]
theorem mvMahlerCoeff_const (c : E) (α : ι → ℕ) :
    mvMahlerCoeff (p := p) (fun _ ↦ c) α = if α = 0 then c else 0 := by
  split_ifs with hα
  · simp [hα]
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by simpa [funext_iff] using hα
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter _ α i, hn, iterate_succ_apply, fwdDiff_const,
    iterate_fixed (fwdDiff_const _ 0)]
  simp [mvMahlerCoeff_def]

/-- The Mahler coefficients of the constant function `1` are `1` at `0` and vanish elsewhere. -/
@[simp]
theorem mvMahlerCoeff_one [One E] (α : ι → ℕ) :
    mvMahlerCoeff (1 : (ι → ℤ_[p]) → E) α = if α = 0 then 1 else 0 :=
  mvMahlerCoeff_const 1 α

/-- The Mahler coefficients of the constant function `algebraMap 𝕜 _ c` are `algebraMap 𝕜 A c`
at `0` and vanish elsewhere. -/
@[simp]
theorem mvMahlerCoeff_algebraMap {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A] (c : 𝕜)
    (α : ι → ℕ) :
    mvMahlerCoeff (algebraMap 𝕜 ((ι → ℤ_[p]) → A) c) α = if α = 0 then algebraMap 𝕜 A c else 0 :=
  mvMahlerCoeff_const _ α

/-- **Gregory–Newton formula** in several variables: the value of `f` at a natural point `n` is
`∑ α ≤ n, (∏ i, n i choose α i) • Δ^α f (0)`. -/
theorem apply_natCast_eq_sum_mvMahlerCoeff (f : (ι → ℤ_[p]) → E) (n : ι → ℕ) :
    f (fun i ↦ (n i : ℤ_[p])) =
      ∑ α ∈ Fintype.piFinset fun i ↦ range (n i + 1),
        (∏ i, (n i).choose (α i)) • mvMahlerCoeff f α := by
  set B := Fintype.piFinset fun i ↦ range (n i + 1)
  -- Each coefficient `Δ^α f (0)` with `α ≤ n` is a sum over all of `B`: the extra weights vanish.
  have hext (α) (hα : α ∈ B) : mvMahlerCoeff f α = ∑ β ∈ B,
      (∏ i, (-1 : ℤ) ^ (α i - β i) * (α i).choose (β i)) • f fun i ↦ (β i : ℤ_[p]) := by
    refine sum_subset (fun β hβ ↦ ?_) fun β _ hβ ↦ ?_
    · simp only [B, Fintype.mem_piFinset, mem_range] at hα hβ ⊢
      exact fun i ↦ by have := hα i; have := hβ i; omega
    · obtain ⟨i, hi⟩ : ∃ i, α i < β i := by
        simpa [Fintype.mem_piFinset, Nat.lt_succ_iff] using hβ
      rw [prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, mul_zero]),
        zero_smul]
  rw [sum_congr rfl fun α hα ↦ by rw [hext α hα]]
  simp only [smul_sum, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, Nat.cast_prod, ← prod_mul_distrib]
  -- The total weight of `f β` is `∏ i, [n i = β i]`.
  have hw (β : ι → ℕ) : ∑ α ∈ B, ∏ i, ((n i).choose (α i) : ℤ) *
      ((-1) ^ (α i - β i) * (α i).choose (β i)) = if n = β then 1 else 0 := by
    rw [← prod_univ_sum (t := fun i ↦ range (n i + 1))
      (f := fun i a ↦ ((n i).choose a : ℤ) * ((-1) ^ (a - β i) * a.choose (β i)))]
    simp [sum_range_choose_mul_neg_one_pow_sub_mul_choose, Fintype.prod_boole, funext_iff]
  simp [hw, B]

end Coeff

section CoeffNorm

variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] [DecidableEq ι]

/-- A Mahler coefficient is bounded by any bound on the values at the natural points. -/
theorem norm_mvMahlerCoeff_le {f : (ι → ℤ_[p]) → E} {C : ℝ}
    (hf : ∀ β : ι → ℕ, ‖f fun i ↦ (β i : ℤ_[p])‖ ≤ C) (α : ι → ℕ) :
    ‖mvMahlerCoeff f α‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hf 0)) fun β _ ↦
    (IsUltrametricDist.norm_zsmul_le _ _).trans (hf β)

/-- The Mahler coefficients of a continuous function are bounded by its norm. -/
theorem norm_mvMahlerCoeff_le_norm (f : C(ι → ℤ_[p], E)) (α : ι → ℕ) :
    ‖mvMahlerCoeff f α‖ ≤ ‖f‖ :=
  norm_mvMahlerCoeff_le (fun _ ↦ f.norm_coe_le_norm _) α

/-- A continuous function on `ℤ_[p]^ι` is bounded by any bound on its Mahler coefficients, for
every ultrametric seminormed group `E`, complete or not. -/
theorem norm_le_of_forall_norm_mvMahlerCoeff_le {f : C(ι → ℤ_[p], E)} {C : ℝ}
    (hf : ∀ α, ‖mvMahlerCoeff f α‖ ≤ C) : ‖f‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf 0)
  refine (f.norm_le hC).2 fun x ↦ ?_
  -- The closed set where `‖f‖ ≤ C` contains the dense set of natural points.
  have hnat (n : ι → ℕ) : ‖f fun i ↦ (n i : ℤ_[p])‖ ≤ C := by
    rw [apply_natCast_eq_sum_mvMahlerCoeff (⇑f) n]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun α _ ↦
      (IsUltrametricDist.norm_nsmul_le _ _).trans (hf α)
  exact (DenseRange.piMap fun _ ↦ denseRange_natCast).induction_on x
    (isClosed_le (by fun_prop) continuous_const) hnat

end CoeffNorm

/-! ### Mahler coefficients under the group operations of `ℤ_[p]^ι` -/

section GroupLaw

omit [Fintype ι] in
/-- The group law `ℤ_[p]^ι × ℤ_[p]^ι → ℤ_[p]^ι`, written in the coordinates `ι ⊕ ι` of the
product: `z ↦ z ∘ Sum.inl + z ∘ Sum.inr`. -/
noncomputable def sumAdd : C(ι ⊕ ι → ℤ_[p], ι → ℤ_[p]) where
  toFun z := z ∘ Sum.inl + z ∘ Sum.inr
  continuous_toFun := by fun_prop

omit [Fintype ι] in
@[simp]
theorem sumAdd_apply (z : ι ⊕ ι → ℤ_[p]) : sumAdd z = z ∘ Sum.inl + z ∘ Sum.inr :=
  (rfl)

variable [DecidableEq ι]

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

/-- **Vandermonde's identity** for Mahler coefficients: the Mahler coefficient of
`(x, y) ↦ f (x + y)` at a multi-index `γ` of the coordinates `ι ⊕ ι` is the Mahler coefficient of
`f` at the sum of the two halves of `γ`. For a binomial function it is the expansion
`∏ᵢ ((xᵢ + yᵢ) choose αᵢ) = ∑_{β + β' = α} ∏ᵢ (xᵢ choose βᵢ) (yᵢ choose β'ᵢ)`. -/
@[simp]
theorem mvMahlerCoeff_comp_sumAdd (f : (ι → ℤ_[p]) → E) (γ : ι ⊕ ι → ℕ) :
    mvMahlerCoeff (f ∘ sumAdd) γ = mvMahlerCoeff f (γ ∘ Sum.inl + γ ∘ Sum.inr) := by
  -- `sumAdd` is additive and sends the basis vector of `k` to that of its underlying coordinate,
  -- so a forward difference of `f ∘ sumAdd` along `k` is a forward difference of `f`.
  let φ : (ι ⊕ ι → ℤ_[p]) →+ (ι → ℤ_[p]) := AddMonoidHom.mk' sumAdd fun z w ↦ by
    funext i
    simp only [sumAdd_apply, Pi.add_apply, comp_apply]
    abel
  have hφ (k : ι ⊕ ι) : φ (Pi.single k 1) = Pi.single (Sum.elim id id k) 1 := by
    funext i
    cases k <;> simp [φ, Pi.single_apply]
  induction hn : ∑ k, γ k using Nat.strong_induction_on generalizing f γ with
  | _ n ih =>
  by_cases hγ : γ = 0
  · subst hγ
    simp
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hγ
  have hΔ : Δ_[Pi.single k 1]^[γ k] (f ∘ sumAdd) =
      Δ_[Pi.single (Sum.elim id id k) 1]^[γ k] f ∘ sumAdd := by
    funext z
    rw [comp_apply, ← hφ]
    exact fwdDiff_iter_comp_addMonoidHom φ f _ _ z
  -- Lowering the `k`-th entry to `0` strictly decreases `|γ|`.
  have hlt := Fintype.sum_strictMono (update_lt_self_iff.2 (Nat.pos_of_ne_zero hk))
  rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter _ γ k, hΔ, ih _ (hn ▸ hlt) _ _ rfl,
    mvMahlerCoeff_fwdDiff_iter]
  congr 1
  funext i
  rcases k with k | k <;> rcases eq_or_ne i k with rfl | hik
  · simp [add_comm]
  · simp [hik]
  · simp [add_comm]
  · simp [hik]

end AddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]

/-- **Mahler coefficients of a reflection.** For a continuous function `f` on `ℤ_[p]^ι` and a
centre `c`, the Mahler coefficient of `x ↦ f (c - x)` at `γ` is bounded by any bound on the Mahler
coefficients of `f` at the multi-indices `γ + β` above `γ`. -/
theorem norm_mvMahlerCoeff_comp_sub_left_le (f : C(ι → ℤ_[p], E)) (c : ι → ℤ_[p]) {γ : ι → ℕ}
    {C : ℝ} (hf : ∀ β, ‖mvMahlerCoeff f (γ + β)‖ ≤ C) :
    ‖mvMahlerCoeff (fun x ↦ f (c - x)) γ‖ ≤ C := by
  induction hn : ∑ i, γ i using Nat.strong_induction_on generalizing f c γ with
  | _ n ih =>
  by_cases hγ : γ = 0
  · subst hγ
    simpa using (f.norm_coe_le_norm c).trans
      (norm_le_of_forall_norm_mvMahlerCoeff_le fun α ↦ by simpa using hf α)
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by simpa [funext_iff] using hγ
  -- Differencing `γ i` times along `i` turns the reflection of `f` about `c` into, up to sign, the
  -- reflection of the `γ i`-th difference `F` of `f` about `c - γ i • eᵢ`.
  let F : C(ι → ℤ_[p], E) := ⟨Δ_[Pi.single i 1]^[γ i] f, by
    rw [funext (fwdDiff_iter_eq_sum_shift _ _ _)]
    fun_prop⟩
  have hΔ : Δ_[Pi.single i 1]^[γ i] (fun x ↦ f (c - x)) =
      (-1 : ℤ) ^ γ i • fun x ↦ F (c - γ i • Pi.single i 1 - x) := by
    funext x
    rw [fwdDiff_iter_comp_sub_left, Pi.smul_apply, sub_right_comm]
    simp only [F, ContinuousMap.coe_mk]
  have hlt := Fintype.sum_strictMono (update_lt_self_iff.2 (Nat.pos_of_ne_zero hi))
  rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter _ γ i, hΔ, mvMahlerCoeff_smul]
  refine (IsUltrametricDist.norm_zsmul_le _ _).trans
    (ih _ (hn ▸ hlt) F _ (fun β ↦ ?_) rfl)
  have hγβ : update γ i 0 + β + Pi.single i (γ i) = γ + β := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [add_comm]
    · simp [hj]
  rw [ContinuousMap.coe_mk, mvMahlerCoeff_fwdDiff_iter, hγβ]
  exact hf β

end GroupLaw

/-! ### Mahler series -/

section Series

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]

/-- A single term `x ↦ (∏ i, x i choose α i) • a` of a multivariable Mahler series. -/
noncomputable def mvMahlerTerm (a : E) (α : ι → ℕ) : C(ι → ℤ_[p], E) :=
  (mvMahler α : C(ι → ℤ_[p], ℤ_[p])) • ContinuousMap.const (ι → ℤ_[p]) a

theorem mvMahlerTerm_apply (a : E) (α : ι → ℕ) (x : ι → ℤ_[p]) :
    mvMahlerTerm a α x = mvMahler α x • a := by
  simp [mvMahlerTerm]

@[simp]
theorem norm_mvMahlerTerm (a : E) (α : ι → ℕ) : ‖(mvMahlerTerm a α : C(ι → ℤ_[p], E))‖ = ‖a‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le_of_nonempty]
    exact fun x ↦ (norm_smul_le _ _).trans <|
      mul_le_of_le_one_left (norm_nonneg _) (norm_mvMahler_apply_le α x)
  · -- The value at the natural point `α` itself is `a`.
    refine le_trans ?_ <| (mvMahlerTerm a α).norm_coe_le_norm fun i ↦ (α i : ℤ_[p])
    simp [mvMahlerTerm_apply, mvMahler_natCast_apply]

/-- The Mahler coefficients of a single term `x ↦ (∏ i, x i choose γ i) • a` form the coordinate
vector of `a` at `γ`. -/
@[simp]
theorem mvMahlerCoeff_mvMahlerTerm [DecidableEq ι] (a : E) (γ α : ι → ℕ) :
    mvMahlerCoeff (mvMahlerTerm (p := p) a γ) α = if α = γ then a else 0 := by
  simp only [mvMahlerCoeff, mvMahlerTerm_apply, mvMahler_natCast_apply, Nat.cast_smul_eq_nsmul]
  simp only [← Nat.cast_smul_eq_nsmul ℤ, smul_smul, ← sum_smul, Nat.cast_prod, ← prod_mul_distrib]
  rw [← prod_univ_sum (t := fun i ↦ range (α i + 1))
    (f := fun i b ↦ (-1 : ℤ) ^ (α i - b) * (α i).choose b * b.choose (γ i))]
  simp [sum_range_neg_one_pow_sub_mul_choose_mul_choose, Fintype.prod_boole, funext_iff,
    ite_smul]

/-- The Mahler term with coefficient `1` is the binomial function itself. -/
@[simp]
theorem mvMahlerTerm_one (α : ι → ℕ) : mvMahlerTerm (1 : ℤ_[p]) α = mvMahler α := by
  ext x
  simp [mvMahlerTerm_apply]

/-- The Mahler coefficients of the binomial function `x ↦ ∏ i, x i choose α i` form the
coordinate vector at `α`. -/
@[simp]
theorem mvMahlerCoeff_mvMahler [DecidableEq ι] (α γ : ι → ℕ) :
    mvMahlerCoeff (⇑(mvMahler (p := p) α)) γ = if γ = α then 1 else 0 := by
  rw [← mvMahlerTerm_one, mvMahlerCoeff_mvMahlerTerm]

/-- A multivariable Mahler series `∑ α, (∏ i, x i choose α i) • a α`. -/
noncomputable def mvMahlerSeries (a : (ι → ℕ) → E) : C(ι → ℤ_[p], E) :=
  ∑' α, mvMahlerTerm (a α) α

variable [IsUltrametricDist E] [CompleteSpace E] {a : (ι → ℕ) → E}

/-- A multivariable Mahler series whose coefficients tend to zero converges. -/
theorem hasSum_mvMahlerSeries (ha : Tendsto a cofinite (𝓝 0)) :
    HasSum (fun α ↦ mvMahlerTerm (a α) α) (mvMahlerSeries a : C(ι → ℤ_[p], E)) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
  rw [tendsto_zero_iff_norm_tendsto_zero] at ha ⊢
  simpa only [norm_mvMahlerTerm] using ha

/-- A multivariable Mahler series is evaluated termwise. -/
theorem mvMahlerSeries_apply (ha : Tendsto a cofinite (𝓝 0)) (x : ι → ℤ_[p]) :
    mvMahlerSeries a x = ∑' α, mvMahler α x • a α := by
  simp only [mvMahlerSeries, tsum_apply (hasSum_mvMahlerSeries ha).summable, mvMahlerTerm_apply]

variable [DecidableEq ι]

/-- At a natural point `n`, a multivariable Mahler series is the finite sum over the
multi-indices `α ≤ n`. -/
theorem mvMahlerSeries_natCast_apply (ha : Tendsto a cofinite (𝓝 0)) (n : ι → ℕ) :
    mvMahlerSeries a (fun i ↦ (n i : ℤ_[p])) =
      ∑ α ∈ Fintype.piFinset fun i ↦ range (n i + 1), (∏ i, (n i).choose (α i)) • a α := by
  rw [mvMahlerSeries_apply ha, tsum_eq_sum (s := Fintype.piFinset fun i ↦ range (n i + 1))]
  · simp only [mvMahler_natCast_apply, Nat.cast_smul_eq_nsmul]
  · intro α hα
    obtain ⟨i, hi⟩ : ∃ i, n i < α i := by simpa [Fintype.mem_piFinset, Nat.lt_succ_iff] using hα
    rw [mvMahler_natCast_apply, prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt hi),
      Nat.cast_zero, zero_smul]

/-- The Mahler coefficients of a convergent multivariable Mahler series are its coefficients. -/
theorem mvMahlerCoeff_mvMahlerSeries (ha : Tendsto a cofinite (𝓝 0)) (α : ι → ℕ) :
    mvMahlerCoeff (mvMahlerSeries (p := p) a) α = a α := by
  -- `Δ^α (0)` is a finite combination of evaluations, so it can be applied termwise.
  have hs : HasSum (fun γ ↦ mvMahlerCoeff (mvMahlerTerm (a γ) γ) α)
      (mvMahlerCoeff (mvMahlerSeries a) α) :=
    hasSum_sum fun β _ ↦ ((ContinuousMap.evalCLM ℤ_[p] fun i ↦ (β i : ℤ_[p])).hasSum
      (hasSum_mvMahlerSeries (p := p) ha)).const_smul _
  simp only [mvMahlerCoeff_mvMahlerTerm] at hs
  simpa using hs.unique (hasSum_single α fun γ hγ ↦ by simp [Ne.symm hγ])

end Series

/-! ### Mahler's theorem -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E] [DecidableEq ι]

omit [CompleteSpace E] in
/-- The Mahler coefficients of a continuous function on `ℤ_[p]^ι` tend to zero along the cofinite
filter. -/
theorem tendsto_mvMahlerCoeff (f : C(ι → ℤ_[p], E)) :
    Tendsto (mvMahlerCoeff f) cofinite (𝓝 0) := by
  -- In the direction `i`, view `f` as a continuous function of the `i`-th coordinate with values
  -- in `C(ℤ_[p]^ι, E)`; its one-variable Mahler coefficients tend to zero.
  let g (i : ι) : C(ℤ_[p], C(ι → ℤ_[p], E)) :=
    (f.comp ⟨fun q : ℤ_[p] × (ι → ℤ_[p]) ↦ q.2 + q.1 • Pi.single i 1, by fun_prop⟩).curry
  have hg (i : ι) (n : ℕ) (y : ι → ℤ_[p]) : Δ_[Pi.single i 1]^[n] (⇑f) y = Δ_[1]^[n] (g i) 0 y := by
    simp [fwdDiff_iter_eq_sum_shift, g, Nat.cast_smul_eq_nsmul]
  have hle (i : ι) (α : ι → ℕ) : ‖mvMahlerCoeff f α‖ ≤ ‖Δ_[1]^[α i] (g i) 0‖ := by
    rw [mvMahlerCoeff_eq_mvMahlerCoeff_fwdDiff_iter f α i]
    exact norm_mvMahlerCoeff_le (fun β ↦ hg i _ _ ▸ (Δ_[1]^[α i] (g i) 0).norm_coe_le_norm _) _
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  have hN (i : ι) : ∃ N, ∀ n ≥ N, ‖Δ_[1]^[n] (g i) 0‖ < ε :=
    eventually_atTop.mp <| (tendsto_zero_iff_norm_tendsto_zero.mp
      (fwdDiff_tendsto_zero (g i))).eventually (gt_mem_nhds hε)
  choose N hN using hN
  refine (Set.Finite.pi (t := fun i ↦ Set.Iio (N i)) fun i ↦ Set.finite_Iio _).subset ?_
  intro α hα i _
  by_contra! h
  exact hα ((hle i α).trans_lt (hN i _ (not_lt.mp h)))

/-- **Mahler's theorem** in several variables: a continuous function on `ℤ_[p]^ι` is the sum of its
Mahler series. -/
theorem hasSum_mvMahler (f : C(ι → ℤ_[p], E)) :
    HasSum (fun α ↦ mvMahlerTerm (mvMahlerCoeff f α) α) f := by
  -- Both sides are continuous and agree at the natural points, which are dense.
  have h : mvMahlerSeries (p := p) (mvMahlerCoeff f) = f := by
    refine ContinuousMap.coe_injective ((DenseRange.piMap fun _ ↦ denseRange_natCast).equalizer
      (map_continuous _) (map_continuous f) (funext fun n ↦ ?_))
    have hn : (Pi.map (fun _ ↦ Nat.cast) n : ι → ℤ_[p]) = fun i ↦ (n i : ℤ_[p]) := rfl
    simp only [comp_apply, hn]
    rw [mvMahlerSeries_natCast_apply (tendsto_mvMahlerCoeff f),
      ← apply_natCast_eq_sum_mvMahlerCoeff]
  have hs := hasSum_mvMahlerSeries (p := p) (tendsto_mvMahlerCoeff f)
  rwa [h] at hs

/-- The norm of a continuous function on `ℤ_[p]^ι` is the supremum of the norms of its Mahler
coefficients. -/
theorem norm_eq_iSup_norm_mvMahlerCoeff (f : C(ι → ℤ_[p], E)) :
    ‖f‖ = ⨆ α, ‖mvMahlerCoeff f α‖ := by
  refine le_antisymm ?_ (ciSup_le (norm_mvMahlerCoeff_le_norm f))
  conv_lhs => rw [← (hasSum_mvMahler f).tsum_eq]
  simpa only [norm_mvMahlerTerm] using IsUltrametricDist.norm_tsum_le
    fun α ↦ mvMahlerTerm (p := p) (mvMahlerCoeff f α) α

end Theorem

/-- **Mahler's theorem** in several variables: for a finite set of variables `ι` and a complete
ultrametric normed `ℤ_[p]`-module `E`, sending a continuous function `f : ℤ_[p]^ι → E` to its family
of Mahler coefficients `Δ^α f (0)` is an isometric isomorphism onto the families tending to zero,
with inverse the Mahler series. It is linear over any semiring `S` acting on `E` by continuous maps,
such as `ℤ_[p]` or, for a `ℚ_[p]`-Banach space `E`, the field `ℚ_[p]`. -/
noncomputable def mvMahlerEquiv [DecidableEq ι] (S E : Type*) [Semiring S] [NormedAddCommGroup E]
    [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Module S E]
    [ContinuousConstSMul S E] : C(ι → ℤ_[p], E) ≃ₗᵢ[S] C₀(ι → ℕ, E) where
  toFun f := ⟨⟨mvMahlerCoeff f, continuous_of_discreteTopology⟩,
    cocompact_eq_cofinite (ι → ℕ) ▸ tendsto_mvMahlerCoeff f⟩
  invFun a := mvMahlerSeries a
  map_add' f g := by
    ext α
    exact mvMahlerCoeff_add f g α
  map_smul' c f := by
    ext α
    exact mvMahlerCoeff_smul c f α
  left_inv f := (hasSum_mvMahler f).tsum_eq
  right_inv a := ZeroAtInftyContinuousMap.ext <|
    mvMahlerCoeff_mvMahlerSeries (cocompact_eq_cofinite (ι → ℕ) ▸ zero_at_infty a)
  norm_map' f := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_eq_iSup_norm,
      norm_eq_iSup_norm_mvMahlerCoeff]
    -- The family built in `toFun` takes the value `mvMahlerCoeff f α` at `α` by construction.
    rfl

section Equiv

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E] [DecidableEq ι]
  {S : Type*} [Semiring S] [Module S E] [ContinuousConstSMul S E]

@[simp]
theorem mvMahlerEquiv_apply (f : C(ι → ℤ_[p], E)) :
    ⇑(mvMahlerEquiv S E f) = mvMahlerCoeff f :=
  (rfl)

@[simp]
theorem mvMahlerEquiv_symm_apply (a : C₀(ι → ℕ, E)) :
    (mvMahlerEquiv S E).symm a = mvMahlerSeries (p := p) a :=
  (rfl)

end Equiv

end TauCeti.PadicInt
