/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PPolynomial
public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RtPolynomial
public import TauCeti.Combinatorics.LatticePath.CompositionPolynomial
import TauCeti.Algebra.Polynomial.Reverse.Truncation
import TauCeti.Combinatorics.Enumerative.Composition.FirstPart
import TauCeti.Combinatorics.Enumerative.Composition.Refinement

/-!
# Kazhdan–Lusztig polynomials in the lattice-path polynomials of compositions

Let `d = ℓ(v) - ℓ(u)`. We expand the reciprocal difference `P(u, v) - q ^ d P(u, v)(1/q)` of a
Kazhdan–Lusztig polynomial in the polynomials `Ψ_α` and `Υ_γ` of
`TauCeti.Combinatorics.LatticePath.CompositionPolynomial`, with coefficients that depend only on
the tilde-R polynomials `Rt` of the interval.

For a composition `α = (α₁, …, α_l)` the *monomial coefficient*
(`CoxeterSystem.rtMonomialCoeff`) is
`b_α(u, v) = ∑_(u ≤ a₁ ≤ ⋯ ≤ a_(l-1) ≤ v) [q^α₁]Rt(u, a₁) [q^α₂]Rt(a₁, a₂) ⋯ [q^α_l]Rt(a_(l-1), v)`,
the entry at `(u, v)` of a product in the incidence algebra of Bruhat order. The *fundamental
coefficients* `c_γ(u, v)` (`CoxeterSystem.rtFundamentalCoeff`) are the integers with
`b_α = ∑_γ c_γ`, the sum over the compositions `γ` that `α` refines. The names are those of the
bases `M_α` and `L_γ` of quasisymmetric functions, since `∑_α b_α M_α = ∑_γ c_γ L_γ`.

Then, with sums over the compositions of all `n` with `1 ≤ n ≤ d`,

* `P - q ^ d P(1/q) = ∑_α (-1)^ℓ(α) b_α q^((d - |α|) / 2) Ψ_α`
  (`CoxeterSystem.pPolynomial_sub_reflect_eq_sum_psiPolynomial`),
* `P - q ^ d P(1/q) = ∑_γ c_γ q^((d - |γ|) / 2) Υ_γ`
  (`CoxeterSystem.pPolynomial_sub_reflect_eq_sum_upsilonPolynomial`),
* `P = ∑_γ c_γ q^((d - |γ|) / 2) L_(<|γ|/2)(Υ_γ)` for `u ≠ v`
  (`CoxeterSystem.pPolynomial_eq_sum_upsilonPolynomial_modByMonic`), where `L_(<n/2)` keeps the
  coefficients of `q ^ i` with `2 i < n`.

The exponents are exact halves whenever the coefficient does not vanish.

Brenti's formula is a sum of `q^((d - |Δ|) / 2) Υ_(C(Δ))` over the directed Bruhat paths `Δ` from
`u` to `v`, where `C(Δ)` records the descents of the reflection labels of `Δ` in a chosen reflection
order. The second expansion has the same shape and involves no reflection order. By
`CoxeterSystem.eq_rtFundamentalCoeff_of_forall_sum_eq`, any family of integers whose sums over the
compositions refined by `α` are the `b_α` consists of the coefficients `c_γ`; so to deduce Brenti's
formula it is enough to count, for each `α`, the paths whose labels increase along the blocks of
`α`. That count is not carried out here.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), §5.4 and
  Theorem 5.5.7.
* L. J. Billera and F. Brenti, *Quasisymmetric functions and Kazhdan–Lusztig polynomials*,
  Israel J. Math. 184 (2011), 317–348, for the quasisymmetric function of a Bruhat interval.
-/

public section
open Polynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Monomial coefficients -/

/-- The coefficients of `q ^ k` in the tilde-R polynomials, as an element of the incidence algebra
of Bruhat order. -/
noncomputable def rtCoeffIncidence (k : ℕ) :
    letI := cs.bruhatPartialOrder
    IncidenceAlgebra ℕ W := by
  let _ := cs.bruhatPartialOrder
  refine ⟨fun u v ↦ (cs.rtPolynomial u v).coeff k, fun u v h ↦ ?_⟩
  rw [rtPolynomial_eq_zero_of_not_bruhatLE (by rwa [← cs.bruhatPartialOrder_le]), coeff_zero]

/-- The entries of `CoxeterSystem.rtCoeffIncidence` are coefficients of tilde-R polynomials. -/
@[simp]
theorem rtCoeffIncidence_apply (k : ℕ) (u v : W) :
    cs.rtCoeffIncidence k u v = (cs.rtPolynomial u v).coeff k := (rfl)

variable [DecidableEq W]

/-- The monomial coefficient `b_α` of a composition `α = (α₁, …, α_l)`: the product in the incidence
algebra of Bruhat order of the coefficients of `q ^ α₁, …, q ^ α_l` in the tilde-R polynomials. Its
entry at `(u, v)` is the sum over the chains `u ≤ a₁ ≤ ⋯ ≤ a_(l-1) ≤ v` of the products of these
coefficients along the chain. -/
noncomputable def rtMonomialCoeff {n : ℕ} (α : Composition n) :
    letI := cs.bruhatPartialOrder
    IncidenceAlgebra ℕ W := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  exact (α.blocks.map cs.rtCoeffIncidence).prod

/-- The monomial coefficients as a product over the blocks of the composition. -/
theorem rtMonomialCoeff_def {n : ℕ} (α : Composition n) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.rtMonomialCoeff α = (α.blocks.map cs.rtCoeffIncidence).prod := (rfl)

/-- The monomial coefficient of the empty composition is the delta function. -/
@[simp]
theorem rtMonomialCoeff_of_composition_zero (α : Composition 0) (u v : W) :
    cs.rtMonomialCoeff α u v = if u = v then 1 else 0 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [rtMonomialCoeff_def, α.blocks_eq_nil.2 rfl, List.map_nil, List.prod_nil,
    IncidenceAlgebra.one_apply]

/-- The monomial coefficient of `(n)` is the coefficient of `q ^ n` in the tilde-R polynomial. -/
@[simp]
theorem rtMonomialCoeff_single {n : ℕ} (h : 0 < n) (u v : W) :
    cs.rtMonomialCoeff (Composition.single n h) u v = (cs.rtPolynomial u v).coeff n := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [rtMonomialCoeff_def, Composition.single_blocks, List.map_singleton, List.prod_singleton,
    rtCoeffIncidence_apply]

/-- The monomial coefficients of a concatenation are convolutions over the Bruhat interval. -/
theorem rtMonomialCoeff_append {m n : ℕ} (α : Composition m) (β : Composition n) (u v : W) :
    cs.rtMonomialCoeff (α.append β) u v =
      ∑ a ∈ (cs.interval_finite u v).toFinset,
        cs.rtMonomialCoeff α u a * cs.rtMonomialCoeff β a v := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  simp only [rtMonomialCoeff_def, Composition.append_blocks, List.map_append, List.prod_append]
  rw [IncidenceAlgebra.mul_apply, cs.bruhatLocallyFiniteOrder_Icc]

/-- Splitting off the first part `k` of a composition, whose remaining parts form `β`. -/
theorem rtMonomialCoeff_of_blocks_eq_cons {n k m : ℕ} {α : Composition n} {β : Composition m}
    (h : α.blocks = k :: β.blocks) (u v : W) :
    cs.rtMonomialCoeff α u v =
      ∑ a ∈ (cs.interval_finite u v).toFinset,
        (cs.rtPolynomial u a).coeff k * cs.rtMonomialCoeff β a v := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  simp only [rtMonomialCoeff_def, h, List.map_cons, List.prod_cons]
  rw [IncidenceAlgebra.mul_apply, cs.bruhatLocallyFiniteOrder_Icc]
  simp only [rtCoeffIncidence_apply]

variable {cs}

/-- A product of coefficients of tilde-R polynomials that does not vanish at `(u, v)` has total
exponent at most, and of the same parity as, the length difference. -/
private theorem length_of_prod_ne_zero (l : List ℕ) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    ∀ {u v : W}, (l.map cs.rtCoeffIncidence).prod u v ≠ 0 →
      cs.length u + l.sum ≤ cs.length v ∧ (cs.length u + l.sum) % 2 = cs.length v % 2 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  induction l with
  | nil =>
    intro u v h
    obtain rfl : u = v := by
      by_contra hne
      simp [hne] at h
    simp
  | cons k l ih =>
    intro u v h
    rw [List.map_cons, List.prod_cons, IncidenceAlgebra.mul_apply] at h
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 ha
    rw [rtCoeffIncidence_apply] at h₁
    have hua : cs.BruhatLE u a := by
      by_contra hua
      simp [hua] at h₁
    have hk := le_natDegree_of_ne_zero h₁
    rw [(cs.rtConditions_rtPolynomial.isMonicOfDegree hua).natDegree_eq] at hk
    have hpar := not_imp_comm.1 cs.rtConditions_rtPolynomial.coeff_eq_zero_of_mod_two_ne h₁
    have := hua.length_le
    have := ih h₂
    rw [List.sum_cons]
    omega

/-- If a monomial coefficient of size `n` does not vanish at `(u, v)`, then `n` is at most the
length difference. -/
theorem length_add_le_of_rtMonomialCoeff_ne_zero {n : ℕ} {α : Composition n} {u v : W}
    (h : cs.rtMonomialCoeff α u v ≠ 0) : cs.length u + n ≤ cs.length v := by
  simpa only [α.blocks_sum] using (length_of_prod_ne_zero α.blocks h).1

/-- If a monomial coefficient of size `n` does not vanish at `(u, v)`, then `n` has the parity of
the length difference. -/
theorem length_add_mod_two_eq_of_rtMonomialCoeff_ne_zero {n : ℕ} {α : Composition n} {u v : W}
    (h : cs.rtMonomialCoeff α u v ≠ 0) : (cs.length u + n) % 2 = cs.length v % 2 := by
  simpa only [α.blocks_sum] using (length_of_prod_ne_zero α.blocks h).2

variable (cs)

/-- The monomial coefficients vanish outside Bruhat order. -/
theorem rtMonomialCoeff_eq_zero_of_not_bruhatLE {n : ℕ} (α : Composition n) {u v : W}
    (h : ¬cs.BruhatLE u v) : cs.rtMonomialCoeff α u v = 0 := by
  let _ := cs.bruhatPartialOrder
  apply IncidenceAlgebra.apply_eq_zero_of_not_le _ (cs.rtMonomialCoeff α)
  rwa [cs.bruhatPartialOrder_le]

/-! ### Fundamental coefficients -/

/-- The fundamental coefficient `c_γ(u, v)` of a composition `γ`: the Möbius transform
`∑_α (-1)^(ℓ(γ) - ℓ(α)) b_α(u, v)` of the monomial coefficients, the sum over the compositions `α`
that `γ` refines. -/
noncomputable def rtFundamentalCoeff {n : ℕ} (γ : Composition n) (u v : W) : ℤ :=
  ∑ α : Composition n with α.boundaries ⊆ γ.boundaries,
    (-1) ^ (γ.length - α.length) * (cs.rtMonomialCoeff α u v : ℤ)

/-- The defining signed sum of a fundamental coefficient. -/
theorem rtFundamentalCoeff_def {n : ℕ} (γ : Composition n) (u v : W) :
    cs.rtFundamentalCoeff γ u v = ∑ α : Composition n with α.boundaries ⊆ γ.boundaries,
      (-1) ^ (γ.length - α.length) * (cs.rtMonomialCoeff α u v : ℤ) := (rfl)

/-- The fundamental coefficients vanish outside Bruhat order. -/
theorem rtFundamentalCoeff_eq_zero_of_not_bruhatLE {n : ℕ} (γ : Composition n) {u v : W}
    (h : ¬cs.BruhatLE u v) : cs.rtFundamentalCoeff γ u v = 0 := by
  simp [rtFundamentalCoeff_def, cs.rtMonomialCoeff_eq_zero_of_not_bruhatLE _ h]

variable {cs} in
/-- If a fundamental coefficient of size `n` does not vanish at `(u, v)`, then `n` is at most the
length difference. -/
theorem length_add_le_of_rtFundamentalCoeff_ne_zero {n : ℕ} {γ : Composition n} {u v : W}
    (h : cs.rtFundamentalCoeff γ u v ≠ 0) : cs.length u + n ≤ cs.length v := by
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact length_add_le_of_rtMonomialCoeff_ne_zero (Nat.cast_ne_zero.1 (right_ne_zero_of_mul hα))

variable {cs} in
/-- If a fundamental coefficient of size `n` does not vanish at `(u, v)`, then `n` has the parity
of the length difference. -/
theorem length_add_mod_two_eq_of_rtFundamentalCoeff_ne_zero {n : ℕ} {γ : Composition n} {u v : W}
    (h : cs.rtFundamentalCoeff γ u v ≠ 0) : (cs.length u + n) % 2 = cs.length v % 2 := by
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact length_add_mod_two_eq_of_rtMonomialCoeff_ne_zero
    (Nat.cast_ne_zero.1 (right_ne_zero_of_mul hα))

/-- The monomial coefficient of `α` is the sum of the fundamental coefficients of the compositions
that `α` refines. -/
theorem rtMonomialCoeff_eq_sum_rtFundamentalCoeff {n : ℕ} (α : Composition n) (u v : W) :
    (cs.rtMonomialCoeff α u v : ℤ) =
      ∑ γ : Composition n with γ.boundaries ⊆ α.boundaries, cs.rtFundamentalCoeff γ u v :=
  Composition.forall_eq_sum_boundaries_subset_iff.2 (fun γ ↦ cs.rtFundamentalCoeff_def γ u v) α

/-- The fundamental coefficients are the only integers whose sums over the compositions refined by
`α` are the monomial coefficients. -/
theorem eq_rtFundamentalCoeff_of_forall_sum_eq {n : ℕ} {u v : W} {c : Composition n → ℤ}
    (h : ∀ α : Composition n, (cs.rtMonomialCoeff α u v : ℤ) =
      ∑ γ : Composition n with γ.boundaries ⊆ α.boundaries, c γ) (γ : Composition n) :
    c γ = cs.rtFundamentalCoeff γ u v :=
  Composition.forall_eq_sum_boundaries_subset_iff.1 h γ

/-- The fundamental coefficient of `(n)` is the coefficient of `q ^ n` in the tilde-R polynomial. -/
@[simp]
theorem rtFundamentalCoeff_single {n : ℕ} (h : 0 < n) (u v : W) :
    cs.rtFundamentalCoeff (Composition.single n h) u v = (cs.rtPolynomial u v).coeff n := by
  rw [← rtMonomialCoeff_single cs h, rtMonomialCoeff_eq_sum_rtFundamentalCoeff,
    Finset.sum_eq_single_of_mem (Composition.single n h) (by simp)]
  intro γ hγ hne
  refine absurd (Composition.boundaries_injective ((Finset.mem_filter.1 hγ).2.antisymm ?_)) hne
  rw [Composition.boundaries_single, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨γ.zero_mem_boundaries, γ.last_mem_boundaries⟩


/-! ### The expansion -/

/-- The polynomial `Ψ_β` truncated below half the size of `β`, with the value `1` at the empty
composition. -/
private noncomputable def truncPsi {m : ℕ} (β : Composition m) : ℤ[X] :=
  if m = 0 then 1 else β.psiPolynomial %ₘ X ^ ((m + 1) / 2)

private theorem psiPolynomial_of_blocks_eq_cons {n k : ℕ} {α : Composition n}
    {β : Composition (n - k)} (h : α.blocks = k :: β.blocks) :
    α.psiPolynomial = (X - 1) ^ k * truncPsi β := by
  have hk : 0 < k := α.blocks_pos (h ▸ List.mem_cons_self)
  have hsum : k + (n - k) = n := by
    rw [← β.blocks_sum, ← List.sum_cons, ← h, α.blocks_sum]
  have hα : ((Composition.single k hk).append β).cast hsum = α := Composition.ext (by simp [h])
  rw [← hα, Composition.psiPolynomial_cast, truncPsi]
  split_ifs with h0
  · obtain rfl : k = n := by omega
    have hβ : ((Composition.single k hk).append β).cast hsum = Composition.single k hk :=
      Composition.ext (by simp [β.blocks_eq_nil.2 h0])
    rw [← Composition.psiPolynomial_cast _ hsum, hβ, Composition.psiPolynomial_single, mul_one]
  · exact Composition.psiPolynomial_single_append hk β h0

/-- Reindexing a double sum by the total `n = k + m`, when the terms with `k + m > N` vanish. -/
private theorem sum_Icc_sum_range_eq {M : Type*} [AddCommMonoid M] {N : ℕ} (G : ℕ → ℕ → M)
    (hG : ∀ k m, N < k + m → G k m = 0) :
    ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range (N + 1), G k m =
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, G k (n - k) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_of_injOn (fun x ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨n, k⟩ h ⟨n', k'⟩ h' heq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Icc, Set.mem_Icc] at h h'
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq ⊢
    omega
  · rintro ⟨n, k⟩ h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Icc, Set.mem_Icc,
      Finset.coe_range, Set.mem_Iio] at h ⊢
    omega
  · rintro ⟨k, m⟩ h h'
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h
    refine hG k m (not_le.1 fun hkm ↦ h' ⟨⟨k + m, k⟩, ?_, by simp⟩)
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Icc, Set.mem_Icc]
    omega

variable {cs}

/-- If the coefficient `c` vanishes unless `(d - n) / 2` is an exact half, that power of `q` can be
pulled out of the truncation below half of `d`. -/
private theorem smul_X_pow_mul_modByMonic {c : ℤ} {d n : ℕ}
    (h : c ≠ 0 → n ≤ d ∧ n % 2 = d % 2) (p : ℤ[X]) :
    (c • (X ^ ((d - n) / 2) * p)) %ₘ X ^ ((d + 1) / 2) =
      c • (X ^ ((d - n) / 2) * (p %ₘ X ^ ((n + 1) / 2))) := by
  by_cases hc : c = 0
  · simp [hc]
  have hd := h hc
  rw [smul_modByMonic, ← X_pow_mul_modByMonic_X_pow_half]
  congr 4
  omega

/-- The expansion of `P(u, v)` in truncated `Ψ` that follows from the expansion of
`P(u, v) - q ^ d P(u, v)(1/q)` in `Ψ`. The summation range may be enlarged. -/
private theorem pPolynomial_eq_sum_truncPsi {u v : W} (huv : cs.BruhatLE u v) {N : ℕ}
    (hN : cs.length v - cs.length u ≤ N)
    (h : cs.pPolynomial u v - reflect (cs.length v - cs.length u) (cs.pPolynomial u v) =
      ∑ n ∈ Finset.Icc 1 (cs.length v - cs.length u), ∑ α : Composition n,
        ((-1) ^ α.length * (cs.rtMonomialCoeff α u v : ℤ)) •
          (X ^ ((cs.length v - cs.length u - n) / 2) * α.psiPolynomial)) :
    cs.pPolynomial u v = ∑ m ∈ Finset.range (N + 1), ∑ β : Composition m,
      ((-1) ^ β.length * (cs.rtMonomialCoeff β u v : ℤ)) •
        (X ^ ((cs.length v - cs.length u - m) / 2) * truncPsi β) := by
  have hzero {m : ℕ} (β : Composition m) (hm : cs.length v - cs.length u < m) :
      cs.rtMonomialCoeff β u v = 0 := by
    by_contra hne
    have := length_add_le_of_rtMonomialCoeff_ne_zero hne
    omega
  obtain rfl | hne := eq_or_ne u v
  · rw [Finset.sum_eq_single_of_mem 0 (by simp)
      fun m _ hm ↦ Finset.sum_eq_zero fun β _ ↦ by simp [hzero β (by omega)]]
    have hlen : (default : Composition 0).length = 0 := by
      rw [← Composition.blocks_length, (Composition.blocks_eq_nil _).2 rfl, List.length_nil]
    simp [truncPsi, hlen]
  have hsub : Finset.Icc 1 (cs.length v - cs.length u) ⊆ Finset.range (N + 1) := by
    intro m
    rw [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [← sub_reflect_modByMonic_X_pow_half (cs.two_mul_natDegree_pPolynomial_lt huv hne), h,
    ← Finset.sum_subset hsub]
  · simp only [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [modByMonicHom_apply, smul_X_pow_mul_modByMonic fun hc ↦ ?_, truncPsi,
      ite_eq_right (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hm).1)]
    have hb : cs.rtMonomialCoeff β u v ≠ 0 := by
      rintro hb
      simp [hb] at hc
    have h₁ := length_add_le_of_rtMonomialCoeff_ne_zero hb
    have h₂ := length_add_mod_two_eq_of_rtMonomialCoeff_ne_zero hb
    omega
  · intro m _ hm
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    obtain rfl | hm0 := eq_or_ne m 0
    · simp [hne]
    · rw [Finset.mem_Icc] at hm
      simp [hzero β (by omega)]

/-- If neither the coefficient of `qᵏ` in the tilde-R polynomial of `(u, a)` nor the monomial
coefficient of `β` at `(a, v)` vanishes, then `k + |β|` is at most `ℓ(v) - ℓ(u)` and the halved
defects add up. -/
private theorem add_le_and_half_eq {u v a : W} (hua : cs.BruhatLE u a) {k m : ℕ}
    {β : Composition m} (hk : (cs.rtPolynomial u a).coeff k ≠ 0)
    (hm : cs.rtMonomialCoeff β a v ≠ 0) :
    k + m ≤ cs.length v - cs.length u ∧ (cs.length v - cs.length u - (k + m)) / 2 =
      (cs.length a - cs.length u - k) / 2 + (cs.length v - cs.length a - m) / 2 := by
  have hkle := le_natDegree_of_ne_zero hk
  rw [(cs.rtConditions_rtPolynomial.isMonicOfDegree hua).natDegree_eq] at hkle
  have hpar := not_imp_comm.1 cs.rtConditions_rtPolynomial.coeff_eq_zero_of_mod_two_ne hk
  have h₁ := length_add_le_of_rtMonomialCoeff_ne_zero hm
  have h₂ := length_add_mod_two_eq_of_rtMonomialCoeff_ne_zero hm
  have hle := hua.length_le
  omega

/-- The product `R(u, a) P(a, v)`, expanded in both factors, for `u ≠ a`. -/
private theorem rPolynomial_mul_eq_sum {u v a : W} (hua : cs.BruhatLE u a) (hne : a ≠ u)
    {N : ℕ} (hN : cs.length a - cs.length u ≤ N) {P : ℤ[X]}
    (hP : P = ∑ m ∈ Finset.range (N + 1), ∑ β : Composition m,
      ((-1) ^ β.length * (cs.rtMonomialCoeff β a v : ℤ)) •
        (X ^ ((cs.length v - cs.length a - m) / 2) * truncPsi β)) :
    cs.rPolynomial u a * P = ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range (N + 1),
      ∑ β : Composition m,
        ((-1) ^ β.length * (((cs.rtPolynomial u a).coeff k * cs.rtMonomialCoeff β a v : ℕ) : ℤ)) •
          (X ^ ((cs.length v - cs.length u - (k + m)) / 2) * ((X - 1) ^ k * truncPsi β)) := by
  have hR : cs.rPolynomial u a = ∑ k ∈ Finset.Icc 1 N, ((cs.rtPolynomial u a).coeff k : ℤ[X]) *
      (X ^ ((cs.length a - cs.length u - k) / 2) * (X - 1) ^ k) := by
    rw [rPolynomial_eq_sum_coeff_rtPolynomial hN]
    refine (Finset.sum_subset (fun k ↦ ?_) fun k _ hk ↦ ?_).symm
    · rw [Finset.mem_Icc, Finset.mem_range]
      omega
    · obtain rfl : k = 0 := by
        rw [Finset.mem_Icc] at hk
        simp_all only [Finset.mem_range]
        omega
      simp [hne.symm]
  rw [hR, hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases hk : (cs.rtPolynomial u a).coeff k = 0
  · simp [hk]
  by_cases hm : cs.rtMonomialCoeff β a v = 0
  · simp [hm]
  rw [(add_le_and_half_eq hua hk hm).2, pow_add]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- The expansion in the polynomials `Ψ`, summed by the first part of the composition. -/
private theorem sum_psiPolynomial_eq_neg_sum (u v : W) :
    ∑ n ∈ Finset.Icc 1 (cs.length v - cs.length u), ∑ α : Composition n,
        ((-1) ^ α.length * (cs.rtMonomialCoeff α u v : ℤ)) •
          (X ^ ((cs.length v - cs.length u - n) / 2) * α.psiPolynomial) =
      -∑ a ∈ (cs.interval_finite u v).toFinset, ∑ k ∈ Finset.Icc 1 (cs.length v - cs.length u),
        ∑ m ∈ Finset.range (cs.length v - cs.length u + 1), ∑ β : Composition m,
          ((-1) ^ β.length *
              (((cs.rtPolynomial u a).coeff k * cs.rtMonomialCoeff β a v : ℕ) : ℤ)) •
            (X ^ ((cs.length v - cs.length u - (k + m)) / 2) * ((X - 1) ^ k * truncPsi β)) := by
  -- Move the sum over the intermediate vertex `a` inside.
  have hswap (G : W → ℕ → (m : ℕ) → Composition m → ℤ[X]) (K : Finset ℕ) (L : Finset ℕ) :
      ∑ a ∈ (cs.interval_finite u v).toFinset, ∑ k ∈ K, ∑ m ∈ L, ∑ β : Composition m, G a k m β =
        ∑ k ∈ K, ∑ m ∈ L, ∑ β : Composition m,
          ∑ a ∈ (cs.interval_finite u v).toFinset, G a k m β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  have hinner (k m : ℕ) (β : Composition m) (p : ℤ[X]) :
      ∑ a ∈ (cs.interval_finite u v).toFinset, ((-1) ^ β.length *
          (((cs.rtPolynomial u a).coeff k * cs.rtMonomialCoeff β a v : ℕ) : ℤ)) • p =
        ((-1) ^ β.length * ((∑ a ∈ (cs.interval_finite u v).toFinset,
          (cs.rtPolynomial u a).coeff k * cs.rtMonomialCoeff β a v : ℕ) : ℤ)) • p := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_smul]
  simp only [hswap, hinner, ← Finset.sum_neg_distrib]
  rw [sum_Icc_sum_range_eq]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    refine Composition.sum_eq_sum_Icc_sum (by rw [Finset.mem_Icc] at hn; omega) _ _
      fun α k β h ↦ ?_
    have hlen : α.length = β.length + 1 := by
      rw [← Composition.blocks_length, h, List.length_cons, Composition.blocks_length]
    have hsum : k + (n - k) = n := by
      rw [← β.blocks_sum, ← List.sum_cons, ← h, α.blocks_sum]
    rw [cs.rtMonomialCoeff_of_blocks_eq_cons h, psiPolynomial_of_blocks_eq_cons h, hlen, hsum,
      pow_succ, mul_neg_one, neg_mul, neg_smul]
  · intro k m hkm
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [Finset.sum_eq_zero fun a ha ↦ ?_]
    · simp
    · by_contra h
      obtain ⟨hk, hm⟩ := mul_ne_zero_iff.1 h
      have := (add_le_and_half_eq ((Set.Finite.mem_toFinset _).1 ha).1 hk hm).1
      omega

variable (cs)

/-- **Expansion of the reciprocal difference in the polynomials `Ψ`.** With `d = ℓ(v) - ℓ(u)`,
`P(u, v) - q ^ d P(u, v)(1/q) = ∑_α (-1)^ℓ(α) b_α(u, v) q^((d - n) / 2) Ψ_α`, the sum over the
compositions `α` of all `n` with `1 ≤ n ≤ d`. -/
theorem pPolynomial_sub_reflect_eq_sum_psiPolynomial (u v : W) :
    cs.pPolynomial u v - reflect (cs.length v - cs.length u) (cs.pPolynomial u v) =
      ∑ n ∈ Finset.Icc 1 (cs.length v - cs.length u), ∑ α : Composition n,
        ((-1) ^ α.length * (cs.rtMonomialCoeff α u v : ℤ)) •
          (X ^ ((cs.length v - cs.length u - n) / 2) * α.psiPolynomial) := by
  induction hd : cs.length v - cs.length u using Nat.strong_induction_on generalizing u with
  | ind N ih =>
    subst hd
    rw [sum_psiPolynomial_eq_neg_sum]
    by_cases huv : cs.BruhatLE u v
    swap
    · have hempty : (cs.interval_finite u v).toFinset = ∅ := by
        ext a
        simpa using fun hua hav ↦ huv (hua.trans hav)
      simp [cs.pPolynomial_eq_zero_of_not_bruhatLE huv, hempty]
    rw [← neg_sub, cs.pConditions_pPolynomial.reflect_sub_self_eq_sum huv, neg_inj]
    refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans (Finset.sum_erase _ ?_)
    · obtain ⟨hua, hav, hlt⟩ := cs.bruhatLE_and_length_sub_lt_of_mem_interval_erase ha
      have hle := hav.length_le
      exact rPolynomial_mul_eq_sum hua (Finset.ne_of_mem_erase ha) (by omega)
        (pPolynomial_eq_sum_truncPsi hav hlt.le (ih _ hlt a rfl))
    · refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun m _ ↦
        Finset.sum_eq_zero fun β _ ↦ ?_
      have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hk).1
      simp [Polynomial.coeff_one, hk0]

/-- **Expansion of the reciprocal difference in the polynomials `Υ`.** With `d = ℓ(v) - ℓ(u)`,
`P(u, v) - q ^ d P(u, v)(1/q) = ∑_γ c_γ(u, v) q^((d - n) / 2) Υ_γ`, the sum over the compositions
`γ` of all `n` with `1 ≤ n ≤ d`. -/
theorem pPolynomial_sub_reflect_eq_sum_upsilonPolynomial (u v : W) :
    cs.pPolynomial u v - reflect (cs.length v - cs.length u) (cs.pPolynomial u v) =
      ∑ n ∈ Finset.Icc 1 (cs.length v - cs.length u), ∑ γ : Composition n,
        cs.rtFundamentalCoeff γ u v •
          (X ^ ((cs.length v - cs.length u - n) / 2) * γ.upsilonPolynomial) := by
  rw [cs.pPolynomial_sub_reflect_eq_sum_psiPolynomial]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [cs.rtMonomialCoeff_eq_sum_rtFundamentalCoeff,
    Composition.upsilonPolynomial_eq_sum_psiPolynomial, Finset.mul_sum, Finset.sum_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun γ ↦ {α : Composition n | γ.boundaries ⊆ α.boundaries}) (by simp)]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- **Nonrecursive formula for Kazhdan–Lusztig polynomials in the polynomials `Υ`.** For `u ≠ v`
and `d = ℓ(v) - ℓ(u)`, `P(u, v) = ∑_γ c_γ(u, v) q^((d - n) / 2) L_(<n/2)(Υ_γ)`, the sum over the
compositions `γ` of all `n` with `1 ≤ n ≤ d`, where `L_(<n/2)` keeps the coefficients of `q ^ i`
with `2 i < n`. -/
theorem pPolynomial_eq_sum_upsilonPolynomial_modByMonic {u v : W} (hne : u ≠ v) :
    cs.pPolynomial u v =
      ∑ n ∈ Finset.Icc 1 (cs.length v - cs.length u), ∑ γ : Composition n,
        cs.rtFundamentalCoeff γ u v • (X ^ ((cs.length v - cs.length u - n) / 2) *
          (γ.upsilonPolynomial %ₘ X ^ ((n + 1) / 2))) := by
  by_cases huv : cs.BruhatLE u v
  · rw [← sub_reflect_modByMonic_X_pow_half (cs.two_mul_natDegree_pPolynomial_lt huv hne),
      cs.pPolynomial_sub_reflect_eq_sum_upsilonPolynomial]
    simp only [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun γ _ ↦
      smul_X_pow_mul_modByMonic (fun hc ↦ ?_) _
    have h₁ := length_add_le_of_rtFundamentalCoeff_ne_zero hc
    have h₂ := length_add_mod_two_eq_of_rtFundamentalCoeff_ne_zero hc
    omega
  · rw [cs.pPolynomial_eq_zero_of_not_bruhatLE huv]
    refine (Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_).symm
    rw [cs.rtFundamentalCoeff_eq_zero_of_not_bruhatLE γ huv, zero_smul]

end CoxeterSystem
