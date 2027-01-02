/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Composition
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Gap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Integral Cartan gaps and integral Anosov representations

This file supplies the non-archimedean half of `HigherTeichmullerTheoryDictionary` §3.2 and §4.1.
For a commutative ring `R`, a field `K` with an `R`-algebra structure and a unit `ϖ` of `K`, an
exponent vector `a : Fin d → ℤ` is a vector of Cartan exponents of `g ∈ GL_d(K)` when `a` is
monotone and `g` lies in the `GL_d(R)` double coset of the diagonal matrix with entries `ϖ ^ a i`
(`IsCartanExponents`). The integral `k`-th gap `ν_k = a_k - a_{k-1}` of `a` is `exponentGap a k`
from `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Gap`.

Over a discrete valuation ring `R` with fraction field `K`, and for a uniformizer `ϖ` of `R`,
the Cartan exponents of `g` are the unique monotone vector with this property
(`isCartanExponents_iff_eq_cartanExponents`), and they are the canonical `cartanExponents g R`.
The main results are:

* `isIntegralKAnosov_iff_of_generators`: the integral `k`-Anosov condition does not depend on the
  finite generating family; the proof compares word lengths only.
* `abs_prefixSum_cartanExponents_conj_sub_le` and `abs_cartanGap_conj_sub_le`: under conjugation by
  `h`, prefix sums of the Cartan exponents change by at most `-(s_k(h) + s_k(h⁻¹))`; summing
  those bounds over `i ≤ d` gives the explicit nonnegative constant `cartanConjConstant h`, and
  each integral Cartan gap changes by at most `4 * cartanConjConstant h`.
* `isIntegralKAnosov_conj_iff` and `IsIntegralKAnosov.conj`: over the fraction field of a discrete
  valuation ring, being `k`-Anosov in integral form is invariant under conjugation by
  `GL_d(K)`, for every generating family.
* `isIntegralKAnosov_iff_forall_cartanGap`: over a discrete valuation ring the definition agrees
  with the linearly growing `cartanGap` formulation.
* `isIntegralKAnosov_iff_of_uniformizer`: the integral Anosov condition does not depend on the
  chosen uniformizer of the discrete valuation ring.
* `isIntegralKAnosov_of_finite`: every representation of a finite group is `k`-Anosov in integral
  form.
* `not_isIntegralKAnosov_of_infinite_of_gap_zero`: for an infinite group with a finite generating
  family, the integral Anosov condition fails for `k` outside `1 ≤ k < d` whenever every value has
  Cartan exponents.
* `isIntegralKAnosov_iff_finite_of_gap_zero_DVR`: over a discrete valuation ring, for `k` outside
  `1 ≤ k < d`, the integral Anosov condition holds exactly for finite groups.

The path is the one described in the roadmap: the sum `a_0 + ⋯ + a_i` of the smallest `i + 1`
Cartan exponents is the minimum valuation of an `(i + 1)`-minor, and Cauchy–Binet gives its
superadditivity under multiplication (`add_prefixSum_cartanExponents_le_mul` in
`Cartan/Composition.lean`). Writing `s_k` for the sum of the first `k` exponents, this gives
`|s_k(h g h⁻¹) - s_k(g)| ≤ -(s_k(h) + s_k(h⁻¹))`, and `ν_k = s_{k+1} - 2 s_k + s_{k-1}` turns
this into the gap bound. The conjugation invariance of the integral Anosov condition follows by
adjusting the additive constant `C`.

## References

* O. Guichard, F. Kassel and A. Wienhard, *Anosov representations and proper actions*,
  Geom. Topol. 21 (2017), 485–584 (GGKW17), Remarks 1.6(a), p. 4 and §2.2.
* K. Tsouvalas, *Robust quasi-isometric embeddings inapproximable by Anosov representations*,
  arXiv:2402.09339 (Tso26), Definition 2.3, p. 4.
-/

public section

open DoubleCoset TauCeti
open scoped BigOperators

namespace TauCeti

/-- `a` is a vector of Cartan exponents `a_0 ≤ ⋯ ≤ a_{d-1}` of `g ∈ GL_d(K)`, for `K` an
`R`-algebra and `ϖ ∈ Kˣ`: `a` is monotone and `g` lies in
`GL_d(R) · diag(ϖ^{a_0}, …, ϖ^{a_{d-1}}) · GL_d(R)`. -/
def IsCartanExponents (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K] (ϖ : Kˣ)
    {d : ℕ} (g : GL (Fin d) K) (a : Fin d → ℤ) : Prop :=
  Monotone a ∧ g ∈ DoubleCoset.doubleCoset
    (Matrix.GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i)
    (Matrix.GeneralLinearGroup.map (n := Fin d) (algebraMap R K)).range
    (Matrix.GeneralLinearGroup.map (n := Fin d) (algebraMap R K)).range

end TauCeti

namespace Matrix.GeneralLinearGroup

section CartanExponents

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {d : ℕ}

/-- Over a discrete valuation ring and for a uniformizer, the Cartan exponents of `g` are the
unique exponent vector satisfying `IsCartanExponents`: `IsCartanExponents R ϖ g a` holds exactly
when `a = g.cartanExponents R`. -/
theorem isCartanExponents_iff_eq_cartanExponents {ϖ₀ : R} (hϖ₀ : Irreducible ϖ₀) {ϖ : Kˣ}
    (hϖ : algebraMap R K ϖ₀ = ϖ) (g : GL (Fin d) K) (a : Fin d → ℤ) :
    TauCeti.IsCartanExponents R ϖ g a ↔ a = g.cartanExponents R := by
  rw [TauCeti.IsCartanExponents, eq_comm]
  exact (cartanExponents_eq_iff hϖ₀ hϖ g a).symm

/-- Every invertible matrix has Cartan exponents. -/
theorem exists_isCartanExponents {ϖ₀ : R} (hϖ₀ : Irreducible ϖ₀) {ϖ : Kˣ}
    (hϖ : algebraMap R K ϖ₀ = ϖ) (g : GL (Fin d) K) :
    ∃ a : Fin d → ℤ, TauCeti.IsCartanExponents R ϖ g a :=
  ⟨g.cartanExponents R, (isCartanExponents_iff_eq_cartanExponents hϖ₀ hϖ g _).2 rfl⟩

/-- Cartan exponents are unique. -/
theorem isCartanExponents_unique {ϖ₀ : R} (hϖ₀ : Irreducible ϖ₀) {ϖ : Kˣ}
    (hϖ : algebraMap R K ϖ₀ = ϖ) {g : GL (Fin d) K} {a b : Fin d → ℤ}
    (ha : TauCeti.IsCartanExponents R ϖ g a) (hb : TauCeti.IsCartanExponents R ϖ g b) :
    a = b := by
  rw [isCartanExponents_iff_eq_cartanExponents hϖ₀ hϖ g a] at ha
  rw [isCartanExponents_iff_eq_cartanExponents hϖ₀ hϖ g b] at hb
  rw [ha, hb]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A diagonal matrix `diag(ϖ ^ a_i)` has `a` as Cartan exponents exactly when `a` is
monotone. -/
theorem isCartanExponents_diagonal {ϖ : Kˣ} (a : Fin d → ℤ) :
    TauCeti.IsCartanExponents R ϖ (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i) a ↔
      Monotone a := by
  constructor
  · exact fun h => h.1
  · intro ha
    exact ⟨ha, mem_doubleCoset_self (map (n := Fin d) (algebraMap R K)).range
      (map (n := Fin d) (algebraMap R K)).range
      (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i)⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- For any `a`, the diagonal matrix `diag(ϖ ^ a_i)` has as Cartan exponents the sorted entries
of `a`. -/
theorem isCartanExponents_diagonal_sort {ϖ : Kˣ} (a : Fin d → ℤ) :
    TauCeti.IsCartanExponents R ϖ (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i)
      (a ∘ Tuple.sort a) := by
  refine ⟨Tuple.monotone_sort a, ?_⟩
  exact (doubleCoset_diagGL_comp_perm (algebraMap R K) (fun i ↦ ϖ ^ a i) (Tuple.sort a)).symm ▸
    mem_doubleCoset_self (map (n := Fin d) (algebraMap R K)).range
      (map (n := Fin d) (algebraMap R K)).range
      (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The identity matrix has the zero vector as Cartan exponents. -/
@[simp]
theorem isCartanExponents_one {ϖ : Kˣ} :
    TauCeti.IsCartanExponents R ϖ (1 : GL (Fin d) K) (0 : Fin d → ℤ) := by
  refine ⟨fun _ _ _ => le_refl 0, ?_⟩
  have h := mem_doubleCoset_self (map (n := Fin d) (algebraMap R K)).range
    (map (n := Fin d) (algebraMap R K)).range (1 : GL (Fin d) K)
  simpa using h

/-- The Cartan exponents do not depend on the chosen uniformizer. -/
theorem isCartanExponents_iff_of_irreducible {ϖ₁ ϖ₂ : Kˣ} {ϖ₀₁ ϖ₀₂ : R}
    (hϖ₀₁ : Irreducible ϖ₀₁) (hϖ₁ : algebraMap R K ϖ₀₁ = ϖ₁)
    (hϖ₀₂ : Irreducible ϖ₀₂) (hϖ₂ : algebraMap R K ϖ₀₂ = ϖ₂)
    (g : GL (Fin d) K) (a : Fin d → ℤ) :
    TauCeti.IsCartanExponents R ϖ₁ g a ↔ TauCeti.IsCartanExponents R ϖ₂ g a := by
  rw [isCartanExponents_iff_eq_cartanExponents hϖ₀₁ hϖ₁,
    isCartanExponents_iff_eq_cartanExponents hϖ₀₂ hϖ₂]

/-- The integral Cartan gap at a nonexceptional index is
`ν_k = s_{k+1} - 2 s_k + s_{k-1}` in terms of prefix sums of the Cartan exponents. -/
theorem cartanGap_eq_prefixSum (g : GL (Fin d) K) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    g.cartanGap R k = prefixSum (k + 1) (g.cartanExponents R) -
      2 * prefixSum k (g.cartanExponents R) + prefixSum (k - 1) (g.cartanExponents R) := by
  have hk_eq : g.cartanExponents R ⟨k, hkd⟩ =
      prefixSum (k + 1) (g.cartanExponents R) - prefixSum k (g.cartanExponents R) := by
    rw [prefixSum_succ hkd]
    ring
  have hk_prev : g.cartanExponents R ⟨k - 1, by omega⟩ =
      prefixSum k (g.cartanExponents R) - prefixSum (k - 1) (g.cartanExponents R) := by
    have h := prefixSum_succ (k := k - 1) (by omega : k - 1 < d) (g.cartanExponents R)
    rw [show k - 1 + 1 = k by omega] at h
    rw [h]
    ring
  rw [cartanGap_def, exponentGap_eq_sub _ hkd, hk_eq, hk_prev]
  ring

/-- Under conjugation by `h`, a prefix sum of the Cartan exponents changes by at most
`-(s_k(h) + s_k(h⁻¹))`, a nonnegative integer. -/
theorem abs_prefixSum_cartanExponents_conj_sub_le (h g : GL (Fin d) K) (k : ℕ) :
    |prefixSum k ((h * g * h⁻¹).cartanExponents R) - prefixSum k (g.cartanExponents R)| ≤
      -(prefixSum k (h.cartanExponents R) + prefixSum k (h⁻¹.cartanExponents R)) := by
  have hlow : prefixSum k (h.cartanExponents R) + prefixSum k (g.cartanExponents R) +
      prefixSum k (h⁻¹.cartanExponents R) ≤
      prefixSum k ((h * g * h⁻¹).cartanExponents R) := by
    have h1 := add_prefixSum_cartanExponents_le_mul (R := R) h g k
    have h2 := add_prefixSum_cartanExponents_le_mul (R := R) (h * g) h⁻¹ k
    linarith
  have hup : prefixSum k ((h * g * h⁻¹).cartanExponents R) +
      prefixSum k (h.cartanExponents R) + prefixSum k (h⁻¹.cartanExponents R) ≤
      prefixSum k (g.cartanExponents R) := by
    have h3 := add_prefixSum_cartanExponents_le_mul (R := R) h⁻¹ (h * g * h⁻¹) k
    have h4 := add_prefixSum_cartanExponents_le_mul (R := R) (h⁻¹ * (h * g * h⁻¹)) h k
    have hg_eq : h⁻¹ * (h * g * h⁻¹) * h = g := by group
    rw [hg_eq] at h4
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- A nonnegative integer bounding the change of every prefix sum of the Cartan exponents under
conjugation by `h`: the sum over `i ≤ d` of `-(s_i(h) + s_i(h⁻¹))`. It is the constant in the
prefix-sum bound; the corresponding bound for every integral Cartan gap is
`4 * cartanConjConstant h` (`abs_cartanGap_conj_sub_le`). -/
noncomputable def cartanConjConstant (h : GL (Fin d) K) : ℤ :=
  Finset.sum (Finset.range (d + 1)) fun i =>
    -(prefixSum i (h.cartanExponents R) + prefixSum i (h⁻¹.cartanExponents R))

/-- The conjugation constant is nonnegative. -/
theorem cartanConjConstant_nonneg (h : GL (Fin d) K) :
    0 ≤ cartanConjConstant (R := R) h := by
  refine Finset.sum_nonneg fun i _ => ?_
  have := add_prefixSum_cartanExponents_le_mul (R := R) h h⁻¹ i
  have hB : prefixSum i (h.cartanExponents R) + prefixSum i (h⁻¹.cartanExponents R) ≤ 0 := by
    simpa [cartanExponents_one] using this
  linarith

/-- Each summand of the conjugation constant is at most the constant itself. -/
theorem prefixSum_conj_sub_le_conjConstant (h : GL (Fin d) K) {i : ℕ} (hi : i ≤ d) :
    -(prefixSum i (h.cartanExponents R) + prefixSum i (h⁻¹.cartanExponents R)) ≤
      cartanConjConstant (R := R) h := by
  have hmem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hnonneg : ∀ j ∈ Finset.range (d + 1),
      0 ≤ -(prefixSum j (h.cartanExponents R) + prefixSum j (h⁻¹.cartanExponents R)) := by
    intro j _
    have := add_prefixSum_cartanExponents_le_mul (R := R) h h⁻¹ j
    have hB : prefixSum j (h.cartanExponents R) + prefixSum j (h⁻¹.cartanExponents R) ≤ 0 := by
      simpa [cartanExponents_one] using this
    linarith
  simpa [cartanConjConstant] using Finset.single_le_sum hnonneg hmem

/-- Every integral Cartan gap changes under conjugation by `h` by at most
`4 * cartanConjConstant h`. -/
theorem abs_cartanGap_conj_sub_le (h g : GL (Fin d) K) (k : ℕ) :
    |(h * g * h⁻¹).cartanGap R k - g.cartanGap R k| ≤
      4 * cartanConjConstant (R := R) h := by
  by_cases hk : 1 ≤ k ∧ k < d
  · obtain ⟨hk1, hkd⟩ := hk
    have hgap_h := cartanGap_eq_prefixSum (R := R) (g := h * g * h⁻¹) hk1 hkd
    have hgap_g := cartanGap_eq_prefixSum (R := R) (g := g) hk1 hkd
    set x : ℤ := prefixSum (k + 1) ((h * g * h⁻¹).cartanExponents R) -
      prefixSum (k + 1) (g.cartanExponents R)
    set y : ℤ := prefixSum k ((h * g * h⁻¹).cartanExponents R) -
      prefixSum k (g.cartanExponents R)
    set z : ℤ := prefixSum (k - 1) ((h * g * h⁻¹).cartanExponents R) -
      prefixSum (k - 1) (g.cartanExponents R)
    have hdiff : (h * g * h⁻¹).cartanGap R k - g.cartanGap R k = x - 2 * y + z := by
      rw [hgap_h, hgap_g]
      simp only [x, y, z]
      ring
    have hx : |x| ≤ -(prefixSum (k + 1) (h.cartanExponents R) +
        prefixSum (k + 1) (h⁻¹.cartanExponents R)) := by
      simpa [x] using abs_prefixSum_cartanExponents_conj_sub_le (R := R) h g (k + 1)
    have hy : |y| ≤ -(prefixSum k (h.cartanExponents R) +
        prefixSum k (h⁻¹.cartanExponents R)) := by
      simpa [y] using abs_prefixSum_cartanExponents_conj_sub_le (R := R) h g k
    have hz : |z| ≤ -(prefixSum (k - 1) (h.cartanExponents R) +
        prefixSum (k - 1) (h⁻¹.cartanExponents R)) := by
      simpa [z] using abs_prefixSum_cartanExponents_conj_sub_le (R := R) h g (k - 1)
    have hxb := prefixSum_conj_sub_le_conjConstant (R := R) h (i := k + 1) (by omega)
    have hyb := prefixSum_conj_sub_le_conjConstant (R := R) h (i := k) (by omega)
    have hzb := prefixSum_conj_sub_le_conjConstant (R := R) h (i := k - 1) (by omega)
    have htri : |x - 2 * y + z| ≤ |x| + 2 * |y| + |z| := by
      have h1 : |x - 2 * y + z| ≤ |x - 2 * y| + |z| := abs_add_le _ _
      have h2 : |x - 2 * y| ≤ |x| + 2 * |y| := by
        have h := abs_add_le x (-2 * y)
        have habs : |-2 * y| = 2 * |y| := by rw [abs_mul, abs_neg, abs_two]
        rw [show x + (-2 * y) = x - 2 * y by ring, habs] at h
        exact h
      linarith
    rw [hdiff]
    linarith
  · have hzero : ∀ g : GL (Fin d) K, g.cartanGap R k = 0 := by
      intro g
      rcases lt_or_ge k 1 with hlt | hge
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
      · have hkd : d ≤ k := by omega
        exact cartanGap_of_le (R := R) g hkd
    rw [hzero, hzero, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) (cartanConjConstant_nonneg (R := R) h)

end CartanExponents

end Matrix.GeneralLinearGroup

namespace Group.Generators

open Matrix.GeneralLinearGroup

/-- A homomorphism `ρ : Γ →* GL_d(K)` is `k`-Anosov in integral form for the generating family
`S` when the integral `k`-th gap of the Cartan exponents of `ρ γ` has a positive linear lower
bound in the word length, for every choice of Cartan exponents of `ρ γ`. -/
def IsIntegralKAnosov {Γ ι : Type*} [Group Γ] (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (ϖ : Kˣ) {d : ℕ} (S : Group.Generators Γ ι) (k : ℕ)
    (ρ : Γ →* GL (Fin d) K) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : Γ) (a : Fin d → ℤ),
    TauCeti.IsCartanExponents R ϖ (ρ γ) a →
      c * (S.wordLength γ : ℝ) - C ≤ (TauCeti.exponentGap a k : ℝ)

/-- The defining form of the integral `k`-Anosov condition. -/
theorem isIntegralKAnosov_iff {Γ ι : Type*} [Group Γ] {R : Type*} [CommRing R] {K : Type*}
    [Field K] [Algebra R K] {ϖ : Kˣ} {d : ℕ} {S : Group.Generators Γ ι} {k : ℕ}
    {ρ : Γ →* GL (Fin d) K} :
    IsIntegralKAnosov R ϖ S k ρ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : Γ) (a : Fin d → ℤ),
        TauCeti.IsCartanExponents R ϖ (ρ γ) a →
          c * (S.wordLength γ : ℝ) - C ≤ (TauCeti.exponentGap a k : ℝ) :=
  Iff.rfl

/-- Over a discrete valuation ring and for a uniformizer, the integral `k`-Anosov condition is
the linear-growth condition on `cartanGap` of `ρ γ`. -/
theorem isIntegralKAnosov_iff_forall_cartanGap {Γ ι : Type*} [Group Γ] {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {ϖ₀ : R} (hϖ₀ : Irreducible ϖ₀) {ϖ : Kˣ}
    (hϖ : algebraMap R K ϖ₀ = ϖ) {d : ℕ} (S : Group.Generators Γ ι) (k : ℕ)
    (ρ : Γ →* GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k ρ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : Γ,
        c * (S.wordLength γ : ℝ) - C ≤ ((ρ γ).cartanGap R k : ℝ) := by
  constructor
  · rintro ⟨c, hc, C, hC, h⟩
    refine ⟨c, hc, C, hC, fun γ => ?_⟩
    have ha : TauCeti.IsCartanExponents R ϖ (ρ γ) ((ρ γ).cartanExponents R) :=
      (isCartanExponents_iff_eq_cartanExponents (R := R) hϖ₀ hϖ (ρ γ) _).2 rfl
    have hle := h γ _ ha
    simpa [cartanGap_def] using hle
  · rintro ⟨c, hc, C, hC, h⟩
    refine ⟨c, hc, C, hC, fun γ a ha => ?_⟩
    have ha' : a = ((ρ γ).cartanExponents R) :=
      (isCartanExponents_iff_eq_cartanExponents (R := R) hϖ₀ hϖ (ρ γ) a).1 ha
    rw [ha']
    simpa [cartanGap_def] using h γ

/-- Change of finite generating family: if `ρ` is integral `k`-Anosov for a finite family `S`,
then it is for every family `T`. -/
theorem IsIntegralKAnosov.of_generators {Γ ι κ : Type*} [Group Γ] {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] {ϖ : Kˣ} {d : ℕ} {S : Group.Generators Γ ι} {k : ℕ}
    {ρ : Γ →* GL (Fin d) K} [Finite ι] (h : IsIntegralKAnosov R ϖ S k ρ)
    (T : Group.Generators Γ κ) : IsIntegralKAnosov R ϖ T k ρ := by
  obtain ⟨c, hc, C, hC, h⟩ := isIntegralKAnosov_iff.1 h
  let m := ⨆ i, T.wordLength (S.val i)
  have hm : 0 < (m + 1 : ℝ) := by positivity
  refine isIntegralKAnosov_iff.2 ⟨c / (m + 1), div_pos hc hm, C, hC, fun γ a ha => ?_⟩
  have hb : (T.wordLength γ : ℝ) ≤ (m + 1 : ℝ) * S.wordLength γ := by
    exact_mod_cast (S.wordLength_le_iSup_mul_wordLength T γ).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ m))
  calc
    c / (m + 1) * (T.wordLength γ : ℝ) - C ≤
        c / (m + 1) * ((m + 1 : ℝ) * S.wordLength γ) - C :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hb (div_pos hc hm).le) C
    _ = c * (S.wordLength γ : ℝ) - C := by
      rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
    _ ≤ (TauCeti.exponentGap a k : ℝ) := h γ a ha

/-- The integral `k`-Anosov condition does not depend on the finite generating family. -/
theorem isIntegralKAnosov_iff_of_generators {Γ ι κ : Type*} [Group Γ] {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] {ϖ : Kˣ} {d : ℕ} [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (T : Group.Generators Γ κ) (k : ℕ) (ρ : Γ →* GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k ρ ↔ IsIntegralKAnosov R ϖ T k ρ :=
  ⟨fun h => h.of_generators T, fun h => h.of_generators S⟩

/-- The integral `k`-Anosov condition does not depend on the chosen uniformizer of the discrete
valuation ring. -/
theorem isIntegralKAnosov_iff_of_uniformizer {Γ ι : Type*} [Group Γ] {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {ϖ₀₁ ϖ₀₂ : R} (hϖ₀₁ : Irreducible ϖ₀₁) {ϖ₁ : Kˣ}
    (hϖ₁ : algebraMap R K ϖ₀₁ = ϖ₁) (hϖ₀₂ : Irreducible ϖ₀₂) {ϖ₂ : Kˣ}
    (hϖ₂ : algebraMap R K ϖ₀₂ = ϖ₂) {d : ℕ} (S : Group.Generators Γ ι) (k : ℕ)
    (ρ : Γ →* GL (Fin d) K) :
    IsIntegralKAnosov R ϖ₁ S k ρ ↔ IsIntegralKAnosov R ϖ₂ S k ρ := by
  rw [isIntegralKAnosov_iff_forall_cartanGap (R := R) (d := d) hϖ₀₁ hϖ₁ S k ρ,
    isIntegralKAnosov_iff_forall_cartanGap (R := R) (d := d) hϖ₀₂ hϖ₂ S k ρ]

/-- Transport of the integral Anosov condition along an isomorphism of source groups. -/
theorem isIntegralKAnosov_comp_mulEquiv_iff {Γ Δ ι κ : Type*} [Group Γ] [Group Δ]
    {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : Kˣ} {d : ℕ}
    [Finite ι] [Finite κ] (S : Group.Generators Γ ι) (T : Group.Generators Δ κ) (e : Γ ≃* Δ)
    (k : ℕ) (ρ : Δ →* GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k (ρ.comp (e : Γ →* Δ)) ↔ IsIntegralKAnosov R ϖ T k ρ := by
  have hmap : IsIntegralKAnosov R ϖ S k (ρ.comp (e : Γ →* Δ)) ↔
      IsIntegralKAnosov R ϖ (S.map (e : Γ →* Δ) e.surjective) k ρ := by
    constructor
    · rintro ⟨c, hc, C, hC, h⟩
      refine ⟨c, hc, C, hC, fun δ a ha => ?_⟩
      obtain ⟨γ, rfl⟩ := e.surjective δ
      have hword := S.wordLength_map_mulEquiv e γ
      simpa [MonoidHom.comp_apply, hword] using h γ a ha
    · rintro ⟨c, hc, C, hC, h⟩
      refine ⟨c, hc, C, hC, fun γ a ha => ?_⟩
      have hword := S.wordLength_map_mulEquiv e γ
      simpa [MonoidHom.comp_apply, hword] using h (e γ) a ha
  exact hmap.trans (isIntegralKAnosov_iff_of_generators (S.map (e : Γ →* Δ) e.surjective) T k ρ)

/-- Precomposition by an automorphism of the source group preserves the integral Anosov
condition. -/
@[simp]
theorem isIntegralKAnosov_comp_mulAut_iff {Γ ι : Type*} [Group Γ] {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] {ϖ : Kˣ} {d : ℕ} [Finite ι]
    (S : Group.Generators Γ ι) (e : Γ ≃* Γ) (k : ℕ) (ρ : Γ →* GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k (ρ.comp (e : Γ →* Γ)) ↔ IsIntegralKAnosov R ϖ S k ρ :=
  isIntegralKAnosov_comp_mulEquiv_iff S S e k ρ

/-- Every representation of a finite group is `k`-Anosov in integral form. -/
theorem isIntegralKAnosov_of_finite {Γ ι : Type*} [Group Γ] [Finite Γ] (R : Type*)
    [CommRing R] {K : Type*} [Field K] [Algebra R K] (ϖ : Kˣ) {d : ℕ}
    (S : Group.Generators Γ ι) (k : ℕ) (ρ : Γ →* GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k ρ := by
  obtain ⟨m, hm⟩ := (Set.finite_range S.wordLength).bddAbove
  refine isIntegralKAnosov_iff.2 ⟨1, one_pos, m, by positivity, fun γ a ha => ?_⟩
  rw [one_mul]
  exact (sub_nonpos.mpr (Nat.cast_le.mpr (hm (Set.mem_range_self γ)))).trans
    (by exact_mod_cast TauCeti.exponentGap_nonneg ha.1 k)

/-- For an infinite group with a finite generating family, the integral `k`-Anosov condition
fails for `k` outside `1 ≤ k < d`, provided every value has Cartan exponents. -/
theorem not_isIntegralKAnosov_of_infinite_of_gap_zero {Γ ι : Type*} [Group Γ] [Infinite Γ]
    {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : Kˣ} {d : ℕ}
    [Finite ι] (S : Group.Generators Γ ι) {k : ℕ} (hk : k = 0 ∨ d ≤ k)
    (ρ : Γ →* GL (Fin d) K)
    (hex : ∀ γ : Γ, ∃ a : Fin d → ℤ, TauCeti.IsCartanExponents R ϖ (ρ γ) a) :
    ¬ IsIntegralKAnosov R ϖ S k ρ := by
  intro h
  obtain ⟨c, hc, C, -, hbound⟩ := isIntegralKAnosov_iff.1 h
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) / c)
  have hNc : C + 1 < c * (N : ℝ) := by
    have := (div_lt_iff₀ hc).mp hN
    simpa [mul_comm] using this
  have hnot : ∃ γ : Γ, N < S.wordLength γ := by
    by_contra hle
    have hle' : ∀ γ : Γ, S.wordLength γ ≤ N := fun γ => le_of_not_gt (fun h => hle ⟨γ, h⟩)
    have hfin := S.finite_setOf_wordLength_le N
    have hsub : (Set.univ : Set Γ) ⊆ {g : Γ | S.wordLength g ≤ N} := fun g _ => hle' g
    exact Set.infinite_univ.not_finite (hfin.subset hsub)
  obtain ⟨γ, hγ⟩ := hnot
  obtain ⟨a, ha⟩ := hex γ
  have hle := hbound γ a ha
  have hgap0 : TauCeti.exponentGap a k = 0 := by
    rcases hk with hk0 | hkd
    · subst hk0
      exact TauCeti.exponentGap_zero a
    · exact TauCeti.exponentGap_of_le a hkd
  have hpos : 0 < c * (S.wordLength γ : ℝ) - C := by
    have hγR : (N : ℝ) < (S.wordLength γ : ℝ) := by exact_mod_cast hγ
    have hcγ : c * (N : ℝ) < c * (S.wordLength γ : ℝ) := mul_lt_mul_of_pos_left hγR hc
    linarith
  have hle0 : c * (S.wordLength γ : ℝ) - C ≤ 0 := by
    simpa [hgap0] using hle
  linarith

/-- Over the fraction field of a discrete valuation ring, an infinite group with a finite
generating family is not integral `k`-Anosov for `k` outside `1 ≤ k < d`. -/
theorem not_isIntegralKAnosov_of_infinite_of_gap_zero_DVR {Γ ι : Type*} [Group Γ]
    [Infinite Γ] (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ₀ : R}
    (hϖ₀ : Irreducible ϖ₀) {ϖ : Kˣ} (hϖ : algebraMap R K ϖ₀ = ϖ) {d : ℕ} [Finite ι]
    (S : Group.Generators Γ ι) {k : ℕ} (hk : k = 0 ∨ d ≤ k) (ρ : Γ →* GL (Fin d) K) :
    ¬ IsIntegralKAnosov R ϖ S k ρ :=
  not_isIntegralKAnosov_of_infinite_of_gap_zero S hk ρ fun γ =>
    exists_isCartanExponents (R := R) hϖ₀ hϖ (ρ γ)

/-- Over the fraction field of a discrete valuation ring, for `k` outside `1 ≤ k < d`, the
integral `k`-Anosov condition holds exactly for finite groups. -/
theorem isIntegralKAnosov_iff_finite_of_gap_zero_DVR {Γ ι : Type*} [Group Γ]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] {ϖ₀ : R} (hϖ₀ : Irreducible ϖ₀) {ϖ : Kˣ}
    (hϖ : algebraMap R K ϖ₀ = ϖ) {d : ℕ} [Finite ι] (S : Group.Generators Γ ι) {k : ℕ}
    (hk : k = 0 ∨ d ≤ k) (ρ : Γ →* GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k ρ ↔ Finite Γ := by
  constructor
  · intro h
    by_contra hfin
    have : Infinite Γ := not_finite_iff_infinite.mp hfin
    exact not_isIntegralKAnosov_of_infinite_of_gap_zero_DVR R hϖ₀ hϖ S hk ρ h
  · intro hfin
    have : Finite Γ := hfin
    exact isIntegralKAnosov_of_finite R ϖ S k ρ

/-- Conjugation invariance of the integral `k`-Anosov condition over the fraction field of a
discrete valuation ring. -/
theorem isIntegralKAnosov_conj_iff {Γ ι : Type*} [Group Γ] (R : Type*) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {ϖ₀ : R} (hϖ₀ : Irreducible ϖ₀) {ϖ : Kˣ}
    (hϖ : algebraMap R K ϖ₀ = ϖ) {d : ℕ} (S : Group.Generators Γ ι) (k : ℕ)
    (ρ : Γ →* GL (Fin d) K) (h : GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k ((MulAut.conj h).toMonoidHom.comp ρ) ↔
      IsIntegralKAnosov R ϖ S k ρ := by
  have hM : 0 ≤ (cartanConjConstant (R := R) h : ℝ) := by
    exact_mod_cast cartanConjConstant_nonneg (R := R) h
  have hconj : ∀ γ : Γ,
      ((MulAut.conj h).toMonoidHom.comp ρ) γ = h * ρ γ * h⁻¹ := by
    intro γ
    simp [MulAut.conj_apply]
  have hΔ_le : ∀ γ : Γ,
      ((cartanGap R (h * ρ γ * h⁻¹) k : ℤ) : ℝ) - ((cartanGap R (ρ γ) k : ℤ) : ℝ) ≤
        4 * (cartanConjConstant (R := R) h : ℝ) := by
    intro γ
    have hZ := (abs_le.mp (abs_cartanGap_conj_sub_le (R := R) h (ρ γ) k)).2
    have hR : (((cartanGap R (h * ρ γ * h⁻¹) k - cartanGap R (ρ γ) k : ℤ) : ℝ) ≤
        ((4 * cartanConjConstant (R := R) h : ℤ) : ℝ)) := by exact_mod_cast hZ
    push_cast at hR
    exact hR
  have hΔ_ge : ∀ γ : Γ,
      -4 * (cartanConjConstant (R := R) h : ℝ) ≤
        ((cartanGap R (h * ρ γ * h⁻¹) k : ℤ) : ℝ) - ((cartanGap R (ρ γ) k : ℤ) : ℝ) := by
    intro γ
    have hZ := (abs_le.mp (abs_cartanGap_conj_sub_le (R := R) h (ρ γ) k)).1
    have hR : (((-(4 * cartanConjConstant (R := R) h) : ℤ) : ℝ) ≤
        ((cartanGap R (h * ρ γ * h⁻¹) k - cartanGap R (ρ γ) k : ℤ) : ℝ)) := by
      exact_mod_cast hZ
    push_cast at hR
    simpa only [neg_mul] using hR
  have hiff := isIntegralKAnosov_iff_forall_cartanGap (R := R) (d := d) hϖ₀ hϖ S k
  rw [hiff ((MulAut.conj h).toMonoidHom.comp ρ), hiff ρ]
  constructor
  · rintro ⟨c, hc, C, hC, hbound⟩
    refine ⟨c, hc, C + 4 * (cartanConjConstant (R := R) h : ℝ), by linarith, fun γ => ?_⟩
    have hb := hbound γ
    rw [hconj γ] at hb
    linarith [hΔ_le γ]
  · rintro ⟨c, hc, C, hC, hbound⟩
    refine ⟨c, hc, C + 4 * (cartanConjConstant (R := R) h : ℝ), by linarith, fun γ => ?_⟩
    have hb := hbound γ
    rw [hconj γ]
    linarith [hΔ_ge γ]

/-- Conjugating an integral `k`-Anosov representation by `h ∈ GL_d(K)` gives an integral
`k`-Anosov representation. -/
theorem IsIntegralKAnosov.conj {Γ ι : Type*} [Group Γ] {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : Kˣ} {d : ℕ} {S : Group.Generators Γ ι} {k : ℕ} {ρ : Γ →* GL (Fin d) K}
    (hρ : IsIntegralKAnosov R ϖ S k ρ) {ϖ₀ : R} (hϖ₀ : Irreducible ϖ₀)
    (hϖ : algebraMap R K ϖ₀ = ϖ) (h : GL (Fin d) K) :
    IsIntegralKAnosov R ϖ S k ((MulAut.conj h).toMonoidHom.comp ρ) :=
  (isIntegralKAnosov_conj_iff R hϖ₀ hϖ S k ρ h).2 hρ

end Group.Generators
