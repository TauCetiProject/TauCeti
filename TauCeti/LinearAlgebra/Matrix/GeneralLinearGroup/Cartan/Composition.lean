/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.Algebra.Order.BigOperators.Majorization.Monotone
public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.Valuation.Compound
import TauCeti.Order.Fin.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Cartan exponents of a composition and of an upper triangular matrix

For invertible matrices over the fraction field of a discrete valuation ring, the sum of the
smallest `k` Cartan exponents is the minimum order of vanishing of the size-`k` minors.
The Cauchy–Binet formula thus gives superadditivity of these lower partial sums under
multiplication. The determinant gives equality of the total sums.

Consequently, in the dominance order on coweights of the general linear group, the type of
a composite of modifications is bounded by the sum of their types. The ascending order of
`cartanExponents` means that partial sums of the smallest exponents have the reverse inequality.
This applies equally to negative exponents (modifications with poles).
In particular the largest exponent is subadditive (`cartanExponents_mul_le`,
`cartanExponents_list_prod_le`).

The same description of the exponents by minors compares them with the orders of the diagonal
entries of an upper triangular matrix: these are majorized by the Cartan exponents
(`majorizes_cartanExponents_of_isUpperTriangular`). In particular, for `u` upper unitriangular the
Cartan exponents of `ϖ ^ a * u` majorize `a`, and for increasing `a` they equal `a` only if `u` is
integral (`majorizes_cartanExponents_diagonal_zpow_mul`,
`cartanExponents_diagonal_zpow_mul_eq_iff`). These are the two facts behind the triangularity of
the Satake transform; see Bruhat–Tits, *Groupes réductifs sur un corps local I*, §4.4.

We use the factorization `exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map`
and the compound matrix representation of minors, via `Matrix.compound_mul`.
The summed bound is the local general linear group case of the bound on convolution
of modifications in Fargues–Scholze, *Geometrization of the local Langlands correspondence*,
§VI.9.
-/

public section

open TauCeti Matrix Finset IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

namespace Matrix.GeneralLinearGroup

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}

private theorem forall_valuation_compound_diagonal_le_iff {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ} (ha : Monotone a) {k : ℕ} (hk : k ≤ n)
    (c : ℤᵐ⁰) :
    (∀ S T, (IsDiscreteValuationRing.maximalIdeal R).valuation K
      ((Matrix.diagonal fun i ↦ (π : K) ^ a i).compound k S T) ≤ c) ↔
      WithZero.exp (-prefixSum k a) ≤ c := by
  classical
  simp only [Matrix.compound_diagonal]
  have hval (S : Set.powersetCard (Fin n) k) :
      (IsDiscreteValuationRing.maximalIdeal R).valuation K
        (∏ i ∈ (S : Finset (Fin n)), (π : K) ^ a i) =
        WithZero.exp (-(∑ i ∈ (S : Finset (Fin n)), a i)) := by
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ π.isUnit, ← hπ,
      IsDiscreteValuationRing.valuation_algebraMap_zpow_of_irreducible K hϖ]
  constructor
  · intro h
    let S : Set.powersetCard (Fin n) k := ⟨univ.filter (fun i : Fin n ↦ i.val < k),
      Fin.card_filter_val_lt.trans (min_eq_right hk)⟩
    have hs := h S S
    rw [Matrix.diagonal_apply_eq, hval] at hs
    simpa [S, prefixSum_def] using hs
  · intro hc S T
    by_cases h : S = T
    · subst T
      rw [Matrix.diagonal_apply_eq, hval]
      refine le_trans (WithZero.exp_le_exp.mpr (neg_le_neg ?_)) hc
      have hneg : Antitone (fun i ↦ -a i) := fun i j hij ↦ neg_le_neg (ha hij)
      have hs := hneg.sum_le_prefixSum (S : Finset (Fin n))
      simpa [S.property, prefixSum_def, Finset.sum_neg_distrib] using hs
    · simp [Matrix.diagonal_apply_ne _ h, zero_le]

/-- The largest multiplicative valuation of a size-`k` minor is the exponential of the
negative sum of the smallest `k` Cartan exponents. Equivalently, every size-`k` minor
has valuation at most `c` exactly when that exponential is at most `c`. -/
theorem forall_valuation_compound_le_iff (g : GL (Fin n) K) {k : ℕ} (hk : k ≤ n) (c : ℤᵐ⁰) :
    (∀ S T, (IsDiscreteValuationRing.maximalIdeal R).valuation K
      ((g : Matrix (Fin n) (Fin n) K).compound k S T) ≤ c) ↔
      WithZero.exp (-prefixSum k (g.cartanExponents R)) ≤ c := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨x, y, hg⟩ := exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ g
  let D := GeneralLinearGroup.diagonal (fun i ↦ π ^ g.cartanExponents R i)
  have hd : D.val = Matrix.diagonal (fun i ↦ (π : K) ^ g.cartanExponents R i) := by
    simp [D, GeneralLinearGroup.coe_diagonal_apply, Units.val_zpow_eq_zpow_val]
  have hg' : g.val = x.val.map (algebraMap R K) * D.val * y.val.map (algebraMap R K) := by
    simpa only [Units.val_mul, GeneralLinearGroup.val_map_apply, D] using congrArg Units.val hg
  have hD' : D.val =
      (x⁻¹).val.map (algebraMap R K) * g.val * (y⁻¹).val.map (algebraMap R K) := by
    have eq : D = map (algebraMap R K) x⁻¹ * g * map (algebraMap R K) y⁻¹ := by
      rw [hg, map_inv, map_inv]
      dsimp only [D]
      group
    simpa only [Units.val_mul, GeneralLinearGroup.val_map_apply] using congrArg Units.val eq
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have integral (X : Matrix (Fin n) (Fin n) R) (S T : Set.powersetCard (Fin n) k) :
      v ((X.map (algebraMap R K)).compound k S T) ≤ 1 := by
    rw [Matrix.compound_map, Matrix.map_apply]
    exact valuation_le_one _ _
  -- Integral basis changes in either direction preserve a uniform bound on the minors.
  have bound (X Y : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin n) (Fin n) K)
      (hM : ∀ S T, v (M.compound k S T) ≤ c) (S T : Set.powersetCard (Fin n) k) :
      v ((X.map (algebraMap R K) * M * Y.map (algebraMap R K)).compound k S T) ≤ c := by
    simpa only [one_mul, mul_one] using Matrix.valuation_compound_mul_le _ _ v
      (fun S T ↦ Matrix.valuation_compound_mul_le _ _ v (integral X) hM S T)
      (integral Y) S T
  rw [← forall_valuation_compound_diagonal_le_iff hϖ hπ (monotone_cartanExponents g) hk c, ← hd]
  exact ⟨fun h S T ↦ hD' ▸ bound (x⁻¹).val (y⁻¹).val g.val h S T,
    fun h S T ↦ hg' ▸ bound x.val y.val D.val h S T⟩

/-- The sum of the smallest `k` Cartan exponents is superadditive under multiplication.
For `g * h` it is at least the sum of the corresponding partial sums for `g` and `h`. -/
theorem add_prefixSum_cartanExponents_le_mul (g h : GL (Fin n) K) (k : ℕ) :
    prefixSum k (g.cartanExponents R) + prefixSum k (h.cartanExponents R) ≤
      prefixSum k ((g * h).cartanExponents R) := by
  suffices H : ∀ l ≤ n,
      prefixSum l (g.cartanExponents R) + prefixSum l (h.cartanExponents R) ≤
        prefixSum l ((g * h).cartanExponents R) by
    obtain hk | hk := le_total k n
    · exact H k hk
    · simpa only [prefixSum_of_le hk, prefixSum_of_le (le_refl n)] using H n le_rfl
  intro l hl
  have hg := (forall_valuation_compound_le_iff (R := R) g hl _).2 le_rfl
  have hh := (forall_valuation_compound_le_iff (R := R) h hl _).2 le_rfl
  have hgh := (forall_valuation_compound_le_iff (R := R) (g * h) hl _).1
    (Matrix.valuation_compound_mul_le g.val h.val
      ((IsDiscreteValuationRing.maximalIdeal R).valuation K) hg hh)
  rw [← WithZero.exp_add, WithZero.exp_le_exp] at hgh
  omega

/-- The determinant has order of vanishing equal to the sum of all the Cartan exponents. -/
theorem valuation_det_eq_exp_neg_sum_cartanExponents (g : GL (Fin n) K) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (g : Matrix (Fin n) (Fin n) K).det =
      WithZero.exp (-∑ i, g.cartanExponents R i) := by
  let S : Set.powersetCard (Fin n) n := ⟨univ, by simp⟩
  have h (c : ℤᵐ⁰) := forall_valuation_compound_le_iff (R := R) g (k := n) le_rfl c
  simp only [Matrix.compound_eq_det_of_card_eq (Fintype.card_fin n).symm,
    prefixSum_of_le le_rfl] at h
  exact le_antisymm ((h _).mpr le_rfl S S) ((h _).mp fun _ _ ↦ le_rfl)

/-- The total Cartan exponent, which is the determinant order, is additive under composition. -/
theorem sum_cartanExponents_mul (g h : GL (Fin n) K) :
    ∑ i, (g * h).cartanExponents R i =
      (∑ i, g.cartanExponents R i) + ∑ i, h.cartanExponents R i := by
  have hv := valuation_det_eq_exp_neg_sum_cartanExponents (R := R) (g * h)
  rw [Units.val_mul, Matrix.det_mul, map_mul, valuation_det_eq_exp_neg_sum_cartanExponents,
    valuation_det_eq_exp_neg_sum_cartanExponents, ← WithZero.exp_add, WithZero.exp_inj] at hv
  omega

/-- The Cartan exponents of a composition are majorized by the sum of the Cartan exponents
of its factors. This asserts dominance of the summed bound, including equality of the
determinant components. -/
theorem majorizes_cartanExponents_mul (g h : GL (Fin n) K) :
    Majorizes ((g * h).cartanExponents R) (g.cartanExponents R + h.cartanExponents R) := by
  have hmono : Monotone (g.cartanExponents R + h.cartanExponents R) :=
    (monotone_cartanExponents g).add (monotone_cartanExponents h)
  refine (majorizes_iff_prefixSum_of_monotone (monotone_cartanExponents (g * h)) hmono).mpr
    ⟨fun k ↦ ?_, ?_⟩
  · rw [prefixSum_add]
    exact add_prefixSum_cartanExponents_le_mul g h k
  · simpa only [Pi.add_apply, Finset.sum_add_distrib] using sum_cartanExponents_mul (R := R) g h

/-- A chain of modifications whose individual Cartan exponents are majorized by the given
monotone bounds has composite Cartan exponents majorized by the sum of those bounds.
The list records matrices in multiplication order, and the empty chain has bound zero. -/
theorem majorizes_cartanExponents_list_prod {gs : List (GL (Fin n) K)}
    {bounds : List (Fin n → ℤ)}
    (h : List.Forall₂ (fun g μ ↦ Monotone μ ∧ Majorizes (g.cartanExponents R) μ)
      gs bounds) :
    Majorizes (gs.prod.cartanExponents R) bounds.sum := by
  suffices Monotone bounds.sum ∧ Majorizes (gs.prod.cartanExponents R) bounds.sum from this.2
  induction h with
  | nil => simp [Monotone]
  | @cons g μ gs bounds h htail ih =>
    rw [List.sum_cons, List.prod_cons]
    exact ⟨h.1.add ih.1, (majorizes_cartanExponents_mul g gs.prod).trans
      (h.2.add_of_monotone ih.2 h.1 ih.1)⟩

/-- **The largest Cartan exponent is subadditive**: if the Cartan exponents of `g` are at most `c`
and those of `h` are at most `d`, then those of `g * h` are at most `c + d`. -/
theorem cartanExponents_mul_le {g h : GL (Fin n) K} {c d : ℤ}
    (hg : ∀ i, g.cartanExponents R i ≤ c) (hh : ∀ i, h.cartanExponents R i ≤ d) (i : Fin n) :
    (g * h).cartanExponents R i ≤ c + d :=
  (majorizes_cartanExponents_mul g h).apply_le (fun j ↦ add_le_add (hg j) (hh j)) i

/-- Upper bounds for the Cartan exponents of the matrices in a list add up to an upper bound for the
Cartan exponents of their product. -/
theorem cartanExponents_list_prod_le {gs : List (GL (Fin n) K)} {cs : List ℤ}
    (h : List.Forall₂ (fun g c ↦ ∀ i, g.cartanExponents R i ≤ c) gs cs) (i : Fin n) :
    gs.prod.cartanExponents R i ≤ cs.sum := by
  induction h generalizing i with
  | nil => simp
  | cons hg _ ih =>
    rw [List.prod_cons, List.sum_cons]
    exact cartanExponents_mul_le hg ih i

private theorem valuation_det_of_isUpperTriangular {F : Type*} [Field F]
    {v : Valuation F ℤᵐ⁰} {k : ℕ} {M : Matrix (Fin k) (Fin k) F} (hM : M.IsUpperTriangular)
    {a : Fin k → ℤ} (ha : ∀ i, v (M i i) = WithZero.exp (-a i)) :
    v M.det = WithZero.exp (-∑ i, a i) := by
  rw [Matrix.det_of_isUpperTriangular hM, map_prod, ← sum_neg_distrib]
  simp only [ha, WithZero.exp_eq_coe_ofAdd, ofAdd_sum]
  exact (map_prod (WithZero.coeMonoidHom (α := Multiplicative ℤ)) _ _).symm

/-- **Diagonal minors bound the Cartan exponents.** If `g` is upper triangular and its diagonal
entries have orders `a i`, then the sum of the `#s` smallest Cartan exponents of `g` is at most
`∑ i ∈ s, a i`, for every set `s` of indices. -/
theorem prefixSum_cartanExponents_le_sum_of_isUpperTriangular {g : GL (Fin n) K}
    (hg : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular) {a : Fin n → ℤ}
    (ha : ∀ i, (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i i) =
      WithZero.exp (-a i)) (s : Finset (Fin n)) :
    prefixSum #s (g.cartanExponents R) ≤ ∑ i ∈ s, a i := by
  have h := (forall_valuation_compound_le_iff (R := R) g (by simpa using s.card_le_univ) _).2
    le_rfl ⟨s, rfl⟩ ⟨s, rfl⟩
  rw [Matrix.compound_apply, valuation_det_of_isUpperTriangular
    (hg.submatrix_of_strictMono (OrderEmbedding.strictMono _)) (fun i ↦ ha _),
    WithZero.exp_le_exp, neg_le_neg_iff] at h
  exact h.trans_eq (by simp [← sum_coe_sort s])

/-- The orders of the diagonal entries of an upper triangular matrix are majorized by its Cartan
exponents. This is the inequality between the Iwasawa and the Cartan decomposition of the general
linear group. -/
theorem majorizes_cartanExponents_of_isUpperTriangular {g : GL (Fin n) K}
    (hg : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular) {a : Fin n → ℤ}
    (ha : ∀ i, (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i i) =
      WithZero.exp (-a i)) :
    Majorizes a (g.cartanExponents R) := by
  have hsum : ∑ i, a i = ∑ i, g.cartanExponents R i := by
    simpa [valuation_det_of_isUpperTriangular hg ha] using
      valuation_det_eq_exp_neg_sum_cartanExponents (R := R) g
  refine ⟨hsum, fun k ↦ maxSubsetSum_le_iff.2 fun s hs ↦ ?_⟩
  -- Compare the sums over the complement of `s` with the smallest Cartan exponents.
  have hc := prefixSum_cartanExponents_le_sum_of_isUpperTriangular hg ha sᶜ
  rw [prefixSum_def] at hc
  have h1 := sum_add_sum_compl s a
  have h2 := sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i.val < #sᶜ)
    (g.cartanExponents R)
  have h3 := sum_le_maxSubsetSum (i := k) (a := g.cartanExponents R)
    (s := {i : Fin n | ¬ i.val < #sᶜ}) (by
      have := card_filter_add_card_filter_not (s := univ) (fun i : Fin n ↦ i.val < #sᶜ)
      have := card_add_card_compl s
      simp only [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at *
      omega)
  linarith

/-- If the diagonal entries of an upper triangular matrix `g` have orders equal to the Cartan
exponents of `g`, in increasing order, then every entry of the `i`-th row of `g` has order at least
that of the diagonal entry. -/
theorem valuation_apply_le_of_isUpperTriangular {g : GL (Fin n) K}
    (hg : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular)
    (ha : ∀ i, (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i i) =
      WithZero.exp (-g.cartanExponents R i)) (i j : Fin n) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i j) ≤
      WithZero.exp (-g.cartanExponents R i) := by
  obtain hji | rfl | hij := lt_trichotomy j i
  · rw [hg hji, map_zero]
    exact zero_le
  · exact (ha _).le
  -- The rows `0, …, i` and the columns `0, …, i - 1, j` give a triangular minor.
  let c : Fin i ↪o Fin n := Fin.castLEOrderEmb i.isLt.le
  have hc (l : Fin i) : c l < i := l.isLt
  let e : Fin (i + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (Fin.snoc c i) (Fin.strictMono_snoc c.strictMono hc)
  let f : Fin (i + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (Fin.snoc c j)
      (Fin.strictMono_snoc c.strictMono fun l ↦ (hc l).trans hij)
  have h := (forall_valuation_compound_le_iff (R := R) g i.isLt _).2 le_rfl
    (Set.powersetCard.ofFinEmbEquiv e) (Set.powersetCard.ofFinEmbEquiv f)
  have htri : (g.val.submatrix e f).IsUpperTriangular := by
    intro x y hxy
    obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.2 (hxy.trans_le (Fin.le_last x)).ne
    have : f y.castSucc = e y.castSucc := by simp [e, f]
    exact (congrArg _ this).trans (hg (e.strictMono hxy))
  rw [Matrix.compound_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc, map_mul, prefixSum_succ i.isLt,
    neg_add, WithZero.exp_add] at h
  have hlead : (IsDiscreteValuationRing.maximalIdeal R).valuation K
      (∏ l : Fin i, g.val.submatrix e f l.castSucc l.castSucc) =
        WithZero.exp (-prefixSum i (g.cartanExponents R)) := by
    have hsub := hg.submatrix_of_strictMono c.strictMono
    have hdet := valuation_det_of_isUpperTriangular hsub fun l ↦ ha (c l)
    rw [Matrix.det_of_isUpperTriangular hsub] at hdet
    simpa [e, f, c, prefixSum_eq_sum_castLE i.isLt.le] using hdet
  rw [hlead] at h
  simpa [e, f] using le_of_mul_le_mul_left h (pos_iff_ne_zero.2 WithZero.exp_ne_zero)

section Unitriangular

variable {ϖ : R} {π : Kˣ} {u : GL (Fin n) K}

private theorem isUpperTriangular_diagonal_mul (d : Fin n → Kˣ)
    (hu : u ∈ upperUnitriangularGroup (Fin n) K) :
    ((GeneralLinearGroup.diagonal d * u : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
  UpperTriangularGroup.mem_iff.1 <| Subgroup.mul_mem _ (diagGL_mem_upperTriangularGroup d)
    (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)

private theorem valuation_diagonal_zpow_mul_apply (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin n → ℤ) (i j : Fin n) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K
        ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u) i j) =
      WithZero.exp (-a i) * (IsDiscreteValuationRing.maximalIdeal R).valuation K (u i j) := by
  rw [Units.val_mul, coe_diagonal_apply, Matrix.diagonal_mul, map_mul, Units.val_zpow_eq_zpow_val,
    ← hπ, IsDiscreteValuationRing.valuation_algebraMap_zpow_of_irreducible K hϖ]

private theorem valuation_diagonal_zpow_mul_apply_self (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin n → ℤ) (hu : u ∈ upperUnitriangularGroup (Fin n) K)
    (i : Fin n) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K
        ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u) i i) = WithZero.exp (-a i) := by
  rw [valuation_diagonal_zpow_mul_apply hϖ hπ, UpperUnitriangularGroup.apply_diag ⟨u, hu⟩,
    map_one, mul_one]

/-- For `u` upper unitriangular, the exponents `a` are majorized by the Cartan exponents of
`ϖ ^ a * u`: if `ϖ ^ a N(K)` meets `GL_n(R) ϖ ^ b GL_n(R)`, then `a` is majorized by `b`. -/
theorem majorizes_cartanExponents_diagonal_zpow_mul (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin n → ℤ) (hu : u ∈ upperUnitriangularGroup (Fin n) K) :
    Majorizes a ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u).cartanExponents R) :=
  majorizes_cartanExponents_of_isUpperTriangular (isUpperTriangular_diagonal_mul _ hu)
    (valuation_diagonal_zpow_mul_apply_self hϖ hπ a hu)

/-- For increasing exponents `a` and `u` upper unitriangular, the Cartan exponents of `ϖ ^ a * u`
are `a` exactly when `u` is integral: `ϖ ^ a N(K) ∩ GL_n(R) ϖ ^ a GL_n(R) = ϖ ^ a N(R)`. -/
theorem cartanExponents_diagonal_zpow_mul_eq_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ} (ha : Monotone a)
    (hu : u ∈ upperUnitriangularGroup (Fin n) K) :
    (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u).cartanExponents R = a ↔
      u ∈ (map (n := Fin n) (algebraMap R K)).range := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hint (i j : Fin n) :
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (u i j) ≤ 1 := by
      have := valuation_apply_le_of_isUpperTriangular (isUpperTriangular_diagonal_mul _ hu)
        (fun i ↦ by rw [h, valuation_diagonal_zpow_mul_apply_self hϖ hπ a hu]) i j
      rw [h, valuation_diagonal_zpow_mul_apply hϖ hπ] at this
      exact le_of_mul_le_mul_left (this.trans_eq (mul_one _).symm)
        (pos_iff_ne_zero.2 WithZero.exp_ne_zero)
    choose A hA using fun i j ↦ IsDiscreteValuationRing.exists_lift_of_le_one (hint i j)
    have hAu : (Matrix.of A).map (algebraMap R K) = u := Matrix.ext hA
    have hdet : (Matrix.of A).det = 1 := FaithfulSMul.algebraMap_injective R K <| by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hAu, map_one,
        (UpperUnitriangularGroup.mem_iff.1 hu).det_eq_one]
    exact ⟨mk'' (Matrix.of A) (hdet ▸ isUnit_one), Units.ext hAu⟩
  · rintro ⟨x, rfl⟩
    rw [cartanExponents_mul_map_right, cartanExponents_diagGL_zpow hϖ hπ ha]

end Unitriangular

end Matrix.GeneralLinearGroup
