/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Restrict
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Algorithms, minimal errors and information complexity

In information-based complexity, a solution operator `S : E → G` is approximated on a set
`F ⊆ E` of problem elements from `n` pieces of information: an algorithm is a composition
`φ ∘ N` of the information map `N f = (L₁ f, …, Lₙ f)`, with continuous linear functionals `Lᵢ`
from a class `Λ`, and an arbitrary map `φ : ℝⁿ → G`. Its worst-case error is
`sup_{f ∈ F} ‖S f - φ (N f)‖`, the minimal error `e(n)` is the infimum of the worst-case errors of
all such algorithms, the initial error is `sup_{f ∈ F} ‖S f‖`, and the information complexity
`n(ε)` is the least `n` with an algorithm of error at most `ε`. Errors are `ℝ≥0∞`-valued and
information complexities `ℕ∞`-valued, so that the minimum over an empty set is `⊤`.

For a bounded linear `S` and `F` the closed unit ball, with all continuous linear functionals
allowed, the minimal error is the approximation number `aₙ(S)`, the distance from `S` to the maps
of rank at most `n`. The upper bound holds on every normed space: a map `R` of rank at most `n`
factors through `n` functionals, and the algorithm it gives has error at most `‖S - R‖`. The
lower bound holds on Hilbert spaces: the given functionals are `⟪vᵢ, ·⟫`, every `f` in the unit
ball of their common kernel `Vᗮ` carries the same information as `-f`, so the error is at least
`‖S f‖`, and `aₙ(S) ≤ ‖S|_{Vᗮ}‖` by the orthogonal-tail bound. No compactness is needed.

## Main definitions

* `TauCeti.algorithmError S F L φ`: the worst-case error of the algorithm `φ ∘ N`.
* `TauCeti.minimalError S F Λ n`: the minimal error `e(n)` of algorithms using `n` functionals
  from `Λ`.
* `TauCeti.initialError S F`: the initial error `sup_{f ∈ F} ‖S f‖`.
* `TauCeti.informationComplexity S F Λ ε`: the information complexity `n(ε)`.

## Main results

* `TauCeti.minimalError_le_algorithmError`, `TauCeti.le_minimalError_iff`,
  `TauCeti.informationComplexity_le`: the basic comparisons.
* `TauCeti.minimalError_antitone`: for a nonempty class `Λ`, the minimal error decreases with the
  number of functionals.
* `TauCeti.initialError_closedBall`: the initial error of a bounded linear map on the unit ball
  is its operator norm.
* `ContinuousLinearMap.minimalError_closedBall_le_singularValue`: on a normed space,
  `e(n) ≤ aₙ(S)`.
* `ContinuousLinearMap.minimalError_closedBall_eq_singularValue`: on a Hilbert space,
  `e(n) = aₙ(S)`.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, (4.3)–(4.5),
  p. 90; Theorem 4.2, (4.6), p. 91; Corollary 4.12, p. 119; (4.49)–(4.50), p. 148.
-/

public section

noncomputable section

open Metric
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

/-- The initial error `sup_{f ∈ F} ‖S f‖`, the error of the zero algorithm, which uses no
information. -/
def initialError {E G : Type*} [ENorm G] (S : E → G) (F : Set E) : ℝ≥0∞ :=
  ⨆ f ∈ F, ‖S f‖ₑ

/-- The defining supremum of the initial error. -/
theorem initialError_def {E G : Type*} [ENorm G] (S : E → G) (F : Set E) :
    initialError S F = ⨆ f ∈ F, ‖S f‖ₑ :=
  (rfl)

section Definitions

variable {E G : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]
  [SeminormedAddCommGroup G]

/-- The worst-case error `sup_{f ∈ F} ‖S f - φ (L₁ f, …, Lₙ f)‖` of the algorithm `φ ∘ N` that
uses the functionals `L₁, …, Lₙ`, as an extended nonnegative real. -/
def algorithmError {n : ℕ} (S : E → G) (F : Set E) (L : Fin n → StrongDual ℝ E)
    (φ : (Fin n → ℝ) → G) : ℝ≥0∞ :=
  ⨆ f ∈ F, ‖S f - φ (fun i ↦ L i f)‖ₑ

/-- The minimal worst-case error `e(n)` of the algorithms that use `n` functionals from the class
`Λ`; it is `⊤` when `Λ` is empty and `n ≥ 1`. -/
def minimalError (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E)) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (L : Fin n → StrongDual ℝ E) (_ : ∀ i, L i ∈ Λ) (φ : (Fin n → ℝ) → G),
    algorithmError S F L φ

/-- The information complexity `n(ε)`: the least `n` for which some algorithm using `n`
functionals from `Λ` has worst-case error at most `ε`, and `⊤` when there is none. The normalized
criterion is `informationComplexity S F Λ (ε * initialError S F)`. -/
def informationComplexity (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E)) (ε : ℝ≥0∞) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ L : Fin n → StrongDual ℝ E, (∀ i, L i ∈ Λ) ∧
    ∃ φ : (Fin n → ℝ) → G, algorithmError S F L φ ≤ ε), (n : ℕ∞)

variable {S : E → G} {F : Set E} {Λ : Set (StrongDual ℝ E)} {n : ℕ}

/-- The defining supremum of the worst-case error. -/
theorem algorithmError_def (S : E → G) (F : Set E) (L : Fin n → StrongDual ℝ E)
    (φ : (Fin n → ℝ) → G) :
    algorithmError S F L φ = ⨆ f ∈ F, ‖S f - φ (fun i ↦ L i f)‖ₑ :=
  (rfl)

/-- The defining infimum of the minimal error. -/
theorem minimalError_def (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E)) (n : ℕ) :
    minimalError S F Λ n = ⨅ (L : Fin n → StrongDual ℝ E) (_ : ∀ i, L i ∈ Λ)
      (φ : (Fin n → ℝ) → G), algorithmError S F L φ :=
  (rfl)

/-- The defining infimum of the information complexity. -/
theorem informationComplexity_def (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E))
    (ε : ℝ≥0∞) :
    informationComplexity S F Λ ε = ⨅ (n : ℕ) (_ : ∃ L : Fin n → StrongDual ℝ E,
      (∀ i, L i ∈ Λ) ∧ ∃ φ : (Fin n → ℝ) → G, algorithmError S F L φ ≤ ε), (n : ℕ∞) :=
  (rfl)

/-- The worst-case error is at most `c` exactly when the error at every `f ∈ F` is. -/
theorem algorithmError_le_iff {L : Fin n → StrongDual ℝ E} {φ : (Fin n → ℝ) → G} {c : ℝ≥0∞} :
    algorithmError S F L φ ≤ c ↔ ∀ f ∈ F, ‖S f - φ (fun i ↦ L i f)‖ₑ ≤ c :=
  iSup₂_le_iff

/-- The minimal error is at most the worst-case error of each admissible algorithm. -/
theorem minimalError_le_algorithmError {L : Fin n → StrongDual ℝ E} (hL : ∀ i, L i ∈ Λ)
    (φ : (Fin n → ℝ) → G) : minimalError S F Λ n ≤ algorithmError S F L φ :=
  (iInf₂_le L hL).trans (iInf_le _ φ)

/-- `c ≤ e(n)` exactly when every admissible algorithm has worst-case error at least `c`. -/
theorem le_minimalError_iff {c : ℝ≥0∞} :
    c ≤ minimalError S F Λ n ↔
      ∀ L : Fin n → StrongDual ℝ E, (∀ i, L i ∈ Λ) → ∀ φ, c ≤ algorithmError S F L φ := by
  simp only [minimalError_def, le_iInf_iff]

/-- An algorithm using `n` functionals from `Λ` with worst-case error at most `ε` gives
`n(ε) ≤ n`. -/
theorem informationComplexity_le {L : Fin n → StrongDual ℝ E} (hL : ∀ i, L i ∈ Λ)
    {φ : (Fin n → ℝ) → G} {ε : ℝ≥0∞} (h : algorithmError S F L φ ≤ ε) :
    informationComplexity S F Λ ε ≤ n :=
  iInf₂_le n ⟨L, hL, φ, h⟩

/-- **More information does not hurt.** For a nonempty class `Λ`, an algorithm using `m`
functionals is also one using `n ≥ m` functionals, the others ignored, so `e(n) ≤ e(m)`. -/
theorem minimalError_antitone (hΛ : Λ.Nonempty) : Antitone (minimalError S F Λ) := by
  intro m n hmn
  obtain ⟨ℓ, hℓ⟩ := hΛ
  refine le_minimalError_iff.2 fun L hL φ ↦ ?_
  -- Pad `L` with `ℓ` and let the algorithm read only the first `m` values.
  let L' : Fin n → StrongDual ℝ E := fun i ↦ if h : (i : ℕ) < m then L ⟨i, h⟩ else ℓ
  have hL' : ∀ i, L' i ∈ Λ := fun i ↦ by
    by_cases h : (i : ℕ) < m
    · simpa [L', h] using hL ⟨i, h⟩
    · simpa [L', h] using hℓ
  have hN (f : E) : (fun j : Fin m ↦ L' (Fin.castLE hmn j) f) = fun j ↦ L j f := by
    ext j
    simp [L', j.isLt]
  refine (minimalError_le_algorithmError hL' fun y ↦ φ fun j ↦ y (Fin.castLE hmn j)).trans ?_
  simp only [algorithmError_def, hN, le_refl]

end Definitions

/-- **The initial error on the unit ball** of a bounded linear map is its operator norm. -/
theorem initialError_closedBall {E G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (S : E →L[ℝ] G) :
    initialError S (closedBall 0 1) = ‖S‖₊ := by
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) ?_
  · rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact S.unit_le_opNorm f (mem_closedBall_zero_iff.1 hf)
  · set e := initialError S (closedBall 0 1)
    rcases eq_top_or_lt_top e with he | he
    · rw [he]
      exact le_top
    -- Every unit vector lies in the ball, so `‖S‖ ≤ e`.
    have hS : ‖S‖ ≤ e.toReal := S.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun x hx ↦ by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono he.ne
        (le_iSup₂ (f := fun f _ ↦ ‖S f‖ₑ) x (mem_closedBall_zero_iff.2 hx.le))
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, ← ENNReal.ofReal_toReal he.ne]
    exact ENNReal.ofReal_le_ofReal hS

end TauCeti

namespace ContinuousLinearMap

open TauCeti

/-- A bounded map `R` of rank at most `n` gives an algorithm using `n` functionals whose
worst-case error on the unit ball is at most `‖S - R‖`: the image of `R` in the separation
quotient of `G` is finite-dimensional, and `R` factors, up to norm zero, through the coordinates
of that image. -/
private theorem minimalError_closedBall_le_nnnorm_sub {E G : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup G] [NormedSpace ℝ G] (S : E →L[ℝ] G) {n : ℕ}
    {R : E →L[ℝ] G} (hR : R.rank ≤ n) :
    minimalError S (closedBall 0 1) Set.univ n ≤ ‖S - R‖₊ := by
  set q := SeparationQuotient.mkCLM ℝ G
  set R' := q ∘L R
  set W := LinearMap.range (R' : E →ₗ[ℝ] SeparationQuotient G)
  have : FiniteDimensional ℝ W := Module.rank_lt_aleph0_iff.mp
    ((rank_comp_le_of_rank_le q hR).trans_lt (Cardinal.natCast_lt_aleph0))
  have hm : Module.finrank ℝ W ≤ n := Module.finrank_le_of_rank_le (rank_comp_le_of_rank_le q hR)
  set b := Module.finBasis ℝ W
  -- The coordinates of `R' f` in the basis `b` of the range of `R'`.
  have hW (x : E) : R' x ∈ W := LinearMap.mem_range_self (R' : E →ₗ[ℝ] SeparationQuotient G) x
  let L : Fin (Module.finrank ℝ W) → StrongDual ℝ E := fun j ↦
    (LinearMap.toContinuousLinearMap (b.coord j)).comp (R'.codRestrict W hW)
  have hRf (f : E) : ∑ j, L j f • (b j : SeparationQuotient G) = R' f := by
    have h := congrArg (Subtype.val : W → SeparationQuotient G) (b.sum_repr (R'.codRestrict W hW f))
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul, coe_codRestrict_apply] at h
    simp only [L, coe_comp, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    exact h
  -- The algorithm lifts the coordinates back to `G`.
  set out := SeparationQuotient.outCLM ℝ G
  refine (minimalError_antitone ⟨0, Set.mem_univ _⟩ hm).trans
    ((minimalError_le_algorithmError (L := L) (fun _ ↦ Set.mem_univ _)
      fun y ↦ ∑ j, y j • out (b j)).trans (algorithmError_le_iff.2 fun f hf ↦ ?_))
  beta_reduce
  have hq : q (S f - ∑ j, L j f • out (b j)) = q ((S - R) f) := by
    rw [map_sub, map_sum, sub_apply, map_sub]
    simp only [map_smul, q, out, SeparationQuotient.mkCLM_apply, SeparationQuotient.mk_outCLM]
    rw [hRf]
    simp only [R', coe_comp, Function.comp_apply, q, SeparationQuotient.mkCLM_apply]
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
    ← SeparationQuotient.norm_mk, ← SeparationQuotient.mkCLM_apply ℝ, hq,
    SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk]
  exact (S - R).unit_le_opNorm f (mem_closedBall_zero_iff.1 hf)

/-- **Upper bound for the minimal error.** For a bounded linear map `S` from a normed space to a
normed space, on the unit ball and with all continuous linear functionals allowed, the minimal
error `e(n)` is at most the approximation number `aₙ(S)`. -/
theorem minimalError_closedBall_le_singularValue {E G : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup G] [NormedSpace ℝ G] (S : E →L[ℝ] G) (n : ℕ) :
    minimalError S (closedBall 0 1) Set.univ n ≤ S.singularValue n := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨r, har, hrc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  obtain ⟨R, hR, hSR⟩ := exists_rank_le_nnnorm_sub_lt (ENNReal.coe_lt_coe.1 har)
  exact (S.minimalError_closedBall_le_nnnorm_sub hR).trans_lt
    ((ENNReal.coe_lt_coe.2 hSR).trans hrc)

/-- **Lower bound for the minimal error** (the radius of information). For a bounded linear map
`S` from a Hilbert space to a normed space, on the unit ball, every algorithm using `n`
continuous linear functionals has worst-case error at least `aₙ(S)`. -/
theorem singularValue_le_minimalError_closedBall {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (S : H →L[ℝ] G) (n : ℕ) (Λ : Set (StrongDual ℝ H)) :
    (S.singularValue n : ℝ≥0∞) ≤ minimalError S (closedBall 0 1) Λ n := by
  refine le_minimalError_iff.2 fun L _ φ ↦ ?_
  set e := algorithmError S (closedBall 0 1) L φ
  -- The functionals are `⟪vᵢ, ·⟫`; the common kernel is `Vᗮ` for `V` spanned by the `vᵢ`.
  set v : Fin n → H := fun i ↦ (InnerProductSpace.toDual ℝ H).symm (L i)
  set V := Submodule.span ℝ (Set.range v)
  have hV : Module.rank ℝ V ≤ n := by
    classical
    have h := rank_span_finset_le (R := ℝ) (Finset.univ.image v)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
    exact h.trans (by exact_mod_cast Finset.card_image_le.trans (by simp))
  have hker {x : H} (hx : x ∈ Vᗮ) (i : Fin n) : L i x = 0 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    exact Submodule.inner_right_of_mem_orthogonal (K := V) (Submodule.subset_span ⟨i, rfl⟩) hx
  -- `x` and `-x` carry the same information, so the error is at least `‖S x‖`.
  have hx {x : H} (hx : x ∈ (Vᗮ : Set H) ∩ closedBall 0 1) : (‖S x‖₊ : ℝ≥0∞) ≤ e := by
    have hall := algorithmError_le_iff.1 (le_refl (algorithmError S (closedBall 0 1) L φ))
    have h₁ := hall x hx.2
    have h₂ := hall (-x)
      (by simpa using hx.2)
    have hN : (fun i ↦ L i (-x)) = fun i ↦ L i x := by
      ext i
      rw [map_neg, hker hx.1, neg_zero]
    rw [hN, map_neg] at h₂
    set c := φ fun i ↦ L i x
    have hle : ‖S x‖ ≤ max ‖S x - c‖ ‖-S x - c‖ := by
      have := norm_sub_le (S x - c) (-S x - c)
      rw [show S x - c - (-S x - c) = (2 : ℝ) • S x by module, norm_smul, Real.norm_two] at this
      linarith [le_max_left ‖S x - c‖ ‖-S x - c‖, le_max_right ‖S x - c‖ ‖-S x - c‖]
    calc (‖S x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖S x‖ := by rw [ofReal_norm, eNorm_eq_nnNorm]
      _ ≤ ENNReal.ofReal (max ‖S x - c‖ ‖-S x - c‖) := ENNReal.ofReal_le_ofReal hle
      _ = max ‖S x - c‖ₑ ‖-S x - c‖ₑ := by
        rw [ENNReal.ofReal_max, ofReal_norm, ofReal_norm]
      _ ≤ e := max_le h₁ h₂
  -- Hence `‖S|_{Vᗮ}‖ ≤ e`, and `aₙ(S) ≤ ‖S|_{Vᗮ}‖` since `V` has rank at most `n`.
  have hnorm : (‖S ∘L Vᗮ.subtypeL‖₊ : ℝ≥0∞) ≤ e := by
    rcases eq_top_or_lt_top e with he | he
    · rw [he]
      exact le_top
    rw [← ENNReal.coe_toNNReal he.ne, ENNReal.coe_le_coe,
      ← sSup_image_inter_unitClosedBall_eq_nnNorm_comp_subtypeL]
    refine csSup_le ⟨_, 0, ⟨Vᗮ.zero_mem, mem_closedBall_self zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨x, hx', rfl⟩
    exact ENNReal.coe_le_coe.1 ((hx hx').trans_eq (ENNReal.coe_toNNReal he.ne).symm)
  exact (ENNReal.coe_le_coe.2 (S.singularValue_le_nnnorm_comp_orthogonal hV)).trans hnorm

/-- **The minimal error on the unit ball is the approximation number** (Novak–Wozniakowski,
Corollary 4.12, p. 119, there for compact `S` between Hilbert spaces). For a bounded linear map
`S` from a Hilbert space to a normed space, with all continuous linear functionals allowed,
`e(n) = aₙ(S)`; no compactness is needed. -/
theorem minimalError_closedBall_eq_singularValue {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (S : H →L[ℝ] G) (n : ℕ) :
    minimalError S (closedBall 0 1) Set.univ n = S.singularValue n :=
  (S.minimalError_closedBall_le_singularValue n).antisymm
    (S.singularValue_le_minimalError_closedBall n Set.univ)

end ContinuousLinearMap
