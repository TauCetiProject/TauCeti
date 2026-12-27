/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.StringBasis.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.QuantumGroups.QuantumInteger.Binomial
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
import TauCeti.RepresentationTheory.Crystal.String.Filtration

/-!
# String bases of modules from the formula for `Fᵢ`

Let `M` be a module over a quantized enveloping algebra with generic parameter, integrable along the
simple root `i`. Let `b` be a basis of weight vectors of `M` with a function `ε` on the index set
such that `Fᵢⁿ M` is the span of the `b j` with `ε j ≥ n`. Suppose that `Fᵢ (b j)` is
`[ε j + 1]ᵢ b (f j)` modulo `Fᵢ^(ε j + 2) M`, where the partial map `f` is injective and its image
is the set of the `j` with `ε j ≠ 0`. Let `e` be the inverse of `f` and
`φ j = ε j + ⟨wt (b j), hᵢ⟩`. The lower global basis of an integrable highest-weight module has
these properties (Kashiwara 1993); this is not proved here.

This file proves that `φ j ≥ 0`, that `f j` is defined if and only if `φ j ≠ 0`, and that
`Eᵢ (b j)` is `[φ j + 1]ᵢ b (e j)` modulo the span of the `b k` with `φ k ≥ φ j + 2`. So `b` is a
string basis for `Fᵢ` and `Eᵢ`. The formula for `Eᵢ` is a consequence of the one for `Fᵢ` and of the
commutation relation, by induction on `ε`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis`: the conditions on `b`, `ε`, `f`, `e`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis.e_smul_sub_mem`: the formula for `Eᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis.isStringBasis`: `b` is a string basis.
* `TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis.quantumDividedPower_f_smul_sub_mem`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis.quantumDividedPower_e_smul_sub_mem`: the
  formulas for the divided powers.
* `TauCeti.QuantizedEnvelopingAlgebra.IsLowerStringBasis.range_e_pow`: `Eᵢⁿ M` is the span of the
  `b j` with `φ j ≥ n`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003), 173--187,
  Lemmas 3.1 and 3.2.
-/

public section

open Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-! ### The images of the powers of `Fᵢ` -/

variable (D q M) in
/-- The subspace `Fᵢⁿ M`. -/
private noncomputable def fPowRange (i : ι) (n : ℕ) : Submodule K M :=
  LinearMap.range (Algebra.lsmul K K M (f D q i ^ n))

private theorem mem_fPowRange {i : ι} {n : ℕ} {x : M} :
    x ∈ fPowRange D q M i n ↔ ∃ y : M, f D q i ^ n • y = x := Iff.rfl

private theorem fPowRange_anti {i : ι} {m n : ℕ} (hmn : m ≤ n) :
    fPowRange D q M i n ≤ fPowRange D q M i m := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_fPowRange.1 hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact mem_fPowRange.2 ⟨f D q i ^ k • y, by rw [pow_add, mul_smul]⟩

private theorem f_smul_mem_fPowRange {i : ι} {n : ℕ} {x : M} (hx : x ∈ fPowRange D q M i n) :
    f D q i • x ∈ fPowRange D q M i (n + 1) := by
  obtain ⟨y, rfl⟩ := mem_fPowRange.1 hx
  exact mem_fPowRange.2 ⟨y, by rw [pow_succ', mul_smul]⟩

/-- A vector whose string components `uₙ` with `n < m` vanish lies in `Fᵢᵐ M`. -/
private theorem mem_fPowRange_of_isStringDecomposition {i : ι} {mu : X} {x : M} {us : ℕ →₀ M}
    (hus : IsStringDecomposition D q i (f D q i) mu x us) {m : ℕ} (h : ∀ n, us n ≠ 0 → m ≤ n) :
    x ∈ fPowRange D q M i m := by
  rw [hus.eq_sum]
  refine sum_mem fun n hn => fPowRange_anti (h n (Finsupp.mem_support_iff.1 hn)) ?_
  dsimp only
  rw [quantumDividedPower_def, smul_assoc]
  exact Submodule.smul_mem _ _ (mem_fPowRange.2 ⟨_, rfl⟩)

section Integrable

variable {i : ι} (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {mu : X} {x : M} (hx : x ∈ weightSpace D q M mu) {m : ℕ}
include hM hgen hx

/-- If `m + ⟨μ, hᵢ⟩ < 0`, then `M_μ ⊆ Fᵢ^(m+1) M`. -/
private theorem mem_fPowRange_of_neg (h : m + D.pairing mu (D.coroot i) < 0) :
    x ∈ fPowRange D q M i (m + 1) := by
  obtain ⟨us, hus, -⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hx
  refine mem_fPowRange_of_isStringDecomposition hus fun n hn => ?_
  have h1 := hus.le_pairing hn
  rw [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
    D.pairing_root_coroot_self, nsmul_eq_mul] at h1
  omega

/-- If `m + ⟨μ, hᵢ⟩ = 0`, then `Fᵢ M_μ ⊆ Fᵢ^(m+2) M`. -/
private theorem f_smul_mem_fPowRange_of_eq_zero (h : m + D.pairing mu (D.coroot i) = 0) :
    f D q i • x ∈ fPowRange D q M i (m + 2) := by
  obtain ⟨us, hus, -⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hx
  rw [hus.eq_sum, Finsupp.smul_sum]
  refine sum_mem fun n hn => ?_
  have hn0 := Finsupp.mem_support_iff.1 hn
  have hp : D.pairing (mu + n • D.root i) (D.coroot i) = D.pairing mu (D.coroot i) + n * 2 := by
    rw [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
      D.pairing_root_coroot_self, nsmul_eq_mul]
  have h1 := hus.le_pairing hn0
  dsimp only
  rw [quantumDividedPower_def, smul_assoc, smul_comm (f D q i), ← mul_smul, ← pow_succ']
  refine Submodule.smul_mem _ _ ?_
  rcases Nat.lt_or_ge m n with hmn | hmn
  · exact fPowRange_anti (by omega) (mem_fPowRange.2 ⟨us n, rfl⟩)
  · -- the component `uₘ` has weight `m`, so `Fᵢ^(m+1)` kills it
    have h2 := f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen (hus.mem_weightSpace n)
      (hus.e_smul_eq_zero n) (hM.exists_pow_f_smul_eq_zero rfl _)
    rw [show (D.pairing (mu + n • D.root i) (D.coroot i) + 1).toNat = n + 1 by omega] at h2
    rw [h2]
    exact zero_mem _

omit hx in
/-- If `y` has weight `μ + k αᵢ` and `k + ⟨μ, hᵢ⟩ ≥ m`, then `Fᵢᵏ y ∈ Eᵢᵐ M`. -/
private theorem f_pow_smul_mem_range_e_pow {k : ℕ} (hk : m ≤ k + D.pairing mu (D.coroot i)) {y : M}
    (hy : y ∈ weightSpace D q M (mu + k • D.root i)) :
    f D q i ^ k • y ∈ LinearMap.range (Algebra.lsmul K K M (e D q i ^ m)) := by
  obtain ⟨us, hus, -⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hy
  rw [hus.eq_sum, Finsupp.smul_sum]
  refine sum_mem fun n _ => ?_
  have hp : D.pairing (mu + k • D.root i + n • D.root i) (D.coroot i) =
      D.pairing mu (D.coroot i) + k * 2 + n * 2 := by
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
      D.pairing_root_coroot_self, nsmul_eq_mul]
  have h1 := e_pow_smul_f_pow_add_smul i (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) m (k + n)
  have h2 : (∏ j ∈ Finset.range m, quantumInteger (q ^ D.symmetrizer i) ((k + n : ℕ) + j + 1) *
      quantumInteger (q ^ D.symmetrizer i) (D.pairing (mu + k • D.root i + n • D.root i)
        (D.coroot i) - ((k + n : ℕ) + j))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact mul_ne_zero (quantumInteger_ne_zero hgen (by omega))
      (quantumInteger_ne_zero hgen (by rw [hp]; push_cast; omega))
  dsimp only
  rw [quantumDividedPower_def, smul_assoc, smul_comm (f D q i ^ k), ← mul_smul, ← pow_add]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ h2).1 ?_)
  rw [← h1]
  exact ⟨_, rfl⟩

end Integrable

/-- In a type-1 weight module over generic `q`, a vector of weight `μ` in `Fᵢᵏ M` is the image of a
vector of weight `μ + k αᵢ`. -/
theorem exists_mem_weightSpace_f_pow_smul_eq (hM : IsTypeOneWeightModule D q M)
    (hq : IsGenericQuantumParameter q) {i : ι} {k : ℕ} {mu : X} {x : M}
    (hx : x ∈ weightSpace D q M mu)
    (hxk : x ∈ LinearMap.range (Algebra.lsmul K K M (f D q i ^ k))) :
    ∃ y ∈ weightSpace D q M (mu + k • D.root i), f D q i ^ k • y = x := by
  obtain ⟨y, rfl⟩ := mem_fPowRange.1 hxk
  have h1 : y ∈ weightSpace D q M (mu + k • D.root i) ⊔
      ⨆ nu, ⨆ (_ : nu ≠ mu + k • D.root i), weightSpace D q M nu := by
    rw [← iSup_split_single, isTypeOneWeightModule_iff.1 hM]
    exact mem_top
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_sup.1 h1
  refine ⟨y₁, hy₁, ?_⟩
  have h2 : (⨆ nu, ⨆ (_ : nu ≠ mu + k • D.root i), weightSpace D q M nu) ≤
      (⨆ nu, ⨆ (_ : nu ≠ mu), weightSpace D q M nu).comap
        (Algebra.lsmul K K M (f D q i ^ k)) := by
    refine iSup₂_le fun nu hnu z hz => ?_
    exact mem_iSup_of_mem (nu - k • D.root i) (mem_iSup_of_mem
      (fun h => hnu (sub_eq_iff_eq_add.1 h)) (f_pow_smul_mem_weightSpace hz i k))
  have h3 : f D q i ^ k • y₁ ∈ weightSpace D q M mu := by
    simpa using f_pow_smul_mem_weightSpace hy₁ i k
  have h4 : f D q i ^ k • y₂ = 0 := by
    refine disjoint_def.1 (iSupIndep_weightSpace (D := D) (M := M) hq mu) _ ?_ (h2 hy₂)
    rw [smul_add] at hx
    simpa using sub_mem hx h3
  rw [smul_add, h4, add_zero]

/-! ### The formula for `Eᵢ` -/

variable (D q) in
/-- **Lower string bases.** The vectors `b j` have weights `wt j`, the image of `Fᵢⁿ` is the span
of the `b j` with `ε j ≥ n`, and `Fᵢ (b j)` is `[ε j + 1]ᵢ b (f j)` modulo the span of the `b k`
with `ε k > ε j + 1`. The partial maps `f` and `e` are inverse to each other, `f` raises `ε` by
one, and `e` is defined where `ε` is not zero. -/
structure IsLowerStringBasis {I : Type*} (b : Module.Basis I K M) (i : ι) (wt : I → X) (ε : I → ℕ)
    (fc ec : I → Option I) : Prop where
  mem_weightSpace : ∀ j, b j ∈ weightSpace D q M (wt j)
  range_f_pow : ∀ n, LinearMap.range (Algebra.lsmul K K M (f D q i ^ n)) =
    span K (b '' {j | n ≤ ε j})
  f_eq_some_iff : ∀ {j k}, fc j = some k ↔ ec k = some j
  ε_of_f_eq_some : ∀ {j k}, fc j = some k → ε k = ε j + 1
  exists_e_eq_some : ∀ {j}, ε j ≠ 0 → ∃ k, ec j = some k
  f_smul_sub_mem : ∀ j, f D q i • b j - quantumInteger (q ^ D.symmetrizer i) (ε j + 1) •
    (fc j).elim 0 b ∈ span K (b '' {k | ε j + 1 < ε k})

/-- The divided powers of an element `x` of the algebra which moves the `b j` one step along
strings, up to terms that are further along. -/
private theorem quantumDividedPower_smul_sub_mem {I : Type*} {b : Module.Basis I K M} {δ : I → ℕ}
    {g : I → Option I} {p : K} (hp : IsGenericQuantumParameter p)
    {x : QuantizedEnvelopingAlgebra D q} (hδ : ∀ {j k}, g j = some k → δ k = δ j + 1)
    (hx : ∀ j, x • b j - quantumInteger p (δ j + 1) • (g j).elim 0 b ∈
      span K (b '' {k | δ j + 1 < δ k})) (n : ℕ) (j : I) :
    quantumDividedPower p x n • b j - quantumBinomial p (δ j + n) n •
      (Option.iterate g n j).elim 0 b ∈ span K (b '' {k | δ j + n < δ k}) := by
  have hint (r : ℤ) : laurentEval (Units.mk0 p hp.ne_zero)
      (laurentQuantumInteger r) = quantumInteger p r :=
    laurentEval_laurentQuantumInteger (u := Units.mk0 p hp.ne_zero) hp.sub_inv_ne_zero r
  have h := dividedPower_apply_sub_mem_span b (Units.mk0 p hp.ne_zero)
    (F := fun k => Algebra.lsmul K K M (quantumDividedPower p x k)) hδ
    (by rw [quantumDividedPower_zero, map_one])
    (fun j => by
      rw [hint, quantumDividedPower_one hp.sub_inv_ne_zero]
      exact_mod_cast hx j) n
    (fun j _ => by
      rw [hint, ← map_mul, ← map_smul, quantumDividedPower_one hp.sub_inv_ne_zero,
        mul_quantumDividedPower_self x (quantumFactorial_ne_zero hp _)])
    (fun j _ => by
      rw [hint]
      exact mem_nonZeroDivisors_of_ne_zero (quantumInteger_ne_zero hp (by omega))) j
  rwa [laurentEval_laurentQuantumBinomial] at h

namespace IsLowerStringBasis

variable {I : Type*} {b : Module.Basis I K M} {i : ι} {wt : I → X} {ε : I → ℕ}
  {fc ec : I → Option I} (h : IsLowerStringBasis D q b i wt ε fc ec)
include h

private theorem fPowRange_eq (n : ℕ) : fPowRange D q M i n = span K (b '' {j | n ≤ ε j}) :=
  h.range_f_pow n

private theorem not_mem_fPowRange (j : I) : b j ∉ fPowRange D q M i (ε j + 1) := by
  rw [h.fPowRange_eq, b.mem_span_image, b.repr_self, Finsupp.support_single _ one_ne_zero]
  simp

private theorem f_smul_sub_mem_fPowRange (j : I) : f D q i • b j -
    quantumInteger (q ^ D.symmetrizer i) (ε j + 1) • (fc j).elim 0 b ∈
      fPowRange D q M i (ε j + 2) := by
  rw [h.fPowRange_eq]
  exact h.f_smul_sub_mem j

/-- `Eᵢ` maps `Fᵢ^(n+1) M` into `Fᵢⁿ M`. -/
private theorem e_smul_mem_fPowRange {n : ℕ} {x : M} (hx : x ∈ fPowRange D q M i (n + 1)) :
    e D q i • x ∈ fPowRange D q M i n := by
  obtain ⟨y, rfl⟩ := mem_fPowRange.1 hx
  induction b.mem_span y using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [e_smul_f_pow_succ_smul (h.mem_weightSpace j) i n]
    exact add_mem (fPowRange_anti n.le_succ (mem_fPowRange.2 ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (mem_fPowRange.2 ⟨_, rfl⟩))
  | zero => simp
  | add y z _ _ hy hz =>
    rw [smul_add, smul_add]
    exact add_mem (hy (mem_fPowRange.2 ⟨_, rfl⟩)) (hz (mem_fPowRange.2 ⟨_, rfl⟩))
  | smul c y _ hy =>
    rw [smul_comm _ c, smul_comm _ c]
    exact Submodule.smul_mem _ c (hy (mem_fPowRange.2 ⟨_, rfl⟩))

/-- `Fᵢ (b (e j))` is `[ε j]ᵢ b j` modulo `Fᵢ^(ε j + 1) M`. -/
private theorem f_smul_elim_sub_mem (j : I) : f D q i • (ec j).elim 0 b -
    quantumInteger (q ^ D.symmetrizer i) (ε j) • b j ∈ fPowRange D q M i (ε j + 1) := by
  cases hj : ec j with
  | none =>
    have h0 : ε j = 0 := by
      by_contra h0
      obtain ⟨k, hk⟩ := h.exists_e_eq_some h0
      simp [hj] at hk
    simp [h0]
  | some k =>
    have hk := h.f_eq_some_iff.2 hj
    have h1 := h.f_smul_sub_mem_fPowRange k
    rw [hk, Option.elim_some] at h1
    rw [Option.elim_some, h.ε_of_f_eq_some hk]
    exact_mod_cast h1

/-- `EᵢFᵢ (b j)` from the formula for `Eᵢ (b j)`. -/
private theorem e_smul_f_smul_sub_mem {j : I}
    (hj : e D q i • b j - quantumInteger (q ^ D.symmetrizer i)
      (ε j + D.pairing (wt j) (D.coroot i) + 1) • (ec j).elim 0 b ∈ fPowRange D q M i (ε j)) :
    e D q i • f D q i • b j - (quantumInteger (q ^ D.symmetrizer i)
      (ε j + D.pairing (wt j) (D.coroot i)) * quantumInteger (q ^ D.symmetrizer i) (ε j + 1)) •
        b j ∈ fPowRange D q M i (ε j + 1) := by
  have h1 := e_smul_f_pow_succ_smul (h.mem_weightSpace j) i 0
  have h2 := f_smul_mem_fPowRange hj
  have h3 := Submodule.smul_mem _ (quantumInteger (q ^ D.symmetrizer i)
    (ε j + D.pairing (wt j) (D.coroot i) + 1)) (h.f_smul_elim_sub_mem j)
  have h4 := quantumInteger_sub (q ^ D.symmetrizer i) (ε j + D.pairing (wt j) (D.coroot i)) (ε j)
  rw [add_sub_cancel_left] at h4
  by_cases h5 : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ = 0
  · simp only [quantumInteger_def, h5, div_zero, zero_mul, zero_smul, sub_zero] at h2 ⊢
    rw [zero_add, pow_one, pow_zero, one_smul] at h1
    rw [h1]
    simpa [quantumInteger_def, h5] using h2
  have h6 : quantumInteger (q ^ D.symmetrizer i) 1 = 1 := by
    rw [quantumInteger_def]
    simp [h5]
  rw [zero_add, pow_one, pow_zero, one_smul, Nat.cast_zero, zero_add, h6, one_mul, sub_zero,
    h4] at h1
  rw [h1]
  convert add_mem h2 h3 using 1
  rw [smul_sub, smul_sub, smul_smul (quantumInteger _ _) (quantumInteger _ _) (b j), sub_smul,
    smul_comm (f D q i)
    (quantumInteger (q ^ D.symmetrizer i) (ε j + D.pairing (wt j) (D.coroot i) + 1))]
  abel

/-- The `b j` span, so `M` is a type-1 weight module. -/
theorem isTypeOneWeightModule : IsTypeOneWeightModule D q M := by
  rw [isTypeOneWeightModule_iff, eq_top_iff, ← b.span_eq, span_le]
  rintro _ ⟨j, rfl⟩
  exact mem_iSup_of_mem (wt j) (h.mem_weightSpace j)

variable (hq : IsGenericQuantumParameter q)
include hq

/-- Only the `b k` of weight `μ` occur in a vector of weight `μ`. -/
theorem wt_eq_of_repr_ne_zero {μ : X} {x : M} (hx : x ∈ weightSpace D q M μ) {k : I}
    (hk : b.repr x k ≠ 0) : wt k = μ := by
  by_contra hne
  exact b.ne_zero k <| disjoint_def.1 ((iSupIndep_weightSpace (D := D) (M := M) hq).pairwiseDisjoint
    hne) _ (h.mem_weightSpace k)
      (mem_weightSpace_of_repr_ne_zero (fun l => ⟨wt l, h.mem_weightSpace l⟩) hx hk)

/-- `b j` is the image under `Fᵢ^(ε j)` of a weight vector. -/
theorem exists_mem_weightSpace_f_pow_smul_eq (j : I) :
    ∃ y ∈ weightSpace D q M (wt j + ε j • D.root i), f D q i ^ ε j • y = b j :=
  QuantizedEnvelopingAlgebra.exists_mem_weightSpace_f_pow_smul_eq h.isTypeOneWeightModule hq
    (h.mem_weightSpace j) (by
      rw [h.range_f_pow]
      exact subset_span ⟨j, by rw [Set.mem_ofPred_eq], rfl⟩)

/-- `fᵢ` lowers the weight by `αᵢ`. -/
theorem wt_of_f_eq_some {j k : I} (hj : fc j = some k) : wt k = wt j - D.root i := by
  refine h.wt_eq_of_repr_ne_zero hq (f_smul_mem_weightSpace (h.mem_weightSpace j) i)
    fun h0 => ?_
  have h1 := h.f_smul_sub_mem j
  rw [hj, Option.elim_some, b.mem_span_image] at h1
  have h2 : k ∈ (b.repr (f D q i • b j -
      quantumInteger (q ^ D.symmetrizer i) (ε j + 1) • b k)).support := by
    rw [Finsupp.mem_support_iff, map_sub, map_smul b.repr (quantumInteger _ _), b.repr_self,
      sub_apply, h0, smul_apply, Finsupp.single_eq_same, zero_sub, neg_ne_zero, smul_eq_mul,
      mul_one]
    exact quantumInteger_ne_zero (hq.pow (D.symmetrizer_pos i)) (by omega)
  have h3 := h1 h2
  rw [Set.mem_ofPred_eq, h.ε_of_f_eq_some hj] at h3
  omega

/-- The formula for `Eᵢ`, modulo the images of the powers of `Fᵢ`. -/
private theorem e_smul_sub_mem_fPowRange (j : I) :
    e D q i • b j - quantumInteger (q ^ D.symmetrizer i)
      (ε j + D.pairing (wt j) (D.coroot i) + 1) • (ec j).elim 0 b ∈ fPowRange D q M i (ε j) := by
  induction hn : ε j generalizing j with
  | zero => exact mem_fPowRange.2 ⟨_, by rw [pow_zero, one_smul]⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := h.exists_e_eq_some (j := j) (by omega)
    have hf := h.f_eq_some_iff.2 hk
    have hε : ε k = m := by have := h.ε_of_f_eq_some hf; omega
    have hwt : wt j = wt k - D.root i := h.wt_of_f_eq_some hq hf
    have hgen := hq.pow (D.symmetrizer_pos i)
    have h0 : quantumInteger (q ^ D.symmetrizer i) (ε k + 1) ≠ 0 :=
      quantumInteger_ne_zero hgen (by omega)
    have h1 := h.e_smul_f_smul_sub_mem (hε ▸ ih k hε)
    have h2 := h.e_smul_mem_fPowRange (h.f_smul_sub_mem_fPowRange k)
    rw [hf, Option.elim_some, smul_sub] at h2
    rw [hk, Option.elim_some, hwt, map_sub, LinearMap.sub_apply, D.pairing_root_coroot_self]
    have h3 := Submodule.smul_mem _ (quantumInteger (q ^ D.symmetrizer i) (ε k + 1))⁻¹
      (sub_mem h1 h2)
    rw [smul_comm (e D q i) (quantumInteger _ _), sub_sub_sub_cancel_left, smul_sub,
      inv_smul_smul₀ h0, mul_comm, mul_smul, inv_smul_smul₀ h0] at h3
    rw [← hε]
    convert h3 using 4
    push_cast
    ring

variable (hM : IsIntegrableAlong D q M {i})

omit hq in
/-- `EᵢFᵢ (b j)` is `[φ j]ᵢ [ε j + 1]ᵢ b j` modulo `Fᵢ^(ε j + 1) M`. -/
private theorem e_smul_f_smul_sub_mem_fPowRange (hq : IsGenericQuantumParameter q) (j : I) :
    e D q i • f D q i • b j - (quantumInteger (q ^ D.symmetrizer i)
      (ε j + D.pairing (wt j) (D.coroot i)) * quantumInteger (q ^ D.symmetrizer i) (ε j + 1)) •
        b j ∈ fPowRange D q M i (ε j + 1) :=
  h.e_smul_f_smul_sub_mem (h.e_smul_sub_mem_fPowRange hq j)

include hM

/-- `φ j = ε j + ⟨wt j, hᵢ⟩` is not negative. -/
theorem ε_add_pairing_nonneg (j : I) : 0 ≤ ε j + D.pairing (wt j) (D.coroot i) := by
  by_contra! hneg
  exact h.not_mem_fPowRange j
    (mem_fPowRange_of_neg hM (hq.pow (D.symmetrizer_pos i)) (h.mem_weightSpace j) hneg)

/-- `fᵢ` is defined exactly where `φ` is not zero. -/
theorem exists_f_eq_some_iff {j : I} :
    (∃ k, fc j = some k) ↔ ε j + D.pairing (wt j) (D.coroot i) ≠ 0 := by
  have hgen := hq.pow (D.symmetrizer_pos i)
  have h0 : quantumInteger (q ^ D.symmetrizer i) (ε j + 1) ≠ 0 :=
    quantumInteger_ne_zero hgen (by omega)
  have h1 := h.f_smul_sub_mem_fPowRange j
  constructor
  · rintro ⟨k, hk⟩ hφ
    have h2 := sub_mem (f_smul_mem_fPowRange_of_eq_zero hM hgen (h.mem_weightSpace j) hφ) h1
    rw [sub_sub_cancel, hk, Option.elim_some, Submodule.smul_mem_iff _ h0] at h2
    refine h.not_mem_fPowRange k ?_
    rwa [h.ε_of_f_eq_some hk]
  · intro hφ
    by_contra! hj
    rw [Option.eq_none_iff_forall_ne_some.2 hj, Option.elim_none, smul_zero, sub_zero] at h1
    have h2 := sub_mem (h.e_smul_mem_fPowRange h1) (h.e_smul_f_smul_sub_mem_fPowRange hq j)
    rw [sub_sub_cancel, Submodule.smul_mem_iff _ (mul_ne_zero (quantumInteger_ne_zero hgen hφ) h0)]
      at h2
    exact h.not_mem_fPowRange j h2

/-- **The formula for `Eᵢ`**: `Eᵢ (b j)` is `[φ j + 1]ᵢ b (e j)` modulo the span of the `b k` with
`φ k > φ j + 1`, where `φ j = ε j + ⟨wt j, hᵢ⟩`. -/
theorem e_smul_sub_mem (j : I) : e D q i • b j - quantumInteger (q ^ D.symmetrizer i)
    (ε j + D.pairing (wt j) (D.coroot i) + 1) • (ec j).elim 0 b ∈
      span K (b '' {k | (ε j + D.pairing (wt j) (D.coroot i)).toNat + 1 <
        (ε k + D.pairing (wt k) (D.coroot i)).toNat}) := by
  have h1 := h.e_smul_sub_mem_fPowRange hq j
  rw [h.fPowRange_eq, b.mem_span_image] at h1
  have hw : e D q i • b j - quantumInteger (q ^ D.symmetrizer i)
      (ε j + D.pairing (wt j) (D.coroot i) + 1) • (ec j).elim 0 b ∈
        weightSpace D q M (wt j + D.root i) := by
    refine sub_mem (e_smul_mem_weightSpace (h.mem_weightSpace j) i) (Submodule.smul_mem _ _ ?_)
    cases hj : ec j with
    | none => exact zero_mem _
    | some k =>
      rw [h.wt_of_f_eq_some hq (h.f_eq_some_iff.2 hj), sub_add_cancel]
      exact h.mem_weightSpace k
  refine b.mem_span_image.2 fun k hk => ?_
  have h2 := h1 hk
  have h3 := h.wt_eq_of_repr_ne_zero hq hw (Finsupp.mem_support_iff.1 hk)
  have h4 := h.ε_add_pairing_nonneg hq hM j
  rw [Set.mem_ofPred_eq] at h2 ⊢
  rw [h3, map_add, LinearMap.add_apply, D.pairing_root_coroot_self]
  omega

/-- **A lower string basis is a string basis** for `Fᵢ` and `Eᵢ`, with
`φ j = ε j + ⟨wt j, hᵢ⟩`. -/
theorem isStringBasis : b.IsStringBasis (Algebra.lsmul K K M (f D q i))
    (Algebra.lsmul K K M (e D q i)) fc ec
      (fun j => (ε j + D.pairing (wt j) (D.coroot i)).toNat) ε := by
  have hgen := hq.pow (D.symmetrizer_pos i)
  have hφ := h.ε_add_pairing_nonneg hq hM
  have hroot := D.pairing_root_coroot_self i
  have hspan {mu : X} {x : M} (hx : x ∈ weightSpace D q M mu) {d : ℤ}
      (hd : D.pairing mu (D.coroot i) = d) : x ∈ span K (b '' {k |
        (((ε k + D.pairing (wt k) (D.coroot i)).toNat : ℕ) : ℤ) - ε k = d}) := by
    refine b.mem_span_image.2 fun k hk => ?_
    have h1 := h.wt_eq_of_repr_ne_zero hq hx (Finsupp.mem_support_iff.1 hk)
    have h2 := hφ k
    rw [Set.mem_ofPred_eq, ← hd, ← h1]
    omega
  refine
    { f_eq_some_iff := h.f_eq_some_iff
      φ_of_f_eq_some := fun {j k} hj => ?_
      ε_of_f_eq_some := h.ε_of_f_eq_some
      exists_f_eq_some := fun {j} hj => (h.exists_f_eq_some_iff hq hM).2 (by omega)
      exists_e_eq_some := h.exists_e_eq_some
      F_sub_mem := fun j => ⟨_, quantumInteger_ne_zero hgen (r := ε j + 1) (by omega),
        h.f_smul_sub_mem j⟩
      E_sub_mem := fun j => ⟨_, quantumInteger_ne_zero hgen
        (r := ε j + D.pairing (wt j) (D.coroot i) + 1) (by have := hφ j; omega),
          h.e_smul_sub_mem hq hM j⟩
      F_mem := fun j => hspan (f_smul_mem_weightSpace (h.mem_weightSpace j) i) ?_
      E_mem := fun j => hspan (e_smul_mem_weightSpace (h.mem_weightSpace j) i) ?_ }
  · have h1 := hφ k
    rw [h.wt_of_f_eq_some hq hj, h.ε_of_f_eq_some hj, map_sub, LinearMap.sub_apply, hroot] at h1 ⊢
    omega
  · have h1 := hφ j
    rw [map_sub, LinearMap.sub_apply, hroot]
    omega
  · have h1 := hφ j
    rw [map_add, LinearMap.add_apply, hroot]
    omega

/-- `Eᵢⁿ M` is the span of the `b j` with `φ j ≥ n`, where `φ j = ε j + ⟨wt j, hᵢ⟩`. -/
theorem range_e_pow (n : ℕ) : LinearMap.range (Algebra.lsmul K K M (e D q i ^ n)) =
    span K (b '' {j | n ≤ (ε j + D.pairing (wt j) (D.coroot i)).toNat}) := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    induction n with
    | zero => simp [b.span_eq]
    | succ n ih =>
      have h1 := (h.isStringBasis hq hM).symm.F_apply_mem_of_le ih
      rw [pow_succ', map_mul]
      exact h1
  · rintro _ ⟨j, hj, rfl⟩
    have h1 := h.ε_add_pairing_nonneg hq hM j
    rw [Set.mem_ofPred_eq] at hj
    obtain ⟨y, hy, hyj⟩ := h.exists_mem_weightSpace_f_pow_smul_eq hq j
    rw [← hyj]
    exact f_pow_smul_mem_range_e_pow hM (hq.pow (D.symmetrizer_pos i)) (by omega) hy

omit hq hM in
/-- **The formula for `Fᵢ^(n)`**: `Fᵢ^(n) (b j)` is `[ε j + n choose n]ᵢ b (fⁿ j)` modulo the span
of the `b k` with `ε k > ε j + n`. -/
theorem quantumDividedPower_f_smul_sub_mem (hq : IsGenericQuantumParameter q) (n : ℕ) (j : I) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • b j -
        quantumBinomial (q ^ D.symmetrizer i) (ε j + n) n • (Option.iterate fc n j).elim 0 b ∈
      span K (b '' {k | ε j + n < ε k}) :=
  quantumDividedPower_smul_sub_mem (hq.pow (D.symmetrizer_pos i)) h.ε_of_f_eq_some
    h.f_smul_sub_mem n j

/-- **The formula for `Eᵢ^(n)`**: `Eᵢ^(n) (b j)` is `[φ j + n choose n]ᵢ b (eⁿ j)` modulo the span
of the `b k` with `φ k > φ j + n`, where `φ j = ε j + ⟨wt j, hᵢ⟩`. -/
theorem quantumDividedPower_e_smul_sub_mem (n : ℕ) (j : I) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • b j -
        quantumBinomial (q ^ D.symmetrizer i) ((ε j + D.pairing (wt j) (D.coroot i)).toNat + n) n •
          (Option.iterate ec n j).elim 0 b ∈
      span K (b '' {k | (ε j + D.pairing (wt j) (D.coroot i)).toNat + n <
        (ε k + D.pairing (wt k) (D.coroot i)).toNat}) :=
  quantumDividedPower_smul_sub_mem (hq.pow (D.symmetrizer_pos i))
    (h.isStringBasis hq hM).symm.ε_of_f_eq_some (fun j => by
      have h2 := h.e_smul_sub_mem hq hM j
      rwa [← Int.toNat_of_nonneg (h.ε_add_pairing_nonneg hq hM j)] at h2) n j

end IsLowerStringBasis

end TauCeti.QuantizedEnvelopingAlgebra
