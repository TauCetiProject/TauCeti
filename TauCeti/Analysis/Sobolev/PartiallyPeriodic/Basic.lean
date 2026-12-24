/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.MultiIndex
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Algebra.BigOperators.MultiIndexChoose
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Mixed Sobolev norms on partially periodic domains

A family of weak partial derivatives (`TauCeti.IsWeakDerivFamily`) is taken on the whole
Euclidean covering space. Integrating the squared derivatives over a measurable fundamental
domain gives the mixed Sobolev norm of a periodic function. The derivative condition across the
boundary of that domain is part of the definition. The norm of a periodic function does not depend
on the fundamental domain (`MeasureTheory.IsAddFundamentalDomain.sobolevNormSq_eq`).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ}

/-- The sum of squared `L²` norms of the derivatives over the chosen set. -/
noncomputable def derivativeFamilyNormSq (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (k + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple n m,
    ∫⁻ x in F, ‖g α x‖ₑ ^ 2

/-- Unfolds `derivativeFamilyNormSq` into its sum of integrals. -/
theorem derivativeFamilyNormSq_def (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) :
    derivativeFamilyNormSq F k g = ∑ m ∈ Finset.range (k + 1),
      ∑ α ∈ Finset.Nat.antidiagonalTuple n m, ∫⁻ x in F, ‖g α x‖ₑ ^ 2 :=
  (rfl)

/-- Two families whose entries through order `k` have the same square integrals, over sets that may
differ, have the same squared norm. -/
theorem derivativeFamilyNormSq_congr {F F' : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {g h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (H : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → ∫⁻ x in F, ‖g α x‖ₑ ^ 2 = ∫⁻ x in F', ‖h α x‖ₑ ^ 2) :
    derivativeFamilyNormSq F k g = derivativeFamilyNormSq F' k h :=
  Finset.sum_congr rfl fun _ hm ↦ Finset.sum_congr rfl fun α hα ↦
    H α ((Finset.Nat.mem_antidiagonalTuple.1 hα).trans_le
      (Nat.le_of_lt_succ (Finset.mem_range.1 hm)))

/-- The squared mixed Sobolev norm over `F`. It is infinite if there is no family of weak
derivatives through order `k` on the whole cover. -/
noncomputable def sobolevNormSq (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨅ (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) (_ : IsWeakDerivFamily k u g),
    derivativeFamilyNormSq F k g

/-- Each weak derivative family computes the same mixed Sobolev norm. -/
theorem _root_.TauCeti.IsWeakDerivFamily.sobolevNormSq_eq {F : Set (EuclideanSpace ℝ (Fin n))}
    {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g) :
    sobolevNormSq F k u = derivativeFamilyNormSq F k g := by
  apply le_antisymm
  · exact (iInf_le _ g).trans (iInf_le _ hg)
  · exact le_iInf fun h ↦ le_iInf fun hh ↦ (derivativeFamilyNormSq_congr fun α hα ↦
      lintegral_congr_ae (.fun_comp (ae_restrict_of_ae (hg.ae_eq hh α hα)) (‖·‖ₑ ^ 2))).le

/-- Without a weak derivative family through order `k`, the mixed Sobolev norm is infinite. -/
theorem sobolevNormSq_eq_top_of_not_exists {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : ¬∃ g, IsWeakDerivFamily k u g) :
    sobolevNormSq F k u = ⊤ :=
  top_unique <| le_iInf fun g ↦ le_iInf fun hg ↦ (h ⟨g, hg⟩).elim

/-- At order zero the mixed norm is just the squared `L²` norm on the designated set. -/
@[simp]
theorem sobolevNormSq_zero (F : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    sobolevNormSq F 0 u = ∫⁻ x in F, ‖u x‖ₑ ^ 2 := by
  have hu : IsWeakDerivFamily 0 u (fun _ ↦ u) :=
    .intro rfl fun _ _ h ↦ (Nat.not_lt_zero _ h).elim
  rw [hu.sobolevNormSq_eq]
  simp [derivativeFamilyNormSq, Finset.Nat.antidiagonalTuple_zero_right]

/-- The squared norm of order one is the sum of the squared `L²` norms of the function and of its
partial derivatives. -/
theorem _root_.TauCeti.IsWeakDerivFamily.sobolevNormSq_one_eq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily 1 u g)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    sobolevNormSq F 1 u =
      (∫⁻ x in F, ‖u x‖ₑ ^ 2) + ∑ i, ∫⁻ x in F, ‖g (Pi.single i 1) x‖ₑ ^ 2 := by
  classical
  have hset : Finset.Nat.antidiagonalTuple n 1 =
      Finset.univ.image fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℕ) := by
    ext α
    rw [Finset.Nat.mem_antidiagonalTuple, Finset.mem_image]
    constructor
    · intro hα
      have h0 : α ≠ 0 := by rintro rfl; simp at hα
      obtain ⟨β, i, rfl, hβ⟩ := exists_eq_add_single h0
      have hβ0 : β = 0 := funext fun j ↦
        (Finset.sum_eq_zero_iff.1 (by omega : ∑ j, β j = 0)) j (Finset.mem_univ j)
      exact ⟨i, Finset.mem_univ i, by rw [hβ0, zero_add]⟩
    · rintro ⟨i, -, rfl⟩
      simp
  have hinj : Injective fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℕ) := fun i j hij ↦ by
    by_contra hne
    simpa [Pi.single_eq_of_ne hne] using congrFun hij i
  rw [hg.sobolevNormSq_eq, derivativeFamilyNormSq_def, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton, hset,
    Finset.sum_image hinj.injOn]
  simp only [hg.zero_eq]

/-- Finite mixed Sobolev norm is equivalent to a global weak derivative family of finite norm. -/
theorem sobolevNormSq_lt_top_iff {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    sobolevNormSq F k u < ⊤ ↔
      ∃ g, IsWeakDerivFamily k u g ∧ derivativeFamilyNormSq F k g < ⊤ := by
  constructor
  · intro hn
    by_cases h : ∃ g, IsWeakDerivFamily k u g
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, hg, hg.sobolevNormSq_eq ▸ hn⟩
    · exact (not_lt_of_ge (sobolevNormSq_eq_top_of_not_exists h).ge hn).elim
  · rintro ⟨g, hg, hn⟩
    rwa [hg.sobolevNormSq_eq]

/-- Multiplying a function by a constant `a` multiplies its squared mixed Sobolev norm by
`‖a‖ₑ ^ 2`. -/
theorem sobolevNormSq_const_mul (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) :
    sobolevNormSq F k (fun x ↦ a * u x) = ‖a‖ₑ ^ 2 * sobolevNormSq F k u := by
  by_cases hu : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := hu
    rw [(hg.const_mul a).sobolevNormSq_eq, hg.sobolevNormSq_eq]
    simp only [derivativeFamilyNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_congr fun x ↦ by rw [eNorm_mul, mul_pow]
  · rw [sobolevNormSq_eq_top_of_not_exists hu]
    rcases eq_or_ne a 0 with rfl | ha
    · have h0 : (fun x ↦ (0 : ℝ) * u x) = 0 := funext fun x ↦ zero_mul (u x)
      rw [h0, isWeakDerivFamily_zero.sobolevNormSq_eq]
      simp [derivativeFamilyNormSq]
    · have hnone : ¬∃ g, IsWeakDerivFamily k (fun x ↦ a * u x) g := by
        rintro ⟨g, hg⟩
        have h := hg.const_mul a⁻¹
        simp only [inv_mul_cancel_left₀ ha] at h
        exact hu ⟨_, h⟩
      rw [sobolevNormSq_eq_top_of_not_exists hnone, ENNReal.mul_top (by simpa using ha)]

/-- The mixed Sobolev norm depends only on the almost everywhere class of the function. -/
theorem sobolevNormSq_congr_ae {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : u =ᵐ[volume] v) :
    sobolevNormSq F k u = sobolevNormSq F k v := by
  by_cases hu : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := hu
    have hv := hg.update_zero huv
    rw [hg.sobolevNormSq_eq, hv.sobolevNormSq_eq]
    exact derivativeFamilyNormSq_congr fun α hα ↦ lintegral_congr_ae
      (.fun_comp (ae_restrict_of_ae (hg.ae_eq_of_ae_eq hv huv α hα)) (‖·‖ₑ ^ 2))
  · rw [sobolevNormSq_eq_top_of_not_exists hu, sobolevNormSq_eq_top_of_not_exists]
    exact fun ⟨g, hg⟩ ↦ hu ⟨_, hg.update_zero huv.symm⟩

/-- The mixed Sobolev norm increases with the order. -/
theorem sobolevNormSq_mono (F : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {k l : ℕ} (h : l ≤ k) : sobolevNormSq F l u ≤ sobolevNormSq F k u := by
  by_cases hu : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := hu
    rw [hg.sobolevNormSq_eq, (hg.mono h).sobolevNormSq_eq, derivativeFamilyNormSq_def,
      derivativeFamilyNormSq_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  · rw [sobolevNormSq_eq_top_of_not_exists hu]
    exact le_top

/-- The mixed Sobolev norm of order `k` of a weak partial derivative is at most the mixed Sobolev
norm of order `k + 1` of the function. -/
theorem _root_.TauCeti.IsWeakDerivFamily.sobolevNormSq_single_le {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakDerivFamily (k + 1) u g) (F : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    sobolevNormSq F k (g (Pi.single i 1)) ≤ sobolevNormSq F (k + 1) u := by
  classical
  rw [(hg.shift i).sobolevNormSq_eq, hg.sobolevNormSq_eq, derivativeFamilyNormSq_def,
    derivativeFamilyNormSq_def, Finset.sum_range_succ' _ (k + 1)]
  refine le_add_right (Finset.sum_le_sum fun m _ ↦ ?_)
  -- Raising the `i`-th index embeds the multi-indices of order `m` in those of order `m + 1`.
  refine (Finset.sum_image (s := Finset.Nat.antidiagonalTuple n m) (g := (· + Pi.single i 1))
    (f := fun α ↦ ∫⁻ x in F, ‖g α x‖ₑ ^ 2) (add_left_injective _).injOn).symm.trans_le ?_
  refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun α hα ↦ ?_)
  rw [Finset.Nat.mem_antidiagonalTuple] at hα ⊢
  simp [Finset.sum_add_distrib, hα]

/-- The mixed Sobolev norm of a translate over `F` is the mixed Sobolev norm over the translate of
`F`. -/
theorem sobolevNormSq_comp_add_right (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    sobolevNormSq F k (fun x ↦ u (x + a)) = sobolevNormSq (a +ᵥ F) k u := by
  by_cases hu : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := hu
    rw [hg.sobolevNormSq_eq, (hg.comp_add_right a).sobolevNormSq_eq]
    refine derivativeFamilyNormSq_congr fun α _ ↦ ?_
    have hF : a +ᵥ F = (· + a) '' F := by
      ext x
      simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]
    rw [hF]
    exact ((measurePreserving_add_right volume a).setLIntegral_comp_emb
      (measurableEmbedding_addRight a) (fun x ↦ ‖g α x‖ₑ ^ 2) F)
  · rw [sobolevNormSq_eq_top_of_not_exists hu, sobolevNormSq_eq_top_of_not_exists]
    rintro ⟨g, hg⟩
    exact hu ⟨_, by simpa using hg.comp_add_right (-a)⟩

/-- **The mixed Sobolev norm of a periodic function does not depend on the fundamental domain**, for
a countable group of periods. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.sobolevNormSq_eq
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [Countable Λ]
    {F F' : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsAddFundamentalDomain Λ F volume) (hF' : IsAddFundamentalDomain Λ F' volume)
    (hu : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[volume] u) :
    sobolevNormSq F k u = sobolevNormSq F' k u := by
  by_cases h : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := h
    rw [hg.sobolevNormSq_eq, hg.sobolevNormSq_eq]
    exact derivativeFamilyNormSq_congr fun α hα ↦ hF.setLIntegral_eq_of_ae hF' fun a ↦
      (Λ.forall_vadd_ae_eq_iff.2 (fun b hb ↦ hg.comp_add_right_ae_eq (hu b hb) hα) a).fun_comp
        (‖·‖ₑ ^ 2)
  · rw [sobolevNormSq_eq_top_of_not_exists h, sobolevNormSq_eq_top_of_not_exists h]

/-- A weak derivative family of an almost everywhere strongly measurable function has finite norm
exactly when each of its entries through order `k` is square integrable over `F`. -/
theorem _root_.TauCeti.IsWeakDerivFamily.derivativeFamilyNormSq_lt_top_iff
    {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g)
    (hu : AEStronglyMeasurable u) :
    derivativeFamilyNormSq F k g < ⊤ ↔
      ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → MemLp (g α) 2 (volume.restrict F) := by
  have hiff (α : Fin n → ℕ) (hα : ∑ j, α j ≤ k) :
      MemLp (g α) 2 (volume.restrict F) ↔ ∫⁻ x in F, ‖g α x‖ₑ ^ 2 < ⊤ := by
    have hm := (hg.aestronglyMeasurable hu α hα).restrict (s := F)
    exact hm.memLp_two_iff_lintegral_enorm_sq_lt_top
  simp only [derivativeFamilyNormSq, ENNReal.sum_lt_top, Finset.mem_range,
    Finset.Nat.mem_antidiagonalTuple]
  exact ⟨fun h α hα ↦ (hiff α hα).2 (h _ (Nat.lt_succ_of_le hα) α rfl),
    fun h m hm α hα ↦
      have hk : ∑ j, α j ≤ k := hα.trans_le (Nat.le_of_lt_succ hm)
      (hiff α hk).1 (h α hk)⟩

/-- The sum of two almost everywhere strongly measurable functions of finite mixed Sobolev norm has
finite mixed Sobolev norm. -/
theorem sobolevNormSq_add_lt_top {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : AEStronglyMeasurable u) (hv : AEStronglyMeasurable v)
    (hun : sobolevNormSq F k u < ⊤) (hvn : sobolevNormSq F k v < ⊤) :
    sobolevNormSq F k (u + v) < ⊤ := by
  obtain ⟨g, hg, hgn⟩ := sobolevNormSq_lt_top_iff.1 hun
  obtain ⟨h, hh, hhn⟩ := sobolevNormSq_lt_top_iff.1 hvn
  rw [hg.derivativeFamilyNormSq_lt_top_iff hu] at hgn
  rw [hh.derivativeFamilyNormSq_lt_top_iff hv] at hhn
  exact sobolevNormSq_lt_top_iff.2 ⟨g + h, hg.add hh,
    ((hg.add hh).derivativeFamilyNormSq_lt_top_iff (hu.add hv)).2
      fun α hα ↦ (hgn α hα).add (hhn α hα)⟩

/-- A constant multiple of a function of finite mixed Sobolev norm has finite mixed Sobolev norm. -/
theorem sobolevNormSq_const_mul_lt_top {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : sobolevNormSq F k u < ⊤) (c : ℝ) :
    sobolevNormSq F k (fun x ↦ c * u x) < ⊤ := by
  rw [sobolevNormSq_const_mul]
  exact ENNReal.mul_lt_top (by finiteness) hu

/-- The squared mixed Sobolev norm for a finite-dimensional real vector field. -/
noncomputable def sobolevNormSqVec {N : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) : ℝ≥0∞ :=
  ∑ j, sobolevNormSq F k (fun x ↦ u x j)

/-- Unfolds `sobolevNormSqVec` into the sum of the coordinate squared mixed norms. -/
theorem sobolevNormSqVec_def {N : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) :
    sobolevNormSqVec F k u = ∑ j, sobolevNormSq F k (fun x ↦ u x j) :=
  (rfl)

/-- At order zero the vector mixed norm is the sum of the coordinate squared `L²` norms. -/
@[simp]
theorem sobolevNormSqVec_zero {N : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) :
    sobolevNormSqVec F 0 u = ∑ j, ∫⁻ x in F, ‖u x j‖ₑ ^ 2 := by
  simp [sobolevNormSqVec]

/-- A vector field has finite mixed Sobolev norm exactly when every coordinate does. -/
theorem sobolevNormSqVec_lt_top_iff {N : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} :
    sobolevNormSqVec F k u < ⊤ ↔ ∀ j, sobolevNormSq F k (fun x ↦ u x j) < ⊤ := by
  simp [sobolevNormSqVec, ENNReal.sum_lt_top]

section Membership

variable {V : Type*} [NormedAddCommGroup V] {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {ν : (EuclideanSpace ℝ (Fin n) → V) → ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → V}

variable (Λ ν u) in
/-- The field `u` is `Λ`-periodic, locally square integrable on the covering space, and has
finite value under the functional `ν`. The intended use takes `ν = sobolevNormSq F k` (or
`sobolevNormSqVec F k`) for a fundamental domain `F` of `Λ`, which expresses membership in the
mixed Sobolev space of order `k`; nothing in this definition ties `ν` to `Λ`. -/
def MemSobolev : Prop :=
  (∀ a ∈ Λ, Function.Periodic u a) ∧
    MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ν u < ⊤

/-- Unfolds `MemSobolev` into its three conditions. -/
theorem memSobolev_iff :
    MemSobolev Λ ν u ↔ (∀ a ∈ Λ, Function.Periodic u a) ∧
      MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ν u < ⊤ :=
  Iff.rfl

/-- Build mixed Sobolev membership from periodicity, local square integrability and finiteness
of `ν`. -/
theorem MemSobolev.intro (hp : ∀ a ∈ Λ, Function.Periodic u a)
    (hl : MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n)))) (hν : ν u < ⊤) :
    MemSobolev Λ ν u :=
  ⟨hp, hl, hν⟩

/-- A mixed Sobolev field is periodic under every element of `Λ`. -/
theorem MemSobolev.periodic (h : MemSobolev Λ ν u) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Λ) :
    Function.Periodic u a :=
  h.1 a ha

/-- A mixed Sobolev field is locally square integrable on the covering space. -/
theorem MemSobolev.memLpLoc (h : MemSobolev Λ ν u) :
    MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  h.2.1

/-- A mixed Sobolev field has finite value under `ν`. -/
theorem MemSobolev.lt_top (h : MemSobolev Λ ν u) : ν u < ⊤ :=
  h.2.2

/-- Mixed Sobolev membership implies almost-everywhere strong measurability on the cover,
also at order zero. -/
theorem MemSobolev.aestronglyMeasurable (h : MemSobolev Λ ν u) : AEStronglyMeasurable u volume := by
  simpa only [Measure.restrict_univ] using
    h.memLpLoc.aestronglyMeasurable_restrict isOpen_univ.isLocallyClosed

/-- A vector field is a mixed Sobolev field for `sobolevNormSqVec F k` exactly when each of its
coordinates is a mixed Sobolev function for `sobolevNormSq F k`. -/
theorem memSobolev_sobolevNormSqVec_iff {N : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} :
    MemSobolev Λ (sobolevNormSqVec F k) u ↔
      ∀ j, MemSobolev Λ (sobolevNormSq F k) fun x ↦ u x j := by
  simp only [memSobolev_iff, forall_and, memLpLoc_pi_iff, sobolevNormSqVec_lt_top_iff]
  exact and_congr_left fun _ ↦ ⟨fun h j a ha x ↦ congrFun (h a ha x) j,
    fun h a ha x ↦ funext fun j ↦ h j a ha x⟩

section Scalar

variable {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The sum of two mixed Sobolev functions is a mixed Sobolev function. -/
theorem MemSobolev.add (hu : MemSobolev Λ (sobolevNormSq F k) u)
    (hv : MemSobolev Λ (sobolevNormSq F k) v) : MemSobolev Λ (sobolevNormSq F k) (u + v) :=
  .intro (fun _ ha ↦ (hu.periodic ha).add (hv.periodic ha)) (hu.memLpLoc.add hv.memLpLoc)
    (sobolevNormSq_add_lt_top hu.aestronglyMeasurable hv.aestronglyMeasurable hu.lt_top hv.lt_top)

/-- A constant multiple of a mixed Sobolev function is a mixed Sobolev function. -/
theorem MemSobolev.const_mul (hu : MemSobolev Λ (sobolevNormSq F k) u) (c : ℝ) :
    MemSobolev Λ (sobolevNormSq F k) fun x ↦ c * u x :=
  .intro (fun _ ha ↦ (hu.periodic ha).comp (c * ·)) (hu.memLpLoc.const_smul c)
    (sobolevNormSq_const_mul_lt_top hu.lt_top c)

end Scalar

section Vector

variable {N : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
  {w w' : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}

/-- The sum of two mixed Sobolev fields is a mixed Sobolev field. -/
theorem MemSobolev.vec_add (hw : MemSobolev Λ (sobolevNormSqVec F k) w)
    (hw' : MemSobolev Λ (sobolevNormSqVec F k) w') :
    MemSobolev Λ (sobolevNormSqVec F k) (w + w') :=
  memSobolev_sobolevNormSqVec_iff.2 fun j ↦
    (memSobolev_sobolevNormSqVec_iff.1 hw j).add (memSobolev_sobolevNormSqVec_iff.1 hw' j)

/-- A constant multiple of a mixed Sobolev field is a mixed Sobolev field. -/
theorem MemSobolev.vec_const_smul (hw : MemSobolev Λ (sobolevNormSqVec F k) w) (c : ℝ) :
    MemSobolev Λ (sobolevNormSqVec F k) (c • w) :=
  memSobolev_sobolevNormSqVec_iff.2 fun j ↦ (memSobolev_sobolevNormSqVec_iff.1 hw j).const_mul c

end Vector

end Membership

section Continuity

variable {V : Type*} [NormedAddCommGroup V] {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {ν : (EuclideanSpace ℝ (Fin n) → V) → ℝ≥0∞} {I : Set ℝ} {base : V}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → V}

variable (Λ ν I base U) in
/-- Continuity in time of the field `U` on `I` with values in the mixed Sobolev space, relative to
the constant state `base`: for every `t ∈ I` the field `U t - base` satisfies
`MemSobolev Λ ν`, and `ν (U t' - U t)` tends to `0` as `t'` tends to `t` within `I`. The intended
`ν` is a squared mixed Sobolev norm such as `sobolevNormSq F k` for a fundamental domain `F`
of `Λ`. -/
def IsContinuousIn : Prop :=
  (∀ t ∈ I, MemSobolev Λ ν (fun x ↦ U (t, x) - base)) ∧
    ∀ t ∈ I, Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0)

/-- Unfolds `IsContinuousIn` into its two conditions. -/
theorem isContinuousIn_iff :
    IsContinuousIn Λ ν I base U ↔ (∀ t ∈ I, MemSobolev Λ ν (fun x ↦ U (t, x) - base)) ∧
      ∀ t ∈ I, Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0) :=
  Iff.rfl

/-- Build time continuity from Sobolev membership relative to `base` and convergence of
differences. -/
theorem IsContinuousIn.intro (hmem : ∀ t ∈ I, MemSobolev Λ ν (fun x ↦ U (t, x) - base))
    (hlim : ∀ t ∈ I, Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0)) :
    IsContinuousIn Λ ν I base U :=
  ⟨hmem, hlim⟩

/-- On `I`, a continuous field differs from the base state by a mixed Sobolev field. -/
theorem IsContinuousIn.memSobolev (h : IsContinuousIn Λ ν I base U) {t : ℝ} (ht : t ∈ I) :
    MemSobolev Λ ν (fun x ↦ U (t, x) - base) :=
  h.1 t ht

/-- On `I`, a continuous field has finite `ν`-distance from the base state. -/
theorem IsContinuousIn.lt_top (h : IsContinuousIn Λ ν I base U) {t : ℝ} (ht : t ∈ I) :
    ν (fun x ↦ U (t, x) - base) < ⊤ :=
  (h.memSobolev ht).lt_top

/-- On `I`, the `ν`-distance between nearby times tends to `0`. -/
theorem IsContinuousIn.tendsto (h : IsContinuousIn Λ ν I base U) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0) :=
  h.2 t ht

end Continuity

end TauCeti.PartiallyPeriodicSobolev
