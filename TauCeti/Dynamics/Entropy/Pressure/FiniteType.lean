/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# Pressure and the eigenvalue of the Ruelle operator

Let `A` be a relation on a finite discrete alphabet and `φ` a continuous potential on
`sftOneSided A`. If the Ruelle operator `L` of `φ` has a strictly positive eigenfunction for the
eigenvalue `r`, then the topological pressure of `φ` for the shift is `log r`
(`TauCeti.topologicalPressure_sftShift_eq_log_of_ruelleOperator_eq_smul`). Apart from
`sftOneSided A` being nonempty, no further condition is imposed on `A` or `φ`; the eigenfunction
exists if the transition matrix of `A` is primitive and `φ` is Lipschitz
(`TauCeti.exists_isRuelleEigentriple`).

By `TauCeti.exists_mul_pow_le_ruelleOperator_pow_one`, `L^n 1` lies between constant multiples of
`r^n`, and `(L^n 1) x` is the sum of `exp (S_n φ y)` over the fibre of `σ^n` over `x`.

* Lower bound: two points of that fibre differ in one of their first `n` coordinates, so the fibre
  is a dynamical net for agreement at the coordinate `0`.
* Upper bound: two points of a net for agreement on the first `c` coordinates differ in one of
  their first `n + c` coordinates. The points of the net with the same symbol at `n + c` can
  therefore be moved into one fibre of `σ^(n + c)` by exchanging tails, which is injective on them
  and changes `S_n φ` by at most `D + n ε`, where `ε > 0` is arbitrary and `D` depends on `ε`.
-/

public section

open Dynamics Set Filter ExpGrowth
open scoped Uniformity Topology ENNReal

namespace TauCeti

variable {α : Type*} {A : α → α → Bool} {c n : ℕ}

/-- The pairs of points of a one-sided subshift of finite type that agree on the first `c`
coordinates. -/
private def sftAgree (A : α → α → Bool) (c : ℕ) : SetRel (sftOneSided A) (sftOneSided A) :=
  {p | ∀ i < c, p.1.val i = p.2.val i}

/-- Agreement on the first `c` coordinates over `n` steps of the shift is implied by agreement on
the first `n + c` coordinates. -/
private theorem mem_dynEntourage_sftAgree {x y : sftOneSided A}
    (h : ∀ i < n + c, x.val i = y.val i) :
    (x, y) ∈ dynEntourage (sftShift A) (sftAgree A c) n :=
  mem_dynEntourage.2 fun k hk i hi ↦ by
    simpa using h (k + i) (by omega)

/-- Distinct points of a net for agreement on the first `c` coordinates over `n` steps differ in one
of their first `n + c` coordinates. -/
private theorem eq_of_isDynNetIn {s : Set (sftOneSided A)}
    (hs : IsDynNetIn (sftShift A) univ (sftAgree A c) n s) {x y : sftOneSided A} (hx : x ∈ s)
    (hy : y ∈ s) (h : ∀ i < n + c, x.val i = y.val i) : x = y := by
  by_contra hne
  exact Set.disjoint_left.1 (hs.2 hx hy hne)
    (SetRel.mem_ball.2 (SetRel.mem_inv.2 (mem_dynEntourage_sftAgree h)))
    (SetRel.mem_ball.2 (SetRel.mem_inv.2 (mem_dynEntourage_sftAgree fun _ _ ↦ rfl)))

/-- The fibres of the `n`-th iterate of the shift are nets for agreement at the first
coordinate. -/
private theorem isDynNetIn_preimage (x : sftOneSided A) :
    IsDynNetIn (sftShift A) univ (sftAgree A 1) n ((sftShift A)^[n] ⁻¹' {x}) := by
  refine ⟨subset_univ _, fun y hy z hz hne ↦ Set.disjoint_left.2 fun w hyw hzw ↦ hne ?_⟩
  rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage] at hyw hzw
  refine eq_of_sftShift_iterate_eq (fun k hk ↦ ?_)
    ((mem_singleton_iff.1 hy).trans (mem_singleton_iff.1 hz).symm)
  have h1 := hyw k hk 0 one_pos
  have h2 := hzw k hk 0 one_pos
  simp only [sftShift_iterate_apply, add_zero] at h1 h2
  exact h1.trans h2.symm

section Uniformity

variable [UniformSpace α] [DiscreteUniformity α]

private theorem sftAgree_mem_uniformity (c : ℕ) : sftAgree A c ∈ 𝓤 (sftOneSided A) := by
  rw [uniformity_subtype]
  exact preimage_mem_comap (Pi.hasBasis_uniformity_of_discreteUniformity.mem_of_mem (finite_Iio c))

private theorem exists_sftAgree_subset {U : SetRel (sftOneSided A) (sftOneSided A)}
    (hU : U ∈ 𝓤 (sftOneSided A)) : ∃ c, sftAgree A c ⊆ U := by
  rw [uniformity_subtype] at hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
  obtain ⟨S, hS, hSV⟩ := Pi.hasBasis_uniformity_of_discreteUniformity.mem_iff.1 hV
  obtain ⟨c, hc⟩ := hS.bddAbove
  exact ⟨c + 1, fun p hp ↦ hVU (hSV fun i hi ↦ hp i (Nat.lt_succ_of_le (hc hi)))⟩

variable [Fintype α] {φ : C(sftOneSided A, ℝ)}

/-- Lower bound: the pressure sums at agreement on the first coordinate are at least the values of
`L^n 1`. -/
private theorem ofReal_pow_one_le_pressureNetSum (n : ℕ) (x : sftOneSided A) :
    ENNReal.ofReal ((ruelleOperator A φ ^ n) 1 x) ≤
      pressureNetSum (sftShift A) φ (sftAgree A 1) n := by
  have hnet : IsDynNetIn (sftShift A) univ (sftAgree A 1) n
      ((finite_preimage_sftShift_iterate n x).toFinset : Set (sftOneSided A)) := by
    rw [Finite.coe_toFinset]
    exact isDynNetIn_preimage x
  refine le_trans (le_of_eq ?_) hnet.sum_le_pressureNetSum
  rw [ruelleOperator_pow_apply, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by
    simpa using (Real.exp_pos _).le]
  simp

omit [Fintype α] in
/-- Two points that agree on their first `n` coordinates have Birkhoff sums over `n` steps that
differ by at most `D + n ε`, where `D` depends only on `ε`. -/
private theorem exists_birkhoffSum_sub_le [Finite α] (φ : C(sftOneSided A, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D : ℝ, ∀ (n : ℕ) (x y : sftOneSided A), (∀ k < n, x.val k = y.val k) →
      birkhoffSum (sftShift A) φ n x - birkhoffSum (sftShift A) φ n y ≤ D + n * ε := by
  -- Approximate `φ` by a Lipschitz potential `ψ`, which has bounded distortion.
  obtain ⟨ψ, hψ, hψL⟩ := Metric.dense_iff.1
    (dense_sftLipschitz (A := A) (θ := 1 / 2) (by norm_num)) φ (ε / 2) (half_pos hε)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hψ
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hψL
  refine ⟨K / (1 - 1 / 2), fun n x y hxy ↦ ?_⟩
  have hsub (z : sftOneSided A) : birkhoffSum (sftShift A) (φ - ψ) n z =
      birkhoffSum (sftShift A) φ n z - birkhoffSum (sftShift A) ψ n z := by
    simp [birkhoffSum]
  have h1 := (abs_le.1 (abs_birkhoffSum_le_nsmul (φ - ψ).norm_coe_le_norm (sftShift A) n x)).2
  have h2 := (abs_le.1 (abs_birkhoffSum_le_nsmul (φ - ψ).norm_coe_le_norm (sftShift A) n y)).1
  have h3 := (abs_le.1 (abs_birkhoffSum_sftShift_sub_le (by norm_num) hK n 0
    (by simpa using hxy))).2
  have h4 : n * ‖φ - ψ‖ ≤ n * (ε / 2) := by gcongr
  rw [hsub, nsmul_eq_mul] at h1 h2
  rw [pow_zero, mul_one] at h3
  linarith

/-- The points of a net with the same symbol at the coordinate `n + c`: moving them into one fibre
of the `(n + c)`-th iterate of the shift bounds their pressure sum by `exp (E + c ‖φ‖)` times the
supremum norm of `L^(n + c) 1`. Here `E` bounds the difference of `S_n φ` at two points that agree
on their first `n` coordinates, and `c ‖φ‖` bounds the last `c` terms of `S_(n + c) φ`. -/
private theorem sum_exp_le_of_forall_apply_eq {E : ℝ}
    (hφ : ∀ x y : sftOneSided A, (∀ k < n, x.val k = y.val k) →
      birkhoffSum (sftShift A) φ n x - birkhoffSum (sftShift A) φ n y ≤ E)
    {s : Finset (sftOneSided A)}
    (hs : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n + c, x.val i = y.val i) → x = y) (j : α)
    (hj : ∀ x ∈ s, x.val (n + c) = j) :
    ∑ x ∈ s, Real.exp (birkhoffSum (sftShift A) φ n x) ≤
      Real.exp (E + c * ‖φ‖) * ‖(ruelleOperator A φ ^ (n + c)) 1‖ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Finset.sum_empty]
    positivity
  -- Give every point of `s` the tail `z` of `x₀`.
  set z := (sftShift A)^[n + c] x₀
  have hz : z.val 0 = j := by simpa [z] using hj x₀ hx₀
  let g : sftOneSided A → sftOneSided A := fun x ↦
    if h : x.val (n + c) = z.val 0 then sftSplice (n + c) x z h else x
  have hg (x : sftOneSided A) (hx : x ∈ s) : (∀ i < n + c, (g x).val i = x.val i) ∧
      (sftShift A)^[n + c] (g x) = z := by
    have h : x.val (n + c) = z.val 0 := (hj x hx).trans hz.symm
    simp only [g, dite_eq_left h]
    exact ⟨fun i hi ↦ sftSplice_apply_of_lt h hi, sftShift_iterate_sftSplice h⟩
  have hinj : InjOn g s := fun x hx y hy hxy ↦ hs x hx y hy fun i hi ↦ by
    rw [← (hg x hx).1 i hi, ← (hg y hy).1 i hi, hxy]
  have hterm (x : sftOneSided A) (hx : x ∈ s) : Real.exp (birkhoffSum (sftShift A) φ n x) ≤
      Real.exp (E + c * ‖φ‖) *
        Real.exp (birkhoffSum (sftShift A) φ (n + c) (g x)) := by
    rw [← Real.exp_add, Real.exp_le_exp, birkhoffSum_add_right_apply]
    have h1 := hφ x (g x) fun i hi ↦ ((hg x hx).1 i (by omega)).symm
    have h2 := (abs_le.1
      (abs_birkhoffSum_le_nsmul φ.norm_coe_le_norm (sftShift A) c ((sftShift A)^[n] (g x)))).1
    rw [nsmul_eq_mul] at h2
    linarith
  calc _ ≤ ∑ x ∈ s, Real.exp (E + c * ‖φ‖) *
        Real.exp (birkhoffSum (sftShift A) φ (n + c) (g x)) := Finset.sum_le_sum hterm
    _ = Real.exp (E + c * ‖φ‖) *
        ∑ y ∈ s.image g, Real.exp (birkhoffSum (sftShift A) φ (n + c) y) := by
      rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ Real.exp (E + c * ‖φ‖) * (ruelleOperator A φ ^ (n + c)) 1 z := by
      rw [ruelleOperator_pow_apply]
      simp only [one_apply, mul_one]
      gcongr
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simpa using (hg x hx).2
    _ ≤ _ := by
      gcongr
      exact ContinuousMap.apply_le_norm _ z

/-- Upper bound: if the Birkhoff sums over `n` steps of two points that agree on their first `n`
coordinates differ by at most `E`, the pressure sums at agreement on the first `c` coordinates over
`n` steps are at most `card α * exp (E + c ‖φ‖)` times the supremum norm of `L^(n + c) 1`. -/
private theorem pressureNetSum_sftAgree_le {E : ℝ}
    (hφ : ∀ x y : sftOneSided A, (∀ k < n, x.val k = y.val k) →
      birkhoffSum (sftShift A) φ n x - birkhoffSum (sftShift A) φ n y ≤ E)
    (c : ℕ) :
    pressureNetSum (sftShift A) φ (sftAgree A c) n ≤ ENNReal.ofReal (Fintype.card α *
      (Real.exp (E + c * ‖φ‖) * ‖(ruelleOperator A φ ^ (n + c)) 1‖)) := by
  classical
  refine pressureNetSum_le_iff.2 fun s hs ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_fiberwise s fun x ↦ x.val (n + c), ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ sum_exp_le_of_forall_apply_eq hφ
    (fun x hx y hy h ↦ eq_of_isDynNetIn hs (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 h)
    j fun x hx ↦ (Finset.mem_filter.1 hx).2

/-- Upper bound for the pressure: it is at most `log s` for every `s > r`, if `L^n 1 ≤ b r^n`. -/
private theorem topologicalPressure_sftShift_le_log {b r s : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hrs : r < s) (hbd : ∀ (n : ℕ) (x : sftOneSided A), (ruelleOperator A φ ^ n) 1 x ≤ b * r ^ n) :
    topologicalPressure (sftShift A) φ ≤ ENNReal.log (ENNReal.ofReal s) := by
  obtain ⟨D, hD⟩ := exists_birkhoffSum_sub_le φ (Real.log_pos ((one_lt_div hr).2 hrs))
  rw [← expGrowthSup_pow]
  refine topologicalPressure_le_iff.2 fun U hU ↦ ?_
  obtain ⟨c, hc⟩ := exists_sftAgree_subset hU
  refine (netPressureEntourage_antitone _ _ hc).trans ?_
  rw [netPressureEntourage_def]
  set B := Fintype.card α * (Real.exp (D + c * ‖φ‖) * (b * r ^ c))
  refine expGrowthSup_le_of_eventually_le (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (Eventually.of_forall fun n ↦ (pressureNetSum_sftAgree_le (hD n) c).trans ?_)
  have hs := hr.trans hrs
  rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : ‖(ruelleOperator A φ ^ (n + c)) 1‖ ≤ b * r ^ (n + c) := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    rw [Real.norm_of_nonneg (ruelleOperator_pow_one_apply_nonneg φ _ x)]
    exact hbd _ x
  have hexp : Real.exp (D + n * Real.log (s / r) + c * ‖φ‖) =
      Real.exp (D + c * ‖φ‖) * (s ^ n / r ^ n) := by
    rw [add_right_comm, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (div_pos hs hr), div_pow]
  calc _ ≤ Fintype.card α * (Real.exp (D + n * Real.log (s / r) + c * ‖φ‖) *
        (b * r ^ (n + c))) := by gcongr
    _ = B * s ^ n := by
      rw [hexp, pow_add]
      simp only [B]
      field_simp

/-- **The pressure is the logarithm of the leading eigenvalue.** If the Ruelle operator of a
continuous potential `φ` on a nonempty one-sided subshift of finite type has a strictly positive
eigenfunction for the eigenvalue `r`, then the topological pressure of `φ` for the shift is
`log r`. -/
theorem topologicalPressure_sftShift_eq_log_of_ruelleOperator_eq_smul [Nonempty (sftOneSided A)]
    {r : ℝ} {h : C(sftOneSided A, ℝ)} (hpos : ∀ x, 0 < h x) (hh : ruelleOperator A φ h = r • h) :
    topologicalPressure (sftShift A) φ = Real.log r := by
  have hr := eigenvalue_pos_of_ruelleOperator_eq_smul hpos hh
  obtain ⟨a, b, ha, hb, hbd⟩ := exists_mul_pow_le_ruelleOperator_pow_one hpos hh
  rw [← ENNReal.log_ofReal_of_pos hr]
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun s ↦ ENNReal.log (ENNReal.ofReal s)) (𝓝[>] r)
        (𝓝 (ENNReal.log (ENNReal.ofReal r))) :=
      ((ENNReal.continuous_log.comp ENNReal.continuous_ofReal).tendsto r).mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun s hs ↦
      topologicalPressure_sftShift_le_log hb hr hs fun n x ↦ (hbd n x).2)
  · rw [← expGrowthSup_pow]
    refine le_trans ?_ (netPressureEntourage_le_topologicalPressure (sftAgree_mem_uniformity 1))
    rw [netPressureEntourage_def]
    refine expGrowthSup_of_eventually_ge (b := ENNReal.ofReal a) (by simpa using ha)
      (Eventually.of_forall fun n ↦ ?_)
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul ha.le]
    exact (ENNReal.ofReal_le_ofReal (hbd n (Classical.arbitrary _)).1).trans
      (ofReal_pow_one_le_pressureNetSum n _)

end Uniformity

end TauCeti
