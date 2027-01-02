/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Copula.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import TauCeti.MeasureTheory.Measure.Map.Update
import TauCeti.Probability.Copula.Sklar
import TauCeti.Probability.Distributions.Dirac

/-!
# When the copula of a law is unique

Sklar's theorem gives every law `ν` on `ι → ℝ` a copula, and only one when the marginal
distribution functions are continuous (`TauCeti.isCopulaOf_iff_eq_map_cdf`). This file proves the
converse: in at least two coordinates, a law with a discontinuous marginal distribution function
has more than one copula. In at most one coordinate there is only one copula at all.

Suppose that the `i`-th marginal distribution function jumps from `a` to `b`. It takes no value in
`(a, b)`, so Sklar's identity only sees the mass that a copula `C` gives to the slab
`{u | u i ∈ (a, b)}` together with the law of the other coordinates on it, and not how `u i`
depends on them there. In that slab, `u i` can therefore be replaced by any function `θ (u j)` of
another coordinate that is again uniformly distributed on `(a, b)`. Both `θ` and its reflection
`a + b - θ` qualify, and they give different copulas.

At the extreme, a Dirac measure has every copula as its copula.

## Main statements

* `TauCeti.isCopula_iff_eq_pi_uniform`: in at most one coordinate, the product of the uniform laws
  on `[0, 1]` is the only copula;
* `TauCeti.isCopulaOf_dirac_iff`: every copula is a copula of a Dirac measure;
* `TauCeti.exists_isCopulaOf_ne_of_not_continuous_cdf`: a law on at least two coordinates with a
  discontinuous marginal distribution function has two different copulas;
* `TauCeti.existsUnique_isCopulaOf_iff`: a law has exactly one copula if and only if there is at
  most one coordinate or all its marginal distribution functions are continuous.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf), Thm 2.2, p. 4, for uniqueness with
  continuous margins.
-/

public section

open Function MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*}

/-- In at most one coordinate, the product of the uniform laws on `[0, 1]` is the only copula: the
uniform law on `[0, 1]` for one coordinate, and the Dirac measure for none. -/
theorem isCopula_iff_eq_pi_uniform [Fintype ι] [Subsingleton ι] {C : Measure (ι → ℝ)} :
    IsCopula C ↔ C = Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) 1) := by
  refine ⟨fun hC ↦ ?_, fun h ↦ h ▸ isCopula_pi_uniform⟩
  have := hC.isProbabilityMeasure
  simpa [hC.map_eval] using
    (iIndepFun.of_subsingleton (μ := C) (f := fun i (u : ι → ℝ) ↦ u i)).map_fun_eq_pi_map
      fun i ↦ (measurable_pi_apply i).aemeasurable

variable [Finite ι] {C ν : Measure (ι → ℝ)}

/-- **Every copula is a copula of a Dirac measure**: the quantile functions of the margins
of `Measure.dirac x` are constant on `(0, 1)`, so they map every copula to `Measure.dirac x`. -/
@[simp]
theorem isCopulaOf_dirac_iff {x : ι → ℝ} : IsCopulaOf C (Measure.dirac x) ↔ IsCopula C := by
  refine ⟨IsCopulaOf.isCopula, fun hC ↦ ?_⟩
  have := hC.isProbabilityMeasure
  have hx : (fun u i ↦ (Measure.dirac (x i)).quantile (u i)) =ᵐ[C] fun _ ↦ x :=
    hC.ae_mem_Ioo.mono fun u hu ↦ funext fun i ↦ Measure.quantile_dirac _ (hu i).1 (hu i).2.le
  simpa [Measure.map_congr hx] using hC.isCopulaOf_map_quantile fun i ↦ Measure.dirac (x i)

/-- A discontinuous distribution function jumps, and so omits a nonempty open interval in
`[0, 1]`. -/
private theorem exists_forall_cdf_notMem_Ioo {μ : Measure ℝ} (h : ¬Continuous (cdf μ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ ∀ x, cdf μ x ∉ Ioo a b := by
  have hmono := monotone_cdf μ
  obtain ⟨x, hx⟩ : ∃ x, ¬ContinuousAt (cdf μ) x := by simpa [continuous_iff_continuousAt] using h
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq] at hx
  refine ⟨leftLim (cdf μ) x, cdf μ x, (cdf_nonneg μ _).trans (hmono.le_leftLim (sub_one_lt x)),
    cdf_le_one μ x, (hmono.leftLim_le le_rfl).lt_of_ne hx, fun y hy ↦ ?_⟩
  rcases lt_or_ge y x with hyx | hxy
  · exact hy.1.not_ge (hmono.le_leftLim hyx)
  · exact hy.2.not_ge (hmono hxy)

/-- **Resampling a coordinate where its margin does not see it.** Let `C` be a copula of `ν`, and
suppose that the `i`-th marginal distribution function of `ν` has no value in `(a, b)`. If on the
slab `{u | u i ∈ (a, b)}` the `i`-th coordinate is replaced by a function `θ (u j)` with the same
law on the slab, the resulting law is a copula of `ν`. -/
private theorem IsCopulaOf.restrict_compl_add_map_update [DecidableEq ι] (h : IsCopulaOf C ν)
    {i j : ι} {a b : ℝ} (hF : ∀ x, cdf (ν.map fun y ↦ y i) x ∉ Ioo a b) {θ : ℝ → ℝ}
    (hθ : MeasurePreserving θ ((C.restrict {u | u i ∈ Ioo a b}).map fun u ↦ u j)
      ((C.restrict {u | u i ∈ Ioo a b}).map fun u ↦ u i)) :
    IsCopulaOf (C.restrict {u | u i ∈ Ioo a b}ᶜ +
      (C.restrict {u | u i ∈ Ioo a b}).map fun u ↦ update u i (θ (u j))) ν := by
  set S : Set (ι → ℝ) := {u | u i ∈ Ioo a b}
  have hS : MeasurableSet S := measurable_pi_apply i measurableSet_Ioo
  have hθ_meas := hθ.measurable
  have hT : Measurable fun u : ι → ℝ ↦ update u i (θ (u j)) := by fun_prop
  have hθS : (C.restrict S).map (fun u ↦ θ (u j)) = (C.restrict S).map fun u ↦ u i := by
    rw [← hθ.map_eq, Measure.map_map hθ.measurable (measurable_pi_apply j), comp_def]
  have hmap (k : ι) : (C.restrict Sᶜ +
      (C.restrict S).map fun u ↦ update u i (θ (u j))).map (fun u ↦ u k) =
        volume.restrict (Icc 0 1) := by
    -- The replacement does not change any margin on the slab.
    have hk : ((C.restrict S).map fun u ↦ update u i (θ (u j))).map (fun u ↦ u k) =
        (C.restrict S).map fun u ↦ u k := by
      rw [Measure.map_map (measurable_pi_apply k) hT, comp_def]
      rcases eq_or_ne k i with rfl | hk
      · simp only [update_self, hθS]
      · simp only [update_of_ne hk]
    rw [Measure.map_add _ _ (measurable_pi_apply k), hk,
      ← Measure.map_add _ _ (measurable_pi_apply k), Measure.restrict_compl_add_restrict hS,
      h.isCopula.map_eval]
  refine isCopulaOf_iff.2 ⟨isCopula_iff.2 ⟨?_, hmap⟩, fun x ↦ ?_⟩
  · rw [← Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable, hmap]
    exact ⟨by simp⟩
  -- On the slab, `u i` and `θ (u j)` both lie in `(a, b)`, on the same side of `F i (x i)`.
  rw [h.measureReal_Iic, measureReal_def, measureReal_def, add_apply]
  nth_rw 1 [← Measure.restrict_compl_add_restrict (μ := C) hS]
  rw [add_apply, Measure.map_apply hT measurableSet_Iic]
  have hθ_mem : ∀ᵐ u ∂C.restrict S, θ (u j) ∈ Ioo a b := by
    refine ae_of_ae_map (hθ.measurable.comp (measurable_pi_apply j)).aemeasurable ?_
    rw [comp_def, hθS]
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioo).2
      (ae_restrict_mem hS)
  have hside {t : ℝ} (ht : t ∈ Ioo a b) :
      t ≤ cdf (ν.map fun y ↦ y i) (x i) ↔ b ≤ cdf (ν.map fun y ↦ y i) (x i) :=
    ⟨fun h ↦ not_lt.1 fun hb ↦ hF _ ⟨ht.1.trans_le h, hb⟩, ht.2.le.trans⟩
  congr 2
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hθ_mem, ae_restrict_mem hS] with u hu hiu
  rw [mem_preimage, mem_Iic, mem_Iic, update_le_iff, hside hu, ← hside hiu]
  exact ⟨fun H ↦ ⟨H i, fun k _ ↦ H k⟩, fun H k ↦ (eq_or_ne k i).elim (· ▸ H.1) (H.2 k)⟩

/-- **A discontinuous margin leaves the copula undetermined.** In at least two coordinates, a law
with a discontinuous marginal distribution function has two different copulas. -/
theorem exists_isCopulaOf_ne_of_not_continuous_cdf [Nontrivial ι] [IsProbabilityMeasure ν] {i : ι}
    (hi : ¬Continuous (cdf (ν.map fun y ↦ y i))) :
    ∃ C D : Measure (ι → ℝ), IsCopulaOf C ν ∧ IsCopulaOf D ν ∧ C ≠ D := by
  classical
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨C, hC⟩ := exists_isCopulaOf ν
  have := hC.isCopula.isProbabilityMeasure
  -- The distribution function jumps from `a` to `b` and so avoids `(a, b)`.
  obtain ⟨a, b, ha, hb, hab, hF⟩ := exists_forall_cdf_notMem_Ioo hi
  set m : Measure (ι → ℝ) := C.restrict {u | u i ∈ Ioo a b}
  have hmi : m.map (fun u ↦ u i) = volume.restrict (Ioo a b) := by
    have h := Measure.restrict_map (μ := C) (measurable_pi_apply i)
      (measurableSet_Ioo (a := a) (b := b))
    rw [hC.isCopula.map_eval, Measure.restrict_restrict_of_subset
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb))] at h
    exact h.symm
  -- On the slab the `j`-th coordinate has an atomless law, so some function `θ` of it is uniformly
  -- distributed on `(a, b)`.
  have : NullSingletonClass (m.map fun u ↦ u j) := ⟨fun t ↦ nonpos_iff_eq_zero.1 <|
    ((Measure.map_mono Measure.restrict_le_self (measurable_pi_apply j)).trans_eq
      (hC.isCopula.map_eval j) _).trans_eq (measure_singleton t)⟩
  obtain ⟨θ, hθ⟩ := (m.map fun u ↦ u j)
    |>.exists_measurePreserving_of_nullSingleton_of_measure_univ_eq (volume.restrict (Ioo a b)) (by
      rw [← hmi, Measure.map_apply (measurable_pi_apply j) .univ,
        Measure.map_apply (measurable_pi_apply i) .univ, preimage_univ, preimage_univ])
  have hm : m ≠ 0 := by
    intro h
    rw [h, Measure.map_zero, eq_comm, Measure.restrict_eq_zero, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at hmi
    linarith
  refine ⟨_, _, hC.restrict_compl_add_map_update hF (hmi ▸ hθ),
    hC.restrict_compl_add_map_update hF
      (hmi ▸ (measurePreserving_add_sub_restrict_Ioo a b).comp hθ), ?_⟩
  -- The two copulas could only agree if `θ (u j) = (a + b) / 2` almost everywhere on the slab.
  have hθ_meas := hθ.measurable
  have hdep : DependsOn (fun u : ι → ℝ ↦ θ (u j)) {i}ᶜ := fun _ _ h ↦ congrArg θ (h j hij)
  refine (Measure.add_right_inj _ _ _).not.2 fun h ↦ hm ?_
  have heq : ∀ᵐ u ∂m, θ (u j) = a + b - θ (u j) :=
    (Measure.map_update_eq_map_update_iff (by fun_prop) hdep
      (Measurable.aemeasurable (by fun_prop))).1 h
  have hne : ∀ᵐ u ∂m, θ (u j) ≠ (a + b) / 2 :=
    ae_of_ae_map (measurable_pi_apply j).aemeasurable
      (hθ.quasiMeasurePreserving.ae (Measure.ae_ne _ _))
  refine ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 ?_)
  filter_upwards [heq, hne] with u hu hu' using hu' (by linarith)

/-- **When the copula is unique.** A law on `ι → ℝ` has exactly one copula if and only if there is
at most one coordinate or all its marginal distribution functions are continuous. -/
theorem existsUnique_isCopulaOf_iff [IsProbabilityMeasure ν] :
    (∃! C, IsCopulaOf C ν) ↔
      Subsingleton ι ∨ ∀ i, Continuous (cdf (ν.map fun y ↦ y i)) := by
  constructor
  · rintro ⟨C, -, hC⟩
    by_contra! h
    obtain ⟨hι, i, hi⟩ := h
    obtain ⟨D, E, hD, hE, hne⟩ := exists_isCopulaOf_ne_of_not_continuous_cdf hi
    exact hne ((hC D hD).trans (hC E hE).symm)
  · obtain ⟨C, hC⟩ := exists_isCopulaOf ν
    refine fun h ↦ ⟨C, hC, fun D hD ↦ ?_⟩
    rcases h with hι | hF
    · have := Fintype.ofFinite ι
      rw [isCopula_iff_eq_pi_uniform.1 hC.isCopula,
        isCopula_iff_eq_pi_uniform.1 hD.isCopula]
    · rw [(isCopulaOf_iff_eq_map_cdf hF).1 hC, (isCopulaOf_iff_eq_map_cdf hF).1 hD]

/-! ### Examples -/

/-- The comonotone and the independence copula are both copulas of the Dirac measure at the origin
of the plane. -/
example :
    IsCopulaOf (comonotoneLaw fun _ ↦ volume.restrict (Icc (0 : ℝ) 1))
        (Measure.dirac (0 : Fin 2 → ℝ)) ∧
      IsCopulaOf (Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) 1))
        (Measure.dirac (0 : Fin 2 → ℝ)) :=
  ⟨isCopulaOf_dirac_iff.2 isCopula_comonotoneLaw_uniform,
    isCopulaOf_dirac_iff.2 isCopula_pi_uniform⟩

/-- The Dirac measure at the origin of the plane does not have exactly one copula. -/
example : ¬∃! C, IsCopulaOf C (Measure.dirac (0 : Fin 2 → ℝ)) := by
  rw [existsUnique_isCopulaOf_iff, not_or, not_forall]
  refine ⟨not_subsingleton _, 0, fun h ↦ ?_⟩
  simpa [Measure.map_dirac' (measurable_pi_apply 0), Measure.continuousAt_cdf_iff] using
    h.continuousAt (x := 0)

end TauCeti
