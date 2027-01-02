/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Copula.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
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
  have hD := isCopula_pi_uniform (ι := ι)
  have := hC.isProbabilityMeasure
  have := hD.isProbabilityMeasure
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · refine Measure.ext fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hs, measure_univ, measure_univ]
  · -- A measure on functions of the single coordinate `i` is recovered from its `i`-th margin.
    have key (E : Measure (ι → ℝ)) : (E.map fun u ↦ u i).map (fun t _ ↦ t) = E := by
      have hconst : Measurable fun (t : ℝ) (_ : ι) ↦ t := by fun_prop
      have hid : (fun (t : ℝ) (_ : ι) ↦ t) ∘ (fun u : ι → ℝ ↦ u i) = id :=
        funext fun u ↦ funext fun k ↦ congrArg u (Subsingleton.elim i k)
      rw [Measure.map_map hconst (measurable_pi_apply i), hid, Measure.map_id]
    have hmargin := (hC.map_eval i).trans (hD.map_eval i).symm
    exact (key C).symm.trans ((congrArg _ hmargin).trans (key _))

variable [Finite ι] {C ν : Measure (ι → ℝ)}

/-- **Every copula is a copula of a Dirac measure**: the marginal distribution functions of
`Measure.dirac x` only take the values `0` and `1`, where all copulas agree. -/
@[simp]
theorem isCopulaOf_dirac_iff {x : ι → ℝ} : IsCopulaOf C (Measure.dirac x) ↔ IsCopula C := by
  refine ⟨IsCopulaOf.isCopula, fun hC ↦ isCopulaOf_iff.2 ⟨hC, fun y ↦ ?_⟩⟩
  have := hC.isProbabilityMeasure
  simp only [Measure.map_dirac' (measurable_pi_apply _), Probability.cdf_dirac]
  by_cases hxy : x ≤ y
  · have h : (Iic fun i ↦ if x i ≤ y i then (1 : ℝ) else 0) =ᵐ[C] univ := by
      refine Filter.eventuallyEqSet_univ.2 ?_
      filter_upwards [hC.ae_mem_Ioo] with u hu i
      simpa [hxy i] using (hu i).2.le
    rw [measureReal_congr h, probReal_univ, measureReal_def,
      Measure.dirac_apply_of_mem (mem_Iic.2 hxy), ENNReal.toReal_one]
  · obtain ⟨k, hk⟩ := not_forall.1 hxy
    have h : (Iic fun i ↦ if x i ≤ y i then (1 : ℝ) else 0) =ᵐ[C] ∅ := by
      refine Filter.eventuallyEqSet_empty.2 ?_
      filter_upwards [hC.ae_mem_Ioo] with u hu hle
      exact (hu k).1.not_ge (by simpa [hk] using hle k)
    rw [measureReal_congr h, measureReal_empty, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (by simpa using hxy),
      ENNReal.toReal_zero]

omit [Finite ι] in
/-- Replacing the `i`-th coordinate by a measurable function of the `j`-th is measurable. -/
private theorem measurable_update_comp_eval [DecidableEq ι] (i j : ι) {θ : ℝ → ℝ}
    (hθ : Measurable θ) : Measurable fun u : ι → ℝ ↦ update u i (θ (u j)) :=
  measurable_update'.comp (measurable_id.prodMk (hθ.comp (measurable_pi_apply j)))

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
  have hT := measurable_update_comp_eval i j hθ.measurable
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

omit [Finite ι] in
/-- Replacing the `i`-th coordinate by `θ (u j)` or by its reflection `c - θ (u j)` gives different
laws, when `θ (u j)` has an atomless law: otherwise `θ (u j) = c / 2` almost everywhere. -/
private theorem map_update_ne_map_update_sub [DecidableEq ι] {m : Measure (ι → ℝ)} (hm : m ≠ 0)
    {i j : ι} (hij : j ≠ i) {θ : ℝ → ℝ} {ρ : Measure ℝ} [NullSingletonClass ρ]
    (hθ : MeasurePreserving θ (m.map fun u ↦ u j) ρ) (c : ℝ) :
    m.map (fun u ↦ update u i (θ (u j))) ≠ m.map fun u ↦ update u i (c - θ (u j)) := by
  intro heq
  have hN : MeasurableSet {u : ι → ℝ | u i = θ (u j)} :=
    measurableSet_eq_fun (measurable_pi_apply i) (hθ.measurable.comp (measurable_pi_apply j))
  have hmid : ∀ᵐ u ∂m.map fun u ↦ update u i (θ (u j)), u i = θ (u j) :=
    (ae_map_iff (measurable_update_comp_eval i j hθ.measurable).aemeasurable hN).2
      (ae_of_all _ fun u ↦ by simp [update_of_ne hij])
  rw [heq, ae_map_iff
    (measurable_update_comp_eval i j (hθ.measurable.const_sub c)).aemeasurable hN] at hmid
  have hne : ∀ᵐ u ∂m, θ (u j) ≠ c / 2 :=
    ae_of_ae_map (measurable_pi_apply j).aemeasurable
      (hθ.quasiMeasurePreserving.ae (Measure.ae_ne _ _))
  have hfalse : ∀ᵐ _ ∂m, False := by
    filter_upwards [hmid, hne] with u hu hu'
    simp only [update_self, update_of_ne hij] at hu
    exact hu' (by linarith)
  exact hm (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse))

/-- **A discontinuous margin leaves the copula undetermined.** In at least two coordinates, a law
with a discontinuous marginal distribution function has two different copulas. -/
theorem exists_isCopulaOf_ne_of_not_continuous_cdf [Nontrivial ι] [IsProbabilityMeasure ν] {i : ι}
    (hi : ¬Continuous (cdf (ν.map fun y ↦ y i))) :
    ∃ C D : Measure (ι → ℝ), IsCopulaOf C ν ∧ IsCopulaOf D ν ∧ C ≠ D := by
  classical
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨C, hC⟩ := exists_isCopulaOf ν
  have := hC.isCopula.isProbabilityMeasure
  have hνi : IsProbabilityMeasure (ν.map fun y ↦ y i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  -- The distribution function jumps from `a` to `b` at some `x`, and so avoids `(a, b)`.
  obtain ⟨a, b, ha, hb, hab, hF⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧
      ∀ y, cdf (ν.map fun y ↦ y i) y ∉ Ioo a b := by
    obtain ⟨x, hx⟩ : ∃ x, (ν.map fun y ↦ y i).real {x} ≠ 0 := by
      simpa [continuous_iff_continuousAt, Measure.continuousAt_cdf_iff,
        measureReal_eq_zero_iff] using hi
    refine ⟨(ν.map fun y ↦ y i).real (Iio x), cdf (ν.map fun y ↦ y i) x, measureReal_nonneg,
      cdf_le_one _ _, ?_, fun y hy ↦ ?_⟩
    · rw [Measure.cdf_eq_measureReal_Iio_add_measureReal_singleton]
      exact lt_add_of_pos_right _ (measureReal_nonneg.lt_of_ne' hx)
    · rcases lt_or_ge y x with h | h
      · exact hy.1.not_ge ((Measure.measureReal_Iio_le_iff_forall_cdf_le _).1 le_rfl y h)
      · exact hy.2.not_ge (monotone_cdf _ h)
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
  exact (Measure.add_right_inj _ _ _).not.2 (map_update_ne_map_update_sub hm hij hθ (a + b))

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
