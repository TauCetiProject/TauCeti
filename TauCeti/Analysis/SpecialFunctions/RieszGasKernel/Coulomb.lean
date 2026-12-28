/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Superharmonic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# The Coulomb gas kernel as a fundamental solution

In dimension `d`, the Coulomb exponent is `s = d - 2`. After removing the normalizing surface
area of the unit sphere, the real representative of the corresponding Riesz gas kernel is Tau
Ceti's fundamental solution of the negative Laplacian. This includes the logarithmic planar
kernel and the kernel `-|x|` on the line. The distributional identities for the kernel and for
potentials of compactly supported finite measures follow from the point-source identities and
Tonelli's theorem.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, §1.1.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- The real representative of the Coulomb gas kernel is the area of the unit sphere times the
real fundamental-solution kernel. At the pole both real representatives take the value zero. -/
theorem toReal_gasKernel_coulomb (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (gasKernel ((n : ℝ) - 2) x).toReal =
      roundSphereVolume (n - 1) * fundamentalSolutionKernel n x := by
  rcases n with _ | _ | _ | n
  · have hx : x = 0 := Subsingleton.elim _ _
    subst x
    norm_num [gasKernel_of_neg, fundamentalSolutionKernel_of_ne_two]
  · norm_num [gasKernel_of_neg, fundamentalSolutionKernel_of_ne_two, Real.rpow_one]
    rw [newtonianKernel_one]
    ring
  · norm_num only [Nat.cast_ofNat, Nat.add_sub_cancel]
    by_cases hx : x = 0
    · subst x
      simp [gasKernel_apply_zero_of_nonneg, fundamentalSolutionKernel_def]
    · rw [gasKernel_zero_apply_of_ne_zero hx, EReal.toReal_coe,
        fundamentalSolutionKernel_def, ite_eq_left rfl, roundSphereVolume_one]
      field_simp
  · norm_num only [Nat.cast_add, Nat.cast_one]
    have _hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hs : 0 < (n : ℝ) + 1 + 1 + 1 - 2 := by linarith
    by_cases hx : x = 0
    · subst x
      rw [gasKernel_apply_zero_of_nonneg hs.le]
      simp [fundamentalSolutionKernel_of_ne_two]
    · have hω := finrank_mul_volume_real_ball_eq_roundSphereVolume
        (E := EuclideanSpace ℝ (Fin (n + 3)))
      rw [finrank_euclideanSpace_fin] at hω
      norm_num only [Nat.cast_add, Nat.cast_one] at hω
      rw [gasKernel_of_ne_zero hs.ne' hx, EReal.toReal_coe,
        fundamentalSolutionKernel_of_ne_two (by omega), newtonianKernel_def, ← hω]
      have hexp : -((n : ℝ) + 1 + 1 + 1 - 2) = 2 - (↑(n + 1 + 1 + 1) : ℝ) := by
        push_cast
        ring
      rw [hexp]
      have hV : volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1))) 1) ≠ 0 :=
        (volume_real_unitBall_pos (n + 3)).ne'
      field_simp [hV, hs.ne']
      push_cast
      ring

/-- The real fundamental-solution kernel with pole `a` is a fundamental solution of `-Δ`. -/
private theorem integral_laplacian_mul_fundamentalSolutionKernel_sub (hn : n ≠ 0)
    {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (a : Eₙ) :
    ∫ x, Δ f x * fundamentalSolutionKernel n (x - a) = -f a := by
  by_cases hn2 : n = 2
  · subst n
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have h := integral_laplacian_mul_planarNewtonianKernel_sub
      (f := fun z ↦ f (e.symm z)) (hf.comp e.symm.contDiff)
      (hc.comp_homeomorph e.symm.toHomeomorph) (e a)
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding] at h
    have hlap : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Δ (fun z ↦ f (e.symm z)) (e x)) = fun x ↦ Δ f x := by
      funext x
      simpa only [Function.comp_def, e.symm_apply_apply] using congrFun
        (laplacian_comp_linearIsometryEquiv_right e.symm f) (e x)
    have hlap' (x : EuclideanSpace ℝ (Fin 2)) :
        Δ (fun z ↦ f (e.symm z)) (e x) = Δ f x := congrFun hlap x
    simp_rw [hlap'] at h
    simpa only [fundamentalSolutionKernel_two_eq e, Function.comp_apply, map_sub,
      e.symm_apply_apply] using h
  · rw [fundamentalSolutionKernel_of_ne_two hn2]
    exact integral_laplacian_mul_newtonianKernel_sub hn2 hn hf hc a

private theorem integrable_laplacian_mul_fundamentalSolutionKernel_add
    {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (a : Eₙ) :
    Integrable (fun z ↦ Δ f (z + a) * fundamentalSolutionKernel n z) := by
  have hi := LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
    (locallyIntegrable_fundamentalSolutionKernel n)
    (hf.continuous_laplacian.comp (Homeomorph.addRight a).continuous)
    (hc.laplacian.comp_homeomorph (Homeomorph.addRight a))
  simpa only [Function.comp_apply, Homeomorph.coe_addRight, smul_eq_mul, mul_comm] using hi

private theorem integral_norm_laplacian_mul_fundamentalSolutionKernel_add_le
    {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {R T C : ℝ}
    (hR : tsupport (Δ f) ⊆ closedBall (0 : Eₙ) R) {a : Eₙ} (ha : ‖a‖ ≤ T)
    (hC : ∀ x, ‖Δ f x‖ ≤ C) :
    ∫ z, ‖Δ f (z + a) * fundamentalSolutionKernel n z‖ ≤
      C * ∫ z in closedBall (0 : Eₙ) (R + T), ‖fundamentalSolutionKernel n z‖ := by
  have hz (z : Eₙ) (hz : z ∉ closedBall (0 : Eₙ) (R + T)) :
      Δ f (z + a) * fundamentalSolutionKernel n z = 0 := by
    have hza : z + a ∉ tsupport (Δ f) := by
      intro hza
      have hzle : ‖z‖ ≤ R + T := calc
        ‖z‖ = ‖(z + a) - a‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖z + a‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ R + T := add_le_add
          (by simpa only [mem_closedBall_zero_iff] using hR hza) ha
      exact hz (by simpa only [mem_closedBall_zero_iff] using hzle)
    simp [image_eq_zero_of_notMem_tsupport hza]
  have hHball : IntegrableOn (fun z ↦ ‖Δ f (z + a) * fundamentalSolutionKernel n z‖)
      (closedBall (0 : Eₙ) (R + T)) :=
    (integrable_laplacian_mul_fundamentalSolutionKernel_add hf hc a).norm.integrableOn
  have hkball : IntegrableOn (fun z ↦ C * ‖fundamentalSolutionKernel n z‖)
      (closedBall (0 : Eₙ) (R + T)) :=
    ((locallyIntegrable_fundamentalSolutionKernel n).integrableOn_isCompact
      (isCompact_closedBall (0 : Eₙ) (R + T))).norm.const_mul C
  calc
    ∫ z, ‖Δ f (z + a) * fundamentalSolutionKernel n z‖ =
        ∫ z in closedBall (0 : Eₙ) (R + T), ‖Δ f (z + a) * fundamentalSolutionKernel n z‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz' ↦ by rw [hz z hz', norm_zero]).symm
    _ ≤ ∫ z in closedBall (0 : Eₙ) (R + T), C * ‖fundamentalSolutionKernel n z‖ :=
      setIntegral_mono_on hHball hkball measurableSet_closedBall fun z _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    _ = C * ∫ z in closedBall (0 : Eₙ) (R + T), ‖fundamentalSolutionKernel n z‖ := by
      rw [integral_const_mul]

/-- The Laplacian times the translated fundamental-solution kernel is jointly integrable
against Lebesgue measure and a compactly supported finite source measure. -/
private theorem integrable_prod_laplacian_mul_fundamentalSolutionKernel_sub
    {μ : Measure Eₙ} [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (fun p : Eₙ × Eₙ ↦
      Δ f p.1 * fundamentalSolutionKernel n (p.1 - p.2)) (volume.prod μ) := by
  let k := fundamentalSolutionKernel n
  let J : Eₙ × Eₙ → ℝ := fun p ↦ Δ f p.1 * k (p.1 - p.2)
  let H : Eₙ → Eₙ → ℝ := fun z a ↦ Δ f (z + a) * k z
  obtain ⟨R, hR⟩ := hc.laplacian.isCompact.isBounded.subset_closedBall (0 : Eₙ)
  obtain ⟨T, hT⟩ := hμ.isBounded.subset_closedBall (0 : Eₙ)
  obtain ⟨C, hC⟩ := hc.laplacian.isCompact.exists_bound_of_continuousOn
    hf.continuous_laplacian.continuousOn
  let C' := max C 0
  let B := C' * ∫ z in closedBall (0 : Eₙ) (R + T), ‖k z‖
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hC' (x : Eₙ) : ‖Δ f x‖ ≤ C' := by
    by_cases hx : x ∈ tsupport (Δ f)
    · exact (hC x hx).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx, hC0]
  have hkmeas : Measurable k := by
    unfold k
    rw [funext (fundamentalSolutionKernel_def n)]
    split_ifs <;> fun_prop
  have hJm : AEStronglyMeasurable J (volume.prod μ) :=
    (hf.continuous_laplacian.measurable.comp measurable_fst).aestronglyMeasurable.mul
      (hkmeas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hHm : AEStronglyMeasurable (Function.uncurry H) (volume.prod μ) :=
    (hf.continuous_laplacian.measurable.comp
      (measurable_fst.add measurable_snd)).aestronglyMeasurable.mul
        (hkmeas.comp measurable_fst).aestronglyMeasurable
  have hH (a : Eₙ) : Integrable (fun z ↦ H z a) := by
    simpa only [H, k] using integrable_laplacian_mul_fundamentalSolutionKernel_add hf hc a
  have hnorm (a : Eₙ) (ha : a ∈ μ.support) : ∫ z, ‖H z a‖ ≤ B := by
    simpa only [H, B, k] using integral_norm_laplacian_mul_fundamentalSolutionKernel_add_le hf hc
      hR (by simpa only [mem_closedBall_zero_iff] using hT ha) hC'
  have hHm' : AEStronglyMeasurable (fun p : Eₙ × Eₙ ↦ H p.2 p.1) (μ.prod volume) :=
    hHm.prod_swap
  have ha_mem : ∀ᵐ a ∂μ, a ∈ μ.support := MeasureTheory.Measure.support_mem_ae
  have houter : Integrable (fun a ↦ ∫ z, ‖H z a‖) μ :=
    (integrable_const B).mono' hHm'.norm.integral_prod_right'
      (ha_mem.mono fun a ha ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hnorm a ha)
  have hHprod' : Integrable (fun p : Eₙ × Eₙ ↦ H p.2 p.1) (μ.prod volume) :=
    (integrable_prod_iff hHm').2 ⟨Filter.Eventually.of_forall hH, houter⟩
  have hHprod : Integrable (Function.uncurry H) (volume.prod μ) := by
    convert hHprod'.swap using 1
    ext ⟨z, a⟩
    rfl
  apply (measurePreserving_add_prod volume μ).integrable_comp hJm |>.mp
  convert hHprod using 1
  ext ⟨z, a⟩; simp [J, H]

/-- The distributional Laplacian of the real fundamental-solution potential of a compactly
supported finite measure is the negative of that measure. -/
private theorem integral_laplacian_mul_integral_fundamentalSolutionKernel_sub
    (hn : n ≠ 0) {μ : Measure Eₙ} [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, Δ f x * ∫ a, fundamentalSolutionKernel n (x - a) ∂μ = -∫ a, f a ∂μ := by
  let J : Eₙ × Eₙ → ℝ := fun p ↦ Δ f p.1 * fundamentalSolutionKernel n (p.1 - p.2)
  have hJ : Integrable J (volume.prod μ) :=
    integrable_prod_laplacian_mul_fundamentalSolutionKernel_sub hμ hf hc
  calc
    ∫ x, Δ f x * ∫ a, fundamentalSolutionKernel n (x - a) ∂μ =
        ∫ x, ∫ a, J (x, a) ∂μ := by simp only [J, integral_const_mul]
    _ = ∫ a, (∫ x, J (x, a) ∂volume) ∂μ :=
      (integral_prod J hJ).symm.trans (integral_prod_symm J hJ)
    _ = ∫ a, -f a ∂μ := by
      simp only [J]
      apply integral_congr_ae
      filter_upwards with a
      exact integral_laplacian_mul_fundamentalSolutionKernel_sub hn hf hc a
    _ = -∫ a, f a ∂μ := by rw [integral_neg]

/-- **The Coulomb gas kernel is a fundamental solution of the negative Laplacian.** For every
compactly supported `C²` test function `f` on `ℝⁿ`, pairing `Δf` with the real representative of
`g_(n-2)` gives `-|Sⁿ⁻¹| f(0)`. -/
theorem laplacian_gasKernel (hn : n ≠ 0) {f : Eₙ → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, Δ f x * (gasKernel ((n : ℝ) - 2) x).toReal =
      -roundSphereVolume (n - 1) * f 0 := by
  simp_rw [toReal_gasKernel_coulomb]
  rw [show (fun x : Eₙ ↦ Δ f x * (roundSphereVolume (n - 1) * fundamentalSolutionKernel n x)) =
      fun x ↦ roundSphereVolume (n - 1) * (Δ f x * fundamentalSolutionKernel n x) by
    funext x; ring]
  rw [integral_const_mul]
  simpa only [sub_zero, mul_neg, neg_mul] using congrArg (roundSphereVolume (n - 1) * ·)
    (integral_laplacian_mul_fundamentalSolutionKernel_sub hn hf hc 0)

/-- **The distributional Laplacian of a Coulomb gas potential.** For a compactly supported
finite measure `μ` and a compactly supported `C²` test function `f`, pairing `Δf` with the real
potential `x ↦ ∫ a, g_(n-2)(x-a).toReal dμ(a)` gives `-|Sⁿ⁻¹| ∫ f dμ`. -/
theorem laplacian_gasPotential (hn : n ≠ 0) {μ : Measure Eₙ} [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∫ x, Δ f x * ∫ a, (gasKernel ((n : ℝ) - 2) (x - a)).toReal ∂μ =
      -roundSphereVolume (n - 1) * ∫ a, f a ∂μ := by
  calc
    ∫ x, Δ f x * ∫ a, (gasKernel ((n : ℝ) - 2) (x - a)).toReal ∂μ =
        ∫ x, roundSphereVolume (n - 1) *
          (Δ f x * ∫ a, fundamentalSolutionKernel n (x - a) ∂μ) := by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [toReal_gasKernel_coulomb, integral_const_mul]
      ring
    _ = roundSphereVolume (n - 1) * ∫ x, Δ f x *
        ∫ a, fundamentalSolutionKernel n (x - a) ∂μ := by rw [integral_const_mul]
    _ = roundSphereVolume (n - 1) * (-∫ a, f a ∂μ) := congrArg _
      (integral_laplacian_mul_integral_fundamentalSolutionKernel_sub hn hμ hf hc)
    _ = -roundSphereVolume (n - 1) * ∫ a, f a ∂μ := by ring

end TauCeti
