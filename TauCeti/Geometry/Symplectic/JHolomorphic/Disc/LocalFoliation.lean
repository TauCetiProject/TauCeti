/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Pencil
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Prod
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.FamilyChart
import TauCeti.MeasureTheory.Measure.Hausdorff.LocalInverse

/-!
# Charts foliated by pseudoholomorphic discs, one of them meeting a set of finite area countably

Let `E` be a finite-dimensional real normed space of dimension at least `4`, such as a chart of an
almost complex four-manifold, let `J : E → (E →L[ℝ] E)` be an almost complex structure of class `C³`
near a point `p`, and let `Z ⊆ E` have finite two-dimensional Hausdorff measure near `p`. This file
constructs a `C¹` chart `e (w, z)` at `p = e (0, 0)`, with `w` in a real normed space `N` of
dimension `dim E - 2` and `z ∈ ℂ`, all of whose slices `z ↦ e (w, z)` are `J`-holomorphic, and whose
slice through `p` meets `Z` in countably many points
(`TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable`). It is the coordinate
form of the foliation by `J`-holomorphic discs in which Taubes reads a pseudoholomorphic curve off
its intersections with the leaves.

A real-linear frame `ℂⁿ → E` carrying `i` to `J(p)`
(`TauCeti.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg`) reduces to a complex
inner product space `F` with `J` standard at `p = 0`. There:

* **Discs with varying centre.** The frame `A(x) = (1 - J(x) i) / 2` of `F` satisfies
  `A(x) i = J(x) A(x)` and `A(0) = 1`. The structure read in the affine coordinates
  `y ↦ x + A(x) y` is standard at `y = 0`, for every centre `x` near `0`. So
  `exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_mul_add` applies to this
  family of structures, and carrying its discs back by these coordinates gives `J`-holomorphic discs
  `V_{x, ξ}` with `V_{x, ξ}(0) = x`, jointly `C¹` in the centre, the first jet and the point.
* **The central disc.** The discs `V_{0, ξ}` are close to the complex lines `z ↦ z ξ`
  (`TauCeti.IsNearLinearDiscFamily`), so one of them with `ξ ≠ 0` meets `Z` in countably many
  points (`TauCeti.IsNearLinearDiscFamily.exists_ne_zero_forall_norm_le_of_mem`).
* **The chart.** For a real-linear `ι : N → F` onto a complement of `ℂ ξ`, the map
  `(w, z) ↦ V_{ι w, ξ}(z)` has derivative `(w, z) ↦ ι w + z ξ` at the origin, and the inverse
  function theorem makes it a chart.

## Main results

* `TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable`: a chart at `p` with
  `J`-holomorphic slices, the one through `p` meeting `Z` countably often.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public section

noncomputable section

open Complex Metric Set Filter MeasureTheory Module Function
open scoped ENNReal Topology ContDiff

namespace TauCeti

section Frame

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The frame `A(x) = (1 - J(x) i) / 2`, which intertwines multiplication by `i` with `J(x)` when
`J(x)² = -1` and is the identity where `J(x)` is multiplication by `i`. -/
private def frame (J : F → F →L[ℝ] F) (x : F) : F →L[ℝ] F :=
  (2⁻¹ : ℝ) • (1 - J x * (I • (1 : F →L[ℝ] F)))

private theorem frame_apply (J : F → F →L[ℝ] F) (x v : F) :
    frame J x v = (2⁻¹ : ℝ) • (v - J x (I • v)) := by
  simp [frame]

private theorem frame_apply_I_smul {J : F → F →L[ℝ] F} {x : F} (hx : ∀ v, J x (J x v) = -v)
    (v : F) : frame J x (I • v) = J x (frame J x v) := by
  simp only [frame_apply, map_smul, map_sub, hx, smul_smul, I_mul_I, neg_one_smul, map_neg]
  congr 1
  abel

private theorem frame_eq_one {J : F → F →L[ℝ] F} {x : F} (hx : ∀ v, J x v = I • v) :
    frame J x = 1 := by
  ext v
  rw [frame_apply, hx, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ v,
    inv_smul_smul₀ two_ne_zero]
  simp

private theorem contDiffAt_frame {J : F → F →L[ℝ] F} {n : ℕ∞ω} {x : F} (hJ : ContDiffAt ℝ n J x) :
    ContDiffAt ℝ n (frame J) x := by
  unfold frame
  exact (contDiffAt_const.sub (hJ.mul contDiffAt_const)).const_smul (2⁻¹ : ℝ)

/-- The structure `J` read at the point `x`, in the frame `A(x)` centred there. -/
private def centredStructure (J : F → F →L[ℝ] F) (x y : F) : F →L[ℝ] F :=
  Ring.inverse (frame J x) * (J (x + frame J x y) * frame J x)

variable {J : F → F →L[ℝ] F}

private theorem frame_centredStructure {x : F} (hx : IsUnit (frame J x)) (y v : F) :
    frame J x (centredStructure J x y v) = J (x + frame J x y) (frame J x v) := by
  have h : frame J x * centredStructure J x y = J (x + frame J x y) * frame J x := by
    rw [centredStructure, Ring.mul_inverse_cancel_left _ _ hx]
  exact congr($h v)

private theorem injective_frame {x : F} (hx : IsUnit (frame J x)) : Injective (frame J x) := by
  obtain ⟨A, hA⟩ := hx
  refine LeftInverse.injective (g := (↑A⁻¹ : F →L[ℝ] F)) fun v ↦ ?_
  simpa [hA] using congr($(A.inv_mul) v)

variable [CompleteSpace F]

private theorem eventually_isUnit_frame (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v) :
    ∀ᶠ x in 𝓝 (0 : F), IsUnit (frame J x) := by
  have h : IsUnit (frame J 0) := frame_eq_one hJ0 ▸ isUnit_one
  exact (contDiffAt_frame hJ).continuousAt.eventually (Units.isOpen.mem_nhds h)

private theorem contDiffAt_centredStructure (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) : ContDiffAt ℝ 3 (uncurry (centredStructure J)) (0, 0) := by
  have hA : ContDiffAt ℝ 3 (fun q : F × F ↦ frame J q.1) (0, 0) :=
    ContDiffAt.comp (g := frame J) ((0 : F), (0 : F)) (contDiffAt_frame hJ) contDiffAt_fst
  have hinv : ContDiffAt ℝ 3 (fun q : F × F ↦ Ring.inverse (frame J q.1)) (0, 0) := by
    refine ContDiffAt.comp (g := Ring.inverse) ((0 : F), (0 : F)) ?_ hA
    have h : ContDiffAt ℝ 3 Ring.inverse ((1 : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) :=
      contDiffAt_ringInverse ℝ 1
    rwa [Units.val_one, ← frame_eq_one hJ0] at h
  refine hinv.mul (ContDiffAt.mul ?_ hA)
  refine ContDiffAt.comp ((0 : F), (0 : F)) (by simpa using hJ) ?_
  exact contDiffAt_fst.add (hA.clm_apply contDiffAt_snd)

/-- The structures read in the frames `A(x)`, for `x` near `0`, are standard at the centre. -/
private theorem eventually_centredStructure_zero_apply (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) :
    ∀ᶠ x in 𝓝 (0 : F), ∀ v, centredStructure J x 0 v = I • v := by
  filter_upwards [eventually_isUnit_frame hJ hJ0, hJJ] with x hx hJx v
  exact injective_frame hx (by
    rw [frame_centredStructure hx, map_zero, add_zero, frame_apply_I_smul hJx])

/-- The structures read in the frames `A(x)`, for `x` near `0`, square to `-1` near the centre. -/
private theorem eventually_centredStructure_centredStructure_apply (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) :
    ∀ᶠ q in 𝓝 ((0 : F), (0 : F)), ∀ v,
      centredStructure J q.1 q.2 (centredStructure J q.1 q.2 v) = -v := by
  have hc : ContinuousAt (fun q : F × F ↦ q.1 + frame J q.1 q.2) (0, 0) :=
    (contDiffAt_fst.add ((ContDiffAt.comp (g := frame J) ((0 : F), (0 : F))
      (contDiffAt_frame hJ) contDiffAt_fst).clm_apply contDiffAt_snd)).continuousAt
  filter_upwards [continuousAt_fst.eventually (eventually_isUnit_frame hJ hJ0),
    hc.eventually (by simpa using hJJ)] with q hq hJq v
  exact injective_frame hq (by
    rw [frame_centredStructure hq, frame_centredStructure hq, hJq, map_neg])

end Frame

section Family

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- **The `J`-holomorphic discs with varying centre and first jet.** For a `C³` almost complex
structure `J` near `0`, standard at `0`, there are maps `V x ξ` on a common disc of radius `ε`, for
`‖x‖ < δ` and `‖ξ‖ ≤ 1`, solving `∂ₛu + J(u) ∂ₜu = 0` with `V x ξ 0 = x`, jointly `C¹` in
`(x, ξ, z)` for `‖ξ‖ < 1`. Those through `0` have first jet `ξ` and are within `κ` of the complex
lines `z ↦ z ξ`. -/
private theorem exists_pos_exists_disc_family {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∃ ε > 0, ∃ V : F → F → ℂ → F,
      (∀ ξ : F, ‖ξ‖ ≤ 1 → fderiv ℝ (V 0 ξ) 0 1 = ξ) ∧ IsNearLinearDiscFamily (V 0) ε κ ∧
      (∀ x ∈ ball (0 : F) δ, ∀ ξ : F, ‖ξ‖ ≤ 1 → V x ξ 0 = x ∧ ∀ z ∈ ball (0 : ℂ) ε,
        fderiv ℝ (V x ξ) z 1 + J (V x ξ z) (fderiv ℝ (V x ξ) z I) = 0) ∧
      ContDiffOn ℝ 1 (fun q : (F × F) × ℂ ↦ V q.1.1 q.1.2 q.2)
        ((ball 0 δ ×ˢ ball 0 1) ×ˢ ball 0 ε) := by
  have := FiniteDimensional.completeSpace ℂ F
  have hF : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hA0 : frame J 0 = 1 := frame_eq_one hJ0
  have hunit := eventually_isUnit_frame hJ hJ0
  obtain ⟨δ₀, hδ₀, ε, hε, -, -, u, hu, -, -, hjet, hsmooth⟩ :=
    exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_mul_add (n := 1)
      ((contDiffAt_centredStructure hJ hJ0).of_le (by norm_num))
      (eventually_centredStructure_zero_apply hJ hJ0 hJJ)
      (eventually_centredStructure_centredStructure_apply hJ hJ0 hJJ) hκ
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hunit.and (hJ.eventually (by simp)))
  have h0 : (0 : F) ∈ closedBall 0 δ₀ := mem_closedBall_self hδ₀.le
  have hV0 (ξ : F) : (fun z ↦ (0 : F) + frame J 0 (u 0 ξ z)) = u 0 ξ := by
    ext z
    simp [hA0]
  have hsub₀ : ball (0 : F) (min δ₀ δ₁) ⊆ ball 0 δ₀ := ball_subset_ball (min_le_left _ _)
  have hsub₁ : ball (0 : F) (min δ₀ δ₁) ⊆ ball 0 δ₁ := ball_subset_ball (min_le_right _ _)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ε, hε, fun x ξ z ↦ x + frame J x (u x ξ z), ?_, ?_,
    fun x hx ξ hξ ↦ ⟨?_, fun z hz ↦ ?_⟩, ?_⟩
  · simp only [hV0]
    exact fun ξ hξ ↦ (hu 0 h0 ξ hξ).2.2.1
  · beta_reduce
    rw [show (fun ξ z ↦ (0 : F) + frame J 0 (u 0 ξ z)) = u 0 from funext hV0]
    exact ⟨fun ξ hξ ↦ (hu 0 h0 ξ hξ).1.differentiableOn one_ne_zero,
      fun ξ hξ ↦ (hu 0 h0 ξ hξ).2.1, fun ξ hξ ↦ (hu 0 h0 ξ hξ).2.2.2.2, hjet 0 h0⟩
  · simp [(hu x (ball_subset_closedBall (hsub₀ hx)) ξ hξ).2.1]
  · -- `A(x)` carries the Cauchy–Riemann equation of the centred structure to that of `J`.
    obtain ⟨hC, -, -, hCR, -⟩ := hu x (ball_subset_closedBall (hsub₀ hx)) ξ hξ
    have hd : DifferentiableAt ℝ (u x ξ) z :=
      (hC.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hfd : fderiv ℝ (fun z ↦ x + frame J x (u x ξ z)) z = frame J x ∘L fderiv ℝ (u x ξ) z :=
      (((frame J x).hasFDerivAt.comp z hd.hasFDerivAt).const_add x).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← frame_centredStructure (hball x (hsub₁ hx)).1, ← map_add, hCR z hz, map_zero]
  · have hfst : ContDiffOn ℝ 1 (fun q : (F × F) × ℂ ↦ q.1.1)
        ((ball 0 (min δ₀ δ₁) ×ˢ ball 0 1) ×ˢ ball 0 ε) := by fun_prop
    have hA : ContDiffOn ℝ 1 (frame J) (ball 0 δ₁) := fun x hx ↦
      ((contDiffAt_frame (hball x hx).2).of_le (by norm_num)).contDiffWithinAt
    exact hfst.add ((hA.comp hfst fun q hq ↦ hsub₁ hq.1.1).clm_apply
      ((hsmooth one_ne_zero hF).2.mono
        (prod_mono (prod_mono hsub₀ subset_rfl) subset_rfl)))

end Family

section Chart

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- A real space of dimension two less than that of `F` embeds as a complement of the complex line
spanned by `ξ ≠ 0`: the map `(w, z) ↦ ι w + z ξ` is bijective. -/
private theorem exists_bijective_coprod_smulRight {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] (hN : finrank ℝ N + 2 = finrank ℝ F) {ξ : F}
    (hξ : ξ ≠ 0) : ∃ ι : N →L[ℝ] F,
      Bijective (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ)) := by
  have hF : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  set L : ℂ →ₗ[ℝ] F := ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ).toLinearMap
  have hL : Injective L := fun z z' h ↦ smul_left_injective ℂ hξ (by simpa [L] using h)
  obtain ⟨C, hC⟩ := (LinearMap.range L).exists_isCompl
  have hrank : finrank ℝ N = finrank ℝ C := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl hC
    have h₂ := LinearMap.finrank_range_of_inj hL
    rw [Complex.finrank_real_complex] at h₂
    omega
  let f := LinearEquiv.ofFinrankEq N C hrank
  refine ⟨LinearMap.toContinuousLinearMap (C.subtype ∘ₗ (f : N →ₗ[ℝ] C)), ?_⟩
  have hinj : Injective ((LinearMap.toContinuousLinearMap (C.subtype ∘ₗ (f : N →ₗ[ℝ] C))).coprod
      ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨w, z⟩ h ↦ ?_
    have h' : (f w : F) + L z = 0 := by simpa [L] using h
    have hz : L z = 0 := by
      refine Submodule.disjoint_def.1 hC.disjoint _ ⟨z, rfl⟩ ?_
      rw [eq_neg_of_add_eq_zero_right h']
      exact C.neg_mem (f w).property
    rw [hz, add_zero, ZeroMemClass.coe_eq_zero, map_eq_zero_iff f f.injective] at h'
    exact Prod.ext h' (hL (hz.trans (map_zero L).symm))
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((ContinuousLinearMap.coprod _ _ : N × ℂ →L[ℝ] F) : N × ℂ →ₗ[ℝ] F))
    (by rw [finrank_prod, Complex.finrank_real_complex, hN])).1 hinj

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [MeasurableSpace F] [BorelSpace F]

/-- `TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable` in a complex inner
product space `F`, at a point where the structure is multiplication by `i`. -/
private theorem exists_openPartialHomeomorph_slice_and_countable (hF : 2 ≤ finrank ℂ F)
    (hN : finrank ℝ N + 2 = finrank ℝ F) {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {Z : Set F} {r : ℝ}
    (hr : 0 < r) (hZ : μH[2] (Z ∩ ball 0 r) ≠ ⊤) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) F, 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ q ∈ e.source, fderiv ℝ (fun z ↦ e (q.1, z)) q.2 1 +
        J (e q) (fderiv ℝ (fun z ↦ e (q.1, z)) q.2 I) = 0) ∧
      {z | (0, z) ∈ e.source ∧ e (0, z) ∈ Z}.Countable := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  obtain ⟨δ, hδ, ε₀, hε₀, V, hV1, hfam, hV, hVC⟩ :=
    exists_pos_exists_disc_family hJ hJ0 hJJ (κ := 16⁻¹) (by norm_num)
  obtain ⟨ε, hεε₀, -, ξ, hξ, hξ0, hcount, ρ₁, ρ₂, hρ₁, hρ₁₂, hρ₂, -⟩ :=
    hfam.exists_ne_zero_forall_norm_le_of_mem hF hε₀ hr hZ
  have hε : 0 < ε := by linarith
  have hεsub : ball (0 : ℂ) ε ⊆ ball 0 ε₀ := ball_subset_ball hεε₀
  obtain ⟨ι, hι⟩ := exists_bijective_coprod_smulRight hN hξ0
  -- The discs with first jet `ξ` centred at the points `ι w` of a complement of `ℂ ξ`.
  set g : N × ℂ → F := fun q ↦ V (ι q.1) ξ q.2
  set S : Set (N × ℂ) := (ι ⁻¹' ball 0 δ) ×ˢ ball 0 ε
  have hS : IsOpen S := (isOpen_ball.preimage ι.continuous).prod isOpen_ball
  have h0S : (0 : N × ℂ) ∈ S := ⟨by simpa using hδ, mem_ball_self hε⟩
  have hg : ContDiffOn ℝ 1 g S := hVC.comp (t := (ball 0 δ ×ˢ ball 0 1) ×ˢ ball 0 ε₀)
    (f := fun q : N × ℂ ↦ ((ι q.1, ξ), q.2)) (by fun_prop)
    fun q hq ↦ ⟨⟨hq.1, mem_ball_zero_iff.2 hξ⟩, hεsub hq.2⟩
  have hg0 (w : N) (hw : ι w ∈ ball 0 δ) : g (w, 0) = ι w := (hV _ hw ξ hξ.le).1
  -- At the origin the discs have derivative `z ↦ z ξ` and the centres move along `ι`.
  have hDι : fderiv ℝ (fun w ↦ g (w, 0)) 0 = ι :=
    ((ι.hasFDerivAt (x := 0)).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_ball.preimage ι.continuous).mem_nhds h0S.1] with w hw
      using hg0 w hw)).fderiv
  have hW : HasFDerivAt (fun z ↦ g (0, z)) ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ) 0 := by
    have hgV : (fun z ↦ g (0, z)) = V 0 ξ := by simp [g]
    have hd : DifferentiableAt ℝ (V 0 ξ) 0 :=
      (hfam.differentiableOn ξ hξ.le).differentiableAt (ball_mem_nhds 0 hε₀)
    rw [hgV]
    have hCR := (hV 0 (mem_ball_self hδ) ξ hξ.le).2 0 (mem_ball_self hε₀)
    rw [hfam.apply_zero ξ hξ.le, hJ0] at hCR
    simpa only [hV1 ξ hξ.le] using hasFDerivAt_smulRight_of_cauchyRiemann hd hCR
  obtain ⟨e, he, h0e, heS, heC, heC'⟩ := hg.exists_openPartialHomeomorph_of_bijective_coprod hS h0S
    le_rfl hW (by simpa only [Prod.snd_zero, Prod.fst_zero, hDι] using hι)
  refine ⟨e, h0e, ?_, heC, heC', fun q hq ↦ ?_, hcount.mono fun z hz ↦ mem_inter (heS hz.1).2 ?_⟩
  · rw [he]
    simpa [← Prod.mk_zero_zero] using hg0 0 h0S.1
  · rw [he]
    exact (hV _ (heS hq).1 ξ hξ.le).2 _ (hεsub (heS hq).2)
  · simpa [he, g] using hz.2

/-- **A chart foliated by `J`-holomorphic discs, one of them meeting `Z` countably often.** Let `E`
be a finite-dimensional real normed space of dimension at least `4`, and `N` one of dimension
`dim E - 2`. Let `J : E → (E →L[ℝ] E)` be of class `C³` near `p` with `J(x)² = -1` near `p`, and let
`Z ⊆ E` have finite two-dimensional Hausdorff measure in a ball about `p`. Then there is a `C¹`
chart `e` with `C¹` inverse from a neighbourhood of `0` in `N × ℂ` onto a neighbourhood of
`p = e 0`, all of whose slices `z ↦ e (w, z)` solve the Cauchy–Riemann equation
`∂ₛu + J(u) ∂ₜu = 0`, and whose slice through `p` meets `Z` in countably many points. -/
theorem exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hE : 4 ≤ finrank ℝ E) (hN : finrank ℝ N + 2 = finrank ℝ E)
    {J : E → E →L[ℝ] E} {p : E} (hJ : ContDiffAt ℝ 3 J p)
    (hJJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v) {Z : Set E} {r : ℝ} (hr : 0 < r)
    (hZ : μH[2] (Z ∩ ball p r) ≠ ⊤) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) E, 0 ∈ e.source ∧ e 0 = p ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ q ∈ e.source, fderiv ℝ (fun z ↦ e (q.1, z)) q.2 1 +
        J (e q) (fderiv ℝ (fun z ↦ e (q.1, z)) q.2 I) = 0) ∧
      {z | (0, z) ∈ e.source ∧ e (0, z) ∈ Z}.Countable := by
  -- A complex frame `Φ : ℂⁿ → E` with `J(p) Φ = Φ i`, and `J` read through `A x = p + Φ x`.
  obtain ⟨n, Φ, J', hΦJ, hJ', hJ'0, htr⟩ :=
    exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg hJ hJJ.self_of_nhds
  set F := EuclideanSpace ℂ (Fin n)
  have hEF : finrank ℝ F = finrank ℝ E := Φ.toLinearEquiv.finrank_eq
  have hF : 2 ≤ finrank ℂ F := by
    rw [finrank_real_of_complex] at hEF
    omega
  set A : F ≃ₜ E := Φ.toHomeomorph.trans (Homeomorph.addLeft p)
  have hA (x : F) : A x = p + Φ x := rfl
  have hA' (x : E) : A.symm x = Φ.symm (x - p) := by
    rw [Homeomorph.symm_apply_eq, hA]
    simp
  have hA0 : A 0 = p := by simp [hA]
  have hJJ' : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J' x (J' x v) = -v := by
    filter_upwards [(A.continuous.tendsto' 0 p hA0).eventually hJJ] with x hx v
    exact Φ.injective (by rw [hΦJ, hΦJ, ← hA, hx, map_neg])
  -- The preimage of `Z` has finite measure near `0`.
  have hlip : LipschitzWith ‖(Φ.symm : E →L[ℝ] F)‖₊ fun w ↦ Φ.symm (w - p) :=
    ((Φ.symm : E →L[ℝ] F).lipschitzWith.comp
      (LipschitzWith.id.sub (LipschitzWith.const p))).weaken (by simp)
  have hball : ball p r ∈ 𝓝 (A 0) := hA0 ▸ ball_mem_nhds p hr
  obtain ⟨U, hU, hZU⟩ :=
    (hlip.lipschitzOnWith (s := ball p r)).exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top
      hball A.continuous.continuousAt (.of_forall fun x ↦ by simp [hA])
      zero_le_two hZ
  obtain ⟨r', hr', hr'U⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨e, h0, he0, heC, heC', hCR, hcount⟩ := exists_openPartialHomeomorph_slice_and_countable
    hF (hN.trans hEF.symm) hJ' hJ'0 hJJ' hr'
    (ne_top_of_le_ne_top hZU (measure_mono (inter_subset_inter_right _ hr'U)))
  refine ⟨e.transHomeomorph A, h0, by simp [he0, hA0],
    (contDiffOn_const (c := p)).add (Φ.contDiff.comp_contDiffOn heC), ?_,
    fun q hq ↦ (htr (fun z ↦ e (q.1, z)) q.2).2 (hCR q hq), hcount⟩
  refine (heC'.comp (t := e.target) (Φ.symm.contDiff.comp
    (contDiff_id.sub (contDiff_const (c := p)))).contDiffOn fun x hx ↦ ?_).congr fun x _ ↦ ?_
  · simpa [hA'] using hx
  · simp [hA']

end Chart

end TauCeti
