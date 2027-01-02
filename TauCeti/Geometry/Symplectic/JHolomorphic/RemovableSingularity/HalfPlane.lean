/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity.Boundary
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Holomorphic

/-!
# Removal of the singularity at the end of a half-plane

Let `u` be a `C³` solution of `∂ₜu = J(u) ∂ₛu` on the part `{0 ≤ im z} ∩ {‖z‖ > R}` of the closed
upper half-plane `H = {0 ≤ im z}` outside a disc, with derivatives taken within `H`, mapping the
real axis into a subspace `L` of `V` on which the symplectic form `ω` vanishes. Suppose that `u` has
image in a compact set `K`, near which `J` is `C^ℓ`, `2 ≤ ℓ ≤ ∞`, with `J² = -1` on `K`; that `ω`
uniformly tames `J` along `u`; that `J(p)` exchanges `L` and its orthogonal complement `Lᗮ` for
`p ∈ L`; and that `u` has finite energy. Then `u` has a limit `q ∈ K ∩ L` at infinity within `H`,
and the map `w ↦ u (-w⁻¹)`, filled with `q` at `0`, is of class `C^ℓ` on the half-disc
`{0 ≤ im w} ∩ B(0, R⁻¹)`, up to the real axis and at `0` included, and solves the Cauchy–Riemann
equation there
(`TauCeti.SymplecticForm.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy`).

This is the half-plane counterpart of the removal of the singularity at the end of a plane,
`TauCeti.SymplecticForm.exists_contDiffOn_update_comp_inv_of_finite_energy`. The coordinate at
infinity is `w = -z⁻¹` rather than `z⁻¹`: the map `w ↦ -w⁻¹` is holomorphic, is its own inverse
and preserves both the closed upper half-plane (`TauCeti.im_neg_inv_nonneg`) and the real
axis, so the end at infinity of a half-plane becomes a boundary puncture at `0`. The inverted
map satisfies the hypotheses of the removal of a finite-energy boundary puncture,
`TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy`. The first two of the
following are part of `TauCeti.contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy`, which
involves no symplectic form:

* it is `C³` and solves the Cauchy–Riemann equation with derivatives within `H`, since the
  derivative of `w ↦ -w⁻¹` is multiplication by `(w ^ 2)⁻¹`, which commutes with `I`
  (`TauCeti.fderivWithin_comp_neg_inv_apply_I_eq`);
* its energy is finite: the Cauchy–Riemann equation bounds `‖du‖` by `(1 + M) ‖∂ₛu‖` with `M` a
  bound for `J` on `K`, and the change of variables `z = -w⁻¹` multiplies the area by
  `‖w‖⁻⁴`, the square of the factor `‖w‖⁻²` by which it scales derivatives
  (`TauCeti.integrableOn_norm_fderivWithin_comp_neg_inv_apply_one_sq`);
* `ω` tames `J` along it with the same constant as along `u`, since `w ↦ -w⁻¹` maps the punctured
  half-disc into the domain of `u` (`TauCeti.mapsTo_neg_inv_inter_ball_diff_singleton`).

Composing with the Cayley transform `ζ ↦ I (1 + ζ) / (1 - ζ)`, which maps the closed unit disc
minus `1` onto the closed upper half-plane, this identifies the end of a finite-energy half-plane
with a boundary point of a disc, just as the inversion identifies the end of a finite-energy plane
with a point of a sphere (`TauCeti.SymplecticForm.exists_contMDiff_onePoint_elim_of_finite_energy`):
a finite-energy solution on the whole closed upper half-plane, read on the closed unit disc through
the Cayley transform and sent at `1` to its limit at infinity, is of class `C^ℓ` on the closed disc
(`TauCeti.SymplecticForm.exists_contDiffOn_closedBall_update_of_finite_energy`). Near `1` the
Cayley transform followed by `z ↦ -z⁻¹` is `ζ ↦ I (1 - ζ) / (1 + ζ)`, which sends `1` to `0`, so
there the map is the filled end of the theorem above; away from `1` it is `u` itself, which is
`C^ℓ` up to the real axis by the removal theorem at points of the axis that are not punctures
(`TauCeti.SymplecticForm.contDiffOn_setOf_im_nonneg_inter`).

## Main results

* `TauCeti.contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy`: the inverted end of a
  finite-energy half-plane, with values in a normed space, is a finite-energy boundary puncture.

In the namespace `TauCeti.SymplecticForm`:

* `exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy`: the end at infinity of a
  finite-energy half-plane is removable, in the coordinate `w = -z⁻¹`.
* `exists_contDiffOn_closedBall_update_of_finite_energy`: a finite-energy half-plane extends to a
  `C^ℓ` map of the closed unit disc through the Cayley transform.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Section 4.5 (removal of singularities, including boundary punctures with totally real boundary
  conditions).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The inverted end of a half-plane is a finite-energy boundary puncture.** Let `u` be a `C³`
solution of `∂ₜu = J(u) ∂ₛu` on `{0 ≤ im z} ∩ {‖z‖ > R}`, with values in a real normed space and
derivatives within the closed upper half-plane, mapping the real axis into a set `L` and the whole
set into a compact set `K` on which `J` is continuous and `J² = -1`, and of finite energy. Then the
map `w ↦ u (-w⁻¹)` satisfies the same hypotheses on the punctured half-disc
`{0 ≤ im w} ∩ B(0, R⁻¹) \ {0}`: it is `C³`, solves the Cauchy–Riemann equation with derivatives
within the closed upper half-plane, maps the real axis into `L` and the punctured half-disc into
`K`, and has finite energy on the half-disc. These are the hypotheses on the curve in
`TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_flatChart`, at the puncture `0`. The
theorem `TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy` requires in
addition that a symplectic form tame `J` along `w ↦ u (-w⁻¹)`; this is not part of the conclusion
here, and follows from taming along `u` by `TauCeti.mapsTo_neg_inv_inter_ball_diff_singleton`. -/
theorem contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E} {J : E → E →L[ℝ] E} {R : ℝ}
    {K L : Set E} (hJ : ContinuousOn J K) (hK : IsCompact K)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ,
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ)) :
    ContDiffOn ℝ 3 (fun w ↦ u (-w⁻¹)) ({z | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) ∧
      (∀ w ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0}),
        fderivWithin ℝ (fun w ↦ u (-w⁻¹)) {z | 0 ≤ z.im} w I =
          J (u (-w⁻¹)) (fderivWithin ℝ (fun w ↦ u (-w⁻¹)) {z | 0 ≤ z.im} w 1)) ∧
      (∀ w ∈ ball (0 : ℂ) R⁻¹ \ {0}, w.im = 0 → u (-w⁻¹) ∈ L) ∧
      MapsTo (fun w ↦ u (-w⁻¹)) ({z | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) K ∧
      IntegrableOn (fun w ↦ ‖fderivWithin ℝ (fun w ↦ u (-w⁻¹)) {z | 0 ≤ z.im} w 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball 0 R⁻¹) := by
  have hDS := mapsTo_neg_inv_inter_ball_diff_singleton R
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ
  refine ⟨hu.comp_neg_inv_inter_ball_diff_singleton, fun w hw ↦ ?_,
    fun w hw hw0 ↦ ?_, huK.comp hDS,
    integrableOn_norm_fderivWithin_comp_neg_inv_apply_one_sq (hu.of_le (by norm_num)) hCR
      (fun z hz ↦ hM _ (huK hz)) henergy⟩
  · exact fderivWithin_comp_neg_inv_apply_I_eq hw.2.2
      ((hu.differentiableOn (by norm_num)).differentiableWithinAt_setOf_im_nonneg_neg_inv hw)
      (fun _ hz ↦ im_neg_inv_nonneg.2 hz)
      (uniqueDiffOn_setOfPred_le_im 0 w hw.1) (hCR _ (hDS hw)) (hJsq _ (huK (hDS hw)))
  · exact huL _ (hDS ⟨(hw0.symm.le : 0 ≤ w.im), hw⟩).2 (by simp [Complex.inv_im, hw0])

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u : ℂ → V} {J : V → V →L[ℝ] V} {R c : ℝ} {W K : Set V} {L : Submodule ℝ V}

open Classical in
/-- **Removal of the singularity at the end of a half-plane.** Let `J` be `C^ℓ`, `2 ≤ ℓ ≤ ∞`,
near a compact set `K` on which `J² = -1`, and let `u` be a `C³` solution of `∂ₜu = J(u) ∂ₛu` on
the part `{0 ≤ im z} ∩ {‖z‖ > R}` of the closed upper half-plane outside a disc, with derivatives
within the closed upper half-plane, mapping the real axis into a subspace `L` and the whole set
into `K`. Suppose that `ω` vanishes on `L` and uniformly tames `J` along `u`, that `J(p)` maps `L`
into `Lᗮ` and `Lᗮ` into `L` for `p ∈ L` near `K`, and that `u` has finite energy. The fixed
structure `J₀` identifies the given inner product with a symplectic metric. Then `u` has a limit
`q ∈ K ∩ L` at infinity within the closed upper half-plane, and the map `w ↦ u (-w⁻¹)`, filled with
`q` at `0`, is of class `C^ℓ` on the half-disc `{0 ≤ im w} ∩ B(0, R⁻¹)`, with image in `K`, and
solves the Cauchy–Riemann equation at every point of it, `0` included. For `R ≤ 0` the half-disc
is empty. -/
theorem exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy {ℓ : ℕ∞} (hℓ : 2 ≤ ℓ)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hc : 0 < c)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫ = 0)
    (hJLperp : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ Lᗮ, ∀ w ∈ Lᗮ, ⟪v, J p w⟫ = 0)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ,
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ) K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ)) :
    ∃ q ∈ K ∩ (L : Set V), Tendsto u (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 q) ∧
      MapsTo (Function.update (fun w ↦ u (-w⁻¹)) 0 q) ({z : ℂ | 0 ≤ z.im} ∩ ball 0 R⁻¹) K ∧
      ContDiffOn ℝ ℓ (Function.update (fun w ↦ u (-w⁻¹)) 0 q)
        ({z : ℂ | 0 ≤ z.im} ∩ ball 0 R⁻¹) ∧
      ∀ w ∈ {z : ℂ | 0 ≤ z.im} ∩ ball 0 R⁻¹,
        fderivWithin ℝ (Function.update (fun w ↦ u (-w⁻¹)) 0 q) {z | 0 ≤ z.im} w I =
          J (Function.update (fun w ↦ u (-w⁻¹)) 0 q w)
            (fderivWithin ℝ (Function.update (fun w ↦ u (-w⁻¹)) 0 q) {z | 0 ≤ z.im} w 1) := by
  -- For `R ≤ 0` the half-disc is empty, and the limit comes from the case `R = 1`.
  wlog hR : 0 < R generalizing R
  · have hS : (closedBall (0 : ℂ) 1)ᶜ ⊆ (closedBall (0 : ℂ) R)ᶜ :=
      compl_subset_compl.2 (closedBall_subset_closedBall (by linarith [not_lt.1 hR]))
    have hS' := inter_subset_inter_right {z : ℂ | 0 ≤ z.im} hS
    obtain ⟨q, hq, hlim, -⟩ := this (hu.mono hS') (fun z hz ↦ hCR z (hS' hz))
      (fun z hz ↦ huL z (hS hz)) (huK.mono_left hS') (fun z hz ↦ htame z (hS' hz))
      (henergy.mono_set hS') one_pos
    have hB : {z : ℂ | 0 ≤ z.im} ∩ ball 0 R⁻¹ = ∅ := by
      rw [ball_eq_empty.2 (inv_nonpos.2 (not_lt.1 hR)), inter_empty]
    exact ⟨q, hq, hlim, hB ▸ mapsTo_empty _ _, hB ▸ contDiffOn_empty, by simp [hB]⟩
  -- The inverted map is a finite-energy boundary puncture at `0`.
  obtain ⟨hv, hCRv, hvL, hvK, hvenergy⟩ :=
    contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy (hJ.continuousOn.mono hKW) hK
      hJsq hu hCR huL huK henergy
  obtain ⟨q, hq, hlim, hmaps, hf, hCRf⟩ :=
    ω.exists_contDiffOn_update_inter_of_finite_energy hℓ hg hc (inv_pos.2 hR) hW hJ hK hKW hJsq
      hJL hJLperp hLω (by simp) hv hCRv hvL hvK
      (fun w hw ↦ htame _ (mapsTo_neg_inv_inter_ball_diff_singleton R hw)) hvenergy
  refine ⟨q, hq, ?_, hmaps, hf, hCRf⟩
  -- `u z = v (-z⁻¹)` for `z ≠ 0`, and `z ↦ -z⁻¹` tends to `0` within the punctured half-plane.
  rw [← Metric.cobounded_eq_cocompact]
  refine (hlim.comp tendsto_neg_inv_cobounded).congr fun z ↦ ?_
  simp

open Classical in
/-- **A finite-energy half-plane extends to a disc.** Let `J` be `C^ℓ`, `2 ≤ ℓ ≤ ∞`, near a
compact set `K` on which `J² = -1`, and let `u` be a `C³` solution of `∂ₜu = J(u) ∂ₛu` on the
whole closed upper half-plane, with derivatives within it, mapping the real axis into a subspace
`L` and the half-plane into `K`, under the hypotheses of
`TauCeti.SymplecticForm.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy`. Read `u`
on the closed unit disc through the Cayley transform `ζ ↦ I (1 + ζ) / (1 - ζ)`, which maps the
closed disc with `1` removed onto the closed upper half-plane. Then there is `q ∈ K ∩ L` such that
sending `1` to `q` gives a map of class `C^ℓ` on the closed unit disc, up to its boundary circle. -/
theorem exists_contDiffOn_closedBall_update_of_finite_energy {ℓ : ℕ∞} (hℓ : 2 ≤ ℓ)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hc : 0 < c)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫ = 0)
    (hJLperp : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ Lᗮ, ∀ w ∈ Lᗮ, ⟪v, J p w⟫ = 0)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (hu : ContDiffOn ℝ 3 u {z | 0 ≤ z.im})
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im},
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z : ℂ, z.im = 0 → u z ∈ L) (huK : MapsTo u {z | 0 ≤ z.im} K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im}, ∀ v : V, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      {z | 0 ≤ z.im}) :
    ∃ q ∈ K ∩ (L : Set V), ContDiffOn ℝ ℓ
      (Function.update (fun ζ ↦ u (I * (1 + ζ) / (1 - ζ))) 1 q) (closedBall 0 1) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hreg : ContDiffOn ℝ ℓ u H := by
    rw [← inter_univ H]
    exact contDiffOn_setOf_im_nonneg_inter hℓ hg hc isOpen_univ hW hJ hK hKW hJsq hJL hJLperp hLω
      (hu.mono inter_subset_left) (fun z hz ↦ hCR z hz.1) (fun z _ hz ↦ huL z hz)
      (huK.mono_left inter_subset_left) (fun z hz ↦ htame z hz.1)
  obtain ⟨q, hq, -, -, hf, -⟩ := ω.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy
    (R := 1) hℓ hg hc hW hJ hK hKW hJsq hJL hJLperp hLω (hu.mono inter_subset_left)
    (fun z hz ↦ hCR z hz.1) (fun z _ hz ↦ huL z hz) (huK.mono_left inter_subset_left)
    (fun z hz ↦ htame z hz.1) (henergy.mono_set inter_subset_left)
  rw [inv_one] at hf
  refine ⟨q, hq, contDiffOn_of_locally_contDiffOn fun ζ hζ ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hζ
  rcases eq_or_ne ζ 1 with rfl | hζ1
  · -- Near `1` the map is the filled end of `u` read through `ζ ↦ I (1 - ζ) / (1 + ζ)`, the
    -- composite of the Cayley transform with `z ↦ -z⁻¹`.
    refine ⟨{ζ | 0 < ζ.re}, isOpen_lt continuous_const continuous_re, by simp, ?_⟩
    have hne (ζ : ℂ) (hζ : ζ ∈ closedBall 0 1 ∩ {ζ | 0 < ζ.re}) : 1 + ζ ≠ 0 :=
      ne_zero_of_re_pos (by simp; linarith [hζ.2.out])
    have hψ : ContDiffOn ℝ ℓ (fun ζ : ℂ ↦ I * (1 - ζ) / (1 + ζ))
        (closedBall 0 1 ∩ {ζ | 0 < ζ.re}) :=
      ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
        (contDiffOn_const.add contDiffOn_id) hne).restrict_scalars ℝ
    refine (hf.comp hψ fun ζ hζ ↦ I_mul_one_sub_div_one_add_mem_setOf_im_nonneg_inter_ball
      (mem_closedBall_zero_iff.1 hζ.1) hζ.2).congr fun ζ hζ ↦ ?_
    rcases eq_or_ne ζ 1 with rfl | hζ1
    · simp
    have h1 : 1 + ζ ≠ 0 := hne ζ hζ
    have h2 : (1 - ζ) ≠ 0 := sub_ne_zero.2 hζ1.symm
    have hψ0 : I * (1 - ζ) / (1 + ζ) ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero h2) h1
    rw [Function.comp_apply, Function.update_of_ne hζ1, Function.update_of_ne hψ0]
    rw [neg_inv_I_mul_one_sub_div_one_add h1 h2]
  · -- Away from `1` the map is `u` read through the Cayley transform.
    refine ⟨{1}ᶜ, isOpen_compl_singleton, hζ1, ?_⟩
    have hφ : ContDiffOn ℝ ℓ (fun ζ : ℂ ↦ I * (1 + ζ) / (1 - ζ)) (closedBall 0 1 ∩ {1}ᶜ) :=
      ((contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id)).div
        (contDiffOn_const.sub contDiffOn_id) fun ζ (hζ : ζ ∈ closedBall 0 1 ∩ {1}ᶜ) h ↦
          hζ.2 (sub_eq_zero.1 h).symm).restrict_scalars ℝ
    refine (hreg.comp hφ fun ζ hζ ↦
      bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hζ).congr fun ζ hζ ↦ ?_
    rw [Function.comp_apply, Function.update_of_ne hζ.2]

end SymplecticForm

end TauCeti
