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
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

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
`TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy`
(`TauCeti.SymplecticForm.contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy_inter`):

* it is `C³` and solves the Cauchy–Riemann equation with derivatives within `H`, since the
  derivative of `w ↦ -w⁻¹` is multiplication by `(w ^ 2)⁻¹`, which commutes with `I`
  (`TauCeti.fderivWithin_comp_neg_inv_apply_I_eq`);
* its energy is finite: the Cauchy–Riemann equation bounds `‖du‖` by `(1 + M) ‖∂ₛu‖` with `M` a
  bound for `J` on `K`, and the change of variables `z = -w⁻¹` multiplies the area by
  `‖w‖⁻⁴`, the square of the factor `‖w‖⁻²` by which it scales derivatives
  (`TauCeti.integrableOn_norm_fderivWithin_comp_neg_inv_apply_one_sq`).

Composing with the Cayley transform `ζ ↦ I (1 + ζ) / (1 - ζ)`, which maps the closed unit disc
minus `1` onto the closed upper half-plane, this identifies the end of a finite-energy half-plane
with a boundary point of a disc, just as the inversion identifies the end of a finite-energy plane
with a point of a sphere (`TauCeti.SymplecticForm.exists_contMDiff_onePoint_elim_of_finite_energy`):
a finite-energy solution on the whole closed upper half-plane, read on the closed unit disc through
the Cayley transform and sent at `1` to its limit at infinity, is of class `C^ℓ` on the closed disc
(`TauCeti.SymplecticForm.exists_contDiffOn_closedBall_update_of_finite_energy`). Near `1` the
Cayley transform followed by `z ↦ -z⁻¹` is `ζ ↦ I (1 - ζ) / (1 + ζ)`, which sends `1` to `0`, so
there the map is the filled end of the theorem above; away from `1` it is `u` itself, which is
`C^ℓ` up to the real axis by the removal theorem at points of the axis that are not punctures.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy_inter`: the inverted end of a
  finite-energy half-plane is a finite-energy boundary puncture.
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

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u : ℂ → V} {J : V → V →L[ℝ] V} {R c : ℝ} {W K : Set V} {L : Submodule ℝ V}

omit [FiniteDimensional ℝ V] in
/-- **The inverted end of a half-plane is a finite-energy boundary puncture.** Let `u` be a `C³`
solution of `∂ₜu = J(u) ∂ₛu` on `{0 ≤ im z} ∩ {‖z‖ > R}`, with derivatives within the closed
upper half-plane, mapping the real axis into `L` and the whole set into a compact set `K` on which
`J` is continuous and `J² = -1`, tamed by `ω` with constant `c`, and of finite energy. Then the
map `w ↦ u (-w⁻¹)` satisfies the same hypotheses on the punctured half-disc
`{0 ≤ im w} ∩ B(0, R⁻¹) \ {0}`: it is `C³`, solves the Cauchy–Riemann equation with derivatives
within the closed upper half-plane, maps the real axis into `L` and the punctured half-disc into
`K`, is tamed by `ω` with the same constant, and has finite energy on the half-disc. These are the
hypotheses of `TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy` at the
puncture `0`. -/
theorem contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy_inter
    (hJ : ContinuousOn J K) (hK : IsCompact K) (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ,
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ) K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ)) :
    ContDiffOn ℝ 3 (fun w ↦ u (-w⁻¹)) ({z | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) ∧
      (∀ w ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0}),
        fderivWithin ℝ (fun w ↦ u (-w⁻¹)) {z | 0 ≤ z.im} w I =
          J (u (-w⁻¹)) (fderivWithin ℝ (fun w ↦ u (-w⁻¹)) {z | 0 ≤ z.im} w 1)) ∧
      (∀ w ∈ ball (0 : ℂ) R⁻¹ \ {0}, w.im = 0 → u (-w⁻¹) ∈ L) ∧
      MapsTo (fun w ↦ u (-w⁻¹)) ({z | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) K ∧
      (∀ w ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0}), ∀ v : V,
        c * ‖v‖ ^ 2 ≤ ω v (J (u (-w⁻¹)) v)) ∧
      IntegrableOn (fun w ↦ ‖fderivWithin ℝ (fun w ↦ u (-w⁻¹)) {z | 0 ≤ z.im} w 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball 0 R⁻¹) := by
  have hDS := mapsTo_neg_inv_inter_ball_diff_singleton R
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ
  refine ⟨hu.comp ((contDiffOn_inv ℝ).neg.mono
    fun w (hw : w ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0})) ↦ hw.2.2) hDS, fun w hw ↦ ?_,
    fun w hw hw0 ↦ ?_, huK.comp hDS, fun w hw ↦ htame _ (hDS hw),
    integrableOn_norm_fderivWithin_comp_neg_inv_apply_one_sq (hu.of_le (by norm_num)) hCR
      (fun z hz ↦ hM _ (huK hz)) henergy⟩
  · have hdu : DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} (-w⁻¹) :=
      (differentiableWithinAt_inter (isClosed_closedBall.isOpen_compl.mem_nhds (hDS hw).2)).1
        ((hu.differentiableOn (by norm_num)) _ (hDS hw))
    exact fderivWithin_comp_neg_inv_apply_I_eq hw.2.2 hdu (fun _ hz ↦ im_neg_inv_nonneg.2 hz)
      (uniqueDiffOn_setOfPred_le_im 0 w hw.1) (hCR _ (hDS hw)) (hJsq _ (huK (hDS hw)))
  · exact huL _ (hDS ⟨(hw0.symm.le : 0 ≤ w.im), hw⟩).2 (by simp [Complex.inv_im, hw0])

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
  obtain ⟨hv, hCRv, hvL, hvK, hvtame, hvenergy⟩ :=
    contDiffOn_comp_neg_inv_and_integrableOn_of_finite_energy_inter (hJ.continuousOn.mono hKW) hK
      hJsq hu hCR huL huK htame henergy
  obtain ⟨q, hq, hlim, hmaps, hf, hCRf⟩ :=
    ω.exists_contDiffOn_update_inter_of_finite_energy hℓ hg hc (inv_pos.2 hR) hW hJ hK hKW hJsq
      hJL hJLperp hLω (by simp) hv hCRv hvL hvK hvtame hvenergy
  refine ⟨q, hq, ?_, hmaps, hf, hCRf⟩
  -- `u z = v (-z⁻¹)` for `z ≠ 0`, and `z ↦ -z⁻¹` tends to `0` within the punctured half-plane.
  have hφ : Tendsto (fun z : ℂ ↦ -z⁻¹) (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im})
      (𝓝[{z | 0 ≤ z.im} \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← Metric.cobounded_eq_cocompact]
      simpa using ((tendsto_inv₀_cobounded (α := ℂ)).neg).mono_left inf_le_left
    · filter_upwards [mem_inf_of_left (isCompact_singleton (x := (0 : ℂ)).compl_mem_cocompact),
        mem_inf_of_right (mem_principal_self {z : ℂ | 0 ≤ z.im})] with z hz0 hz
      exact ⟨im_neg_inv_nonneg.2 hz, by simpa using hz0⟩
  refine (hlim.comp hφ).congr fun z ↦ ?_
  simp

/-- A finite-energy solution of `∂ₜu = J(u) ∂ₛu` on the whole closed upper half-plane, with the
boundary conditions of `TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy`, is
of class `C^ℓ` up to the real axis: at a point `x`, the boundary removal theorem at the point of
the axis below `x`, which is not a singularity, makes `u` itself `C^ℓ` on a half-disc containing
`x`. -/
private theorem contDiffOn_setOf_im_nonneg_of_finite_energy {ℓ : ℕ∞} (hℓ : 2 ≤ ℓ)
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
    ContDiffOn ℝ ℓ u {z | 0 ≤ z.im} := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  refine contDiffOn_of_locally_contDiffOn fun x hx ↦
    ⟨ball (x.re : ℂ) (x.im + 1), isOpen_ball, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, show x - (x.re : ℂ) = x.im * I by apply Complex.ext <;> simp,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ x.im from hx)]
    exact lt_add_one x.im
  have hx₀ : ((x.re : ℂ)) ∈ H := by simp [H]
  obtain ⟨q, -, hlim, -, hf, -⟩ := ω.exists_contDiffOn_update_inter_of_finite_energy
    (R := x.im + 1) hℓ hg hc (by linarith [show 0 ≤ x.im from hx]) hW hJ hK hKW hJsq hJL hJLperp hLω
    (Complex.ofReal_im x.re) (hu.mono inter_subset_left) (fun z hz ↦ hCR z hz.1)
    (fun z _ hz ↦ huL z hz) (huK.mono_left inter_subset_left) (fun z hz ↦ htame z hz.1)
    (henergy.mono_set inter_subset_left)
  -- The limit at the point of the axis is the value of `u` there, since `u` is continuous.
  have : (𝓝[H \ {(x.re : ℂ)}] (x.re : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    simpa using subset_closure_inter_setOf_im_nonneg_diff_singleton isOpen_univ (x.re : ℂ)
      ⟨mem_univ _, hx₀⟩
  have hq : q = u x.re :=
    tendsto_nhds_unique hlim ((hu.continuousOn.continuousWithinAt hx₀).mono sdiff_subset).tendsto
  simpa [hq] using hf

/-- `ζ ↦ I (1 - ζ) / (1 + ζ)` sends the part of the closed unit disc in the right half-plane into
the half-disc `{0 ≤ im w} ∩ B(0, 1)`. -/
private theorem mem_inter_ball_I_mul_one_sub_div_one_add {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hre : 0 < ζ.re) : I * (1 - ζ) / (1 + ζ) ∈ {z : ℂ | 0 ≤ z.im} ∩ ball 0 1 := by
  have h : ζ.re * ζ.re + ζ.im * ζ.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg ζ]
  have h1 : (1 + ζ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  refine ⟨?_, ?_⟩
  · rw [mem_ofPred_eq, Complex.div_im, ← sub_div]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_I, one_mul,
      div_lt_one (norm_pos_iff.2 h1), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    nlinarith

/-- Following `ζ ↦ I (1 - ζ) / (1 + ζ)` by `z ↦ -z⁻¹` gives the Cayley transform
`ζ ↦ I (1 + ζ) / (1 - ζ)`. -/
private theorem neg_inv_I_mul_one_sub_div_one_add {ζ : ℂ} (h1 : 1 + ζ ≠ 0) (h2 : 1 - ζ ≠ 0) :
    -(I * (1 - ζ) / (1 + ζ))⁻¹ = I * (1 + ζ) / (1 - ζ) := by
  field_simp
  linear_combination -I_sq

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
  have hreg : ContDiffOn ℝ ℓ u H := contDiffOn_setOf_im_nonneg_of_finite_energy hℓ hg hc hW hJ
    hK hKW hJsq hJL hJLperp hLω hu hCR huL huK htame henergy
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
    have hψ : ContDiffOn ℝ ℓ (fun ζ : ℂ ↦ I * (1 - ζ) / (1 + ζ))
        (closedBall 0 1 ∩ {ζ | 0 < ζ.re}) :=
      ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
        (contDiffOn_const.add contDiffOn_id) fun ζ hζ h ↦ by
          have := congrArg Complex.re h
          simp only [id, Complex.add_re, Complex.one_re, Complex.zero_re] at this
          linarith [hζ.2.out]).restrict_scalars ℝ
    refine (hf.comp hψ fun ζ hζ ↦ mem_inter_ball_I_mul_one_sub_div_one_add
      (mem_closedBall_zero_iff.1 hζ.1) hζ.2).congr fun ζ hζ ↦ ?_
    rcases eq_or_ne ζ 1 with rfl | hζ1
    · simp
    have h1 : (1 + ζ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith [hζ.2.out]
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

end TauCeti.SymplecticForm
