/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck.HalfCylinder
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift

/-!
# Uniform neck and end bounds near a broken PSS plane

Let `u` be a PSS plane on `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let `v` be a Floer cylinder
breaking off its end at a nondegenerate orbit `x`, with far orbit `x₊`. The gluing theorem for PSS
planes describes the solutions near the pre-glued planes `w_R`
(`TauCeti.Floer.PSSPlane.preglueEnd`), which are `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`, read in the end lift `φ(s, t) = exp (2π (s + i t))` of the
positive plane. To apply it to a sequence of planes `w_k` converging to the broken plane `(u, v)`,
one needs gluing parameters `R_k` for which the differences `w_k - w_{R_k}` are small, and for
that, exponential bounds on the neck and on the end of `w_k` that are uniform in `k`. This file
proves these bounds.

Let `𝔎` be a perturbation of the positive plane that is the cylindrical datum `H(t) dt` on the part
`s ≥ T₀` of the end, such as the PSS perturbation `TauCeti.Floer.PSSPlane.perturbation`, and let the
planes `w_k` solve the Floer equation `(dw - X_𝔎)^{0,1} = 0` on a part `‖z‖ > r` of the end, with
values in a compact set `K` there, for the cylindrical structures `J_t(w)` with `t` the angular
coordinate of `z`. Suppose that the neck and the end are thin: for every `δ > 0` and every large
`T`, for all large `k`, the reading `w_k ∘ φ` is `δ`-close to an orbit and has energy at most `δ`

* on the neck `[T, 2 R_k - T] × [0, 1]`, near `x`;
* on every window `[2 R_k + T, b] × [0, 1]` beyond the neck, near `x₊`.

Then, with constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the distance
`‖w_k(φ(s, t)) - y(t)‖ + ‖d(w_k ∘ φ)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over
the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x` on the neck `|s - R_k| ≤ R_k - ρ`,
and at most `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ` (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`). These are
the neck and end bounds that the a priori estimate for PSS planes near a broken plane assumes.

Beyond a height `a ≥ T₀`, the readings `w_k ∘ φ` are Floer half-cylinders of the datum `H(t) dt`
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`)
for the structures `J_t`, of period one in `t`, so the bounds are those on thin necks of families of
Floer half-cylinders
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck`).
They are the plane counterparts of the neck and end bounds near a broken pair of pants,
`TauCeti.SymplecticForm.exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real
open TauCeti.Complex (realChart realChart_apply contDiff_realChart)

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V} {𝔎 : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ r : ℝ}

/-- **Uniform bounds on the neck and the end near a broken PSS plane.** Let `H` be a `C³`
Hamiltonian of period one in time and `J_t(y)` a family of almost complex structures of period one,
`C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, and let `x` and `x₊` be
orbits of `H` with `x(1) = x(0)` and `x₊(1) = x₊(0)` whose linearized return maps have no fixed
vector, as in
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let `𝔎` be a perturbation of the positive plane that is `H(t) dt` on the part `s ≥ T₀` of the end,
and let `w_k` be `C³` maps on a part `‖z‖ > r` of the end of the plane, with values in `K`, solving
the Floer equation `(dw - X_𝔎)^{0,1} = 0` there for the structures `J_t(w)`, where `t` is the
angular coordinate of `z`. Let `R_k ≥ 0` be gluing parameters such that for every `δ > 0` and every
large `T`, for all large `k`, the reading `w_k ∘ φ` in the end lift `φ` of the positive plane is
`δ`-close to `x` and has energy at most `δ` on the neck `[T, 2 R_k - T] × [0, 1]`, and is `δ`-close
to `x₊` and has energy at most `δ` on every window `[2 R_k + T, b] × [0, 1]` beyond it.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the distance
`‖w_k(φ(s, t)) - y(t)‖ + ‖d(w_k ∘ φ)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over
the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x` and `|s - R_k| ≤ R_k - ρ`, and at
most `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ`. -/
theorem exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t)) 1 v = v → v = 0)
    (hKH : ∀ w y, w ≠ 0 → T₀ ≤ positive.endSign * (positive.endCoord w).re →
      𝔎 w y = H (positive.endCoord w).im y • positive.endAngularForm w)
    {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hwK : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ → w k z ∈ K)
    (hwF : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (w k z))
        (ω.perturbedFDeriv (fun z y ↦ 𝔎 (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ 𝔎 (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z :
          ℝ × ℝ →ₗ[ℝ] V))
    {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (w k ∘ realChart positive.cylindricalEndLift) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (w k ∘ realChart positive.cylindricalEndLift) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) := by
  -- Beyond a height `a ≥ T₀` the datum is cylindrical and the end lies where the `w_k` are
  -- defined.
  obtain ⟨a, haT, hsub⟩ := exists_le_exp_lt_norm_subset T₀ r
  have hmem {ζ : ℝ × ℝ} (hζ : a < ζ.1) :
      r < ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ :=
    hsub (exp_lt_norm_realChart_positive hζ)
  have hopen : IsOpen {z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  -- There the structure `J` at the angular coordinate of `φ(s, t)` is `J_t`.
  have hJφ (k : ι) (ζ : ℝ × ℝ) :
      J (positive.endCoord (Complex.equivRealProdCLM.symm
          (realChart positive.cylindricalEndLift ζ))).im
        (w k (realChart positive.cylindricalEndLift ζ)) =
      J ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ) := by
    simp only [comp_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
      apply_im_endCoord_cylindricalEndLift hJper]
    simp
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck hH
    hHper hW hJ hJper hK hKW hJt hx hx1 hnd hxp hxp1 hndp (R₁ := a)
    (g := fun k ↦ w k ∘ realChart positive.cylindricalEndLift)
    (fun k ↦ ((hw k).comp (contDiff_realChart positive.contDiff_cylindricalEndLift).contDiffOn
      fun _ hζ ↦ hmem hζ))
    (fun k s _ ↦ periodic_comp_realChart_cylindricalEndLift _ (w k) s)
    (fun k ζ hζ ↦ hwK k _ (hmem hζ))
    (fun k ζ hζ ↦ hJφ k ζ ▸ isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift
      hKH hHper (by simpa using haT.trans hζ.le)
      ((((hw k).differentiableOn (by norm_num)).differentiableAt
        (hopen.mem_nhds (hmem hζ))))
      ((hH.differentiable (by norm_num)).comp
        ((differentiable_const _).prodMk differentiable_id) _)
      (hwF k _ (hmem hζ)))
    hR hneck hendp

end TauCeti.SymplecticForm
