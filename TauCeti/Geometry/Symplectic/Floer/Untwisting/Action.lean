/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic

/-!
# Areas, caps and actions under untwisting by the Hamiltonian flow

Let `σ` be a symplectic form on a finite-dimensional boundaryless manifold `M`, `H : ℝ → M → ℝ` a
`C²` time-dependent Hamiltonian whose Hamiltonian vector fields `ι_{X_{H t}} σ = d(H t)` have a
complete suspension, and `φ_t = φ_{0, t}` its time-dependent flow from time `0`. Moving a map
`v : ℝ × ℝ → M` by the flow gives

`w(s, t) = φ_t (v(s, t))`,

which turns solutions of the unperturbed Cauchy–Riemann equation with the seam
`v(s, t + 1) = ψ⁻¹ (v(s, t))`, for the time-one map `ψ = φ_1`, into Floer cylinders of `H`
(`TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic`). This file transports the symplectic area,
the smooth cylinders and caps, the area conditions and the action functionals along this
dictionary.

* **Area.** Since the flow is symplectic and `σ(·, X_{H t}) = -d(H t)`, the area of `w` over
  `[a, b] × [0, 1]` is that of `v` minus the change of the Hamiltonian term between the loops at
  `s = a` and `s = b`:
  `∫ w^* σ = ∫ v^* σ - ∫₀¹ H(t, w(b, t)) dt + ∫₀¹ H(t, w(a, t)) dt`
  (`TauCeti.SmoothTwoForm.IsSymplectic.rectangleIntegral_timeDependentFlowOf`). Hence the action of
  the loop `w(0, ·)` measured against `w` is the area of `v` minus the Hamiltonian term of the far
  end, `𝒜_H(w(0, ·), w) = ∫ v^* σ - ∫₀¹ H(t, w(1, t)) dt`
  (`TauCeti.SmoothTwoForm.IsSymplectic.cylinderAction_timeDependentFlowOf`).
* **Cylinders.** The map `w` is a smooth cylinder from `φ ∘ γ` to `φ ∘ γ₀`, closing up at `t = 1`,
  exactly when `v` is a smooth `ψ⁻¹`-seamed cylinder from `γ` to `γ₀`
  (`TauCeti.SmoothTwoForm.isSmoothCylinder_timeDependentFlowOf_iff`). For `γ₀(t) = φ_t⁻¹(p)` the
  loop `φ ∘ γ₀` is the constant loop at `p`, so the caps of `φ ∘ γ` ending at `p` are the
  untwistings of the `ψ⁻¹`-seamed cylinders from `γ` to the backward trajectory of `p`
  (`TauCeti.SmoothTwoForm.isSmoothCylinder_timeDependentFlowOf_const_iff`).
* **Area conditions.** When the loops of `v` at `s = 0` and `s = 1` agree, the Hamiltonian terms
  cancel and `w` has the area of `v`
  (`TauCeti.SmoothTwoForm.IsSymplectic.rectangleIntegral_timeDependentFlowOf_of_apply_one_eq`).
  So a `ψ⁻¹`-seamed torus untwists to a torus with the same area, and `σ` vanishes on
  `ψ⁻¹`-seamed tori exactly when it vanishes on tori
  (`TauCeti.SmoothTwoForm.IsSymplectic.vanishesOnSeamedTori_iff_vanishesOnTori`).
* **Actions.** The action of a `ψ⁻¹`-seamed path `γ` for the zero Hamiltonian, relative to `γ₀`,
  is the action of the loop `φ ∘ γ` for `H` relative to `φ ∘ γ₀`, up to the constant
  `∫₀¹ H(t, φ_t(γ₀ t)) dt` fixed by the reference
  (`TauCeti.SmoothTwoForm.IsSymplectic.seamedReferenceAction_eq_referenceAction_add`). In the
  contractible sector the action of the loop `φ ∘ γ`, measured against caps, is the area of a
  seamed cylinder from `γ` to the backward trajectory of the endpoint `p` of the cap, minus
  `∫₀¹ H(t, p) dt`
  (`TauCeti.SmoothTwoForm.IsSymplectic.contractibleAction_timeDependentFlowOf`).

Together with the energy density of `w`, which is the area density of `v`
(`TauCeti.SmoothTwoForm.IsSymplectic.floerEnergyDensity_timeDependentFlowOf`), this is the
comparison of the Floer theory of the Hamiltonian `H` with that of the symplectomorphism `φ_H^1`
on the level of caps, reference cylinders and actions. Its generators correspond: the
`1`-periodic orbits of `H` are the untwistings of the constant seamed paths at the fixed points of
`ψ` (`TauCeti.periodicSolutionsEquivFixedPoints`), and by the above their actions agree up to a
constant fixed by the choice of reference.

## Main results

* `TauCeti.SmoothTwoForm.contMDiff_timeDependentFlowOf_comp_iff`: untwisting preserves and
  reflects smoothness.
* `TauCeti.SmoothTwoForm.IsSymplectic.rectangleIntegral_timeDependentFlowOf`: the area of the
  untwisted map.
* `TauCeti.SmoothTwoForm.IsSymplectic.rectangleIntegral_timeDependentFlowOf_of_apply_one_eq`:
  untwisting preserves the area of a map whose loops at `s = 0` and `s = 1` agree.
* `TauCeti.SmoothTwoForm.IsSymplectic.cylinderAction_timeDependentFlowOf`: the action of the
  untwisted map.
* `TauCeti.SmoothTwoForm.isSmoothCylinder_timeDependentFlowOf_iff`: smooth seamed cylinders
  untwist to smooth cylinders, and conversely.
* `TauCeti.SmoothTwoForm.isSmoothCylinder_timeDependentFlowOf_const_iff`: caps of untwisted loops
  are untwisted seamed cylinders to backward trajectories.
* `TauCeti.SmoothTwoForm.IsSymplectic.vanishesOnSeamedTori_iff_vanishesOnTori`: the area
  conditions on seamed tori and on tori agree.
* `TauCeti.SmoothTwoForm.IsSymplectic.seamedReferenceAction_eq_referenceAction_add`: the seamed
  action of `ψ⁻¹`-seamed paths is the action of their untwisted loops relative to the untwisted
  reference.
* `TauCeti.SmoothTwoForm.IsSymplectic.contractibleAction_timeDependentFlowOf`: the contractible
  action of an untwisted loop.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1.
-/

public section

noncomputable section

open Set MeasureTheory Function
open scoped Manifold ContDiff Interval

namespace TauCeti.SmoothTwoForm

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] {σ : SmoothTwoForm I M}
  {H : ℝ → M → ℝ}

/-! ### Smooth cylinders -/

section Cylinder

variable [CompleteSpace E] (hc : IsCompleteVectorField
    (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
include hc hX

/-- Moving a map `v : ℝ × ℝ → M` by the time-dependent flow, `w(s, t) = φ_{r, t} (v(s, t))`,
preserves and reflects smoothness, for a smooth time-dependent field with complete suspension:
`v` is recovered from `w` by flowing back from `t` to `r`. -/
theorem contMDiff_timeDependentFlowOf_comp_iff (r : ℝ) {v : ℝ × ℝ → M} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r z.2 (v z)) ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ v := by
  have hX₁ := hX.of_le (m := 1) (by simp)
  -- Flowing between smoothly varying times preserves smoothness.
  have hsm {ρ τ : ℝ × ℝ → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ ρ)
      (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ τ) {c : ℝ × ℝ → M}
      (hc' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ c) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) (ρ z) (τ z) (c z)) :=
    fun z ↦ contMDiffAt_timeDependentFlowOf_comp (by simp) hX (hρ z) (hτ z) (hc' z) <| by
      rw [timeDependentFlowDomain_eq_univ hc]
      exact mem_univ _
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd.contMDiff
  refine ⟨fun hw ↦ (hsm hsnd (contMDiff_const (c := r)) hw).congr fun z ↦ ?_,
    fun hv ↦ hsm contMDiff_const hsnd hv⟩
  rw [timeDependentFlowOf_trans hc hX₁, timeDependentFlowOf_self]

/-- **Untwisting seamed cylinders.** Let `φ_t = φ_{0, t}` be the time-dependent Hamiltonian flow
from time `0`, with complete suspension, and `ψ⁻¹ = φ_{1, 0}` the inverse of its time-one map.
The map `w(s, t) = φ_t (v(s, t))` is a smooth cylinder from the loop `φ ∘ γ` to the loop
`φ ∘ γ₀` exactly when `v` is a smooth `ψ⁻¹`-seamed cylinder from `γ` to `γ₀`. -/
theorem isSmoothCylinder_timeDependentFlowOf_iff {γ γ₀ : ℝ → M} {v : ℝ × ℝ → M} :
    IsSmoothCylinder I
        (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ t))
        (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ₀ t))
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2 (v z)) ↔
      IsSmoothSeamedCylinder I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0) γ γ₀ v := by
  have hX₁ := hX.of_le (m := 1) (by simp)
  -- Flowing from `r` to `t` and back is the identity, so each time map is injective.
  have hback (r t : ℝ) (x : M) :
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) t r
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t x) = x := by
    rw [timeDependentFlowOf_trans hc hX₁, timeDependentFlowOf_self]
  have hinj (t : ℝ) {x y : M} :
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t x =
          timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t y ↔ x = y :=
    ⟨fun h ↦ by rw [← hback 0 t x, h, hback], congrArg _⟩
  refine ⟨fun hw ↦ ⟨(contMDiff_timeDependentFlowOf_comp_iff hc hX 0).1 hw.contMDiff,
      fun t ↦ (hinj t).1 (hw.apply_zero t), fun t ht ↦ (hinj t).1 (hw.apply_one t ht),
      fun s hs ↦ ?_⟩,
    fun hv ↦ isSmoothSeamedCylinder_id_iff.1 ⟨(contMDiff_timeDependentFlowOf_comp_iff hc hX 0).2
      hv.contMDiff, fun t ↦ by simp only [hv.apply_zero t], fun t ht ↦ by
        simp only [hv.apply_one t ht], fun s hs ↦ ?_⟩⟩
  · -- The loop of `w` at `s` closes up: `φ_1 (v(s, 1)) = v(s, 0)`.
    have h := hw.periodic s hs
    rw [timeDependentFlowOf_self] at h
    rw [← hback 0 1 (v (s, 1)), h]
  · rw [id, hv.seam s hs, hback, timeDependentFlowOf_self]

/-- **Untwisting caps.** For the backward trajectory `t ↦ φ_t⁻¹ (p)` of a point `p`, with
`φ_t = φ_{0, t}`, the map `w(s, t) = φ_t (v(s, t))` is a cap of the loop `φ ∘ γ` ending at `p`,
a smooth cylinder to the constant loop at `p`, exactly when `v` is a smooth `ψ⁻¹`-seamed cylinder
from `γ` to that trajectory. -/
theorem isSmoothCylinder_timeDependentFlowOf_const_iff {γ : ℝ → M} {v : ℝ × ℝ → M} (p : M) :
    IsSmoothCylinder I
        (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ t))
        (fun _ ↦ p)
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2 (v z)) ↔
      IsSmoothSeamedCylinder I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0) γ
        (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) t 0 p) v := by
  rw [← isSmoothCylinder_timeDependentFlowOf_iff hc hX]
  have hX₁ := hX.of_le (m := 1) (by simp)
  simp only [timeDependentFlowOf_trans hc hX₁, timeDependentFlowOf_self]

end Cylinder

namespace IsSymplectic

variable [FiniteDimensional ℝ E] [I.Boundaryless] (hσ : σ.IsSymplectic)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
  (hc : IsCompleteVectorField
    (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))

/-! ### Area and action -/

section Area

variable (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
include hσ hH hc hX

/-- **The area of an untwisted map.** For a symplectic form `σ`, a `C²` Hamiltonian `H` whose
Hamiltonian vector fields have a complete suspension and a `C¹` map `v`, the map
`w(s, t) = φ_t (v(s, t))`, with `φ_t = φ_{r, t}` the flow from any initial time `r`, has area
`∫ w^* σ = ∫ v^* σ - ∫₀¹ H(t, w(b, t)) dt + ∫₀¹ H(t, w(a, t)) dt` over `[a, b] × [0, 1]`. -/
theorem rectangleIntegral_timeDependentFlowOf (r : ℝ) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) {a b : ℝ} (hab : a ≤ b) :
    rectangleIntegral σ.val
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r z.2 (v z))
        (a, 0) (b, 1) =
      rectangleIntegral σ.val v (a, 0) (b, 1) -
          (∫ t in 0..1, H t
            (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t (v (b, t)))) +
        ∫ t in 0..1, H t
          (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t (v (a, t))) := by
  set w : ℝ × ℝ → M :=
    fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r z.2 (v z) with hw_def
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w := fun z ↦
    contMDiffAt_timeDependentFlowOf_comp le_rfl hX contMDiffAt_const
      (contDiff_snd.contMDiff z) (hv z) <| by
        rw [timeDependentFlowDomain_eq_univ hc]
        exact mem_univ _
  have hHt (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H t) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hab' : ((a, 0) : ℝ × ℝ) ≤ (b, 1) := Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩
  have hσ₀ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  -- The energy of `w` for the cylindrical perturbation is its area corrected by the
  -- Hamiltonian terms of the two ends.
  have hE := hσ.isNondegenerate.integral_floerEnergyDensity_cylindrical
    (hH.of_le one_le_two) hw hab
  -- The energy density of `w` is the area density of `v`.
  have hpt (z : ℝ × ℝ) : σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) w z =
      σ.val (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] := by
    rw [hw_def, hσ.floerEnergyDensity_timeDependentFlowOf hHt hc hX r
      ((hv z).mdifferentiableAt one_ne_zero)]
    simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]
  simp only [hpt, Icc_prod_Icc, hσ₀.setIntegral_eq_rectangleIntegral hv hab'] at hE
  linarith

/-- **The action of an untwisted map.** For `w(s, t) = φ_t (v(s, t))` as in
`TauCeti.SmoothTwoForm.IsSymplectic.rectangleIntegral_timeDependentFlowOf`, the action of the loop
`w(0, ·)` measured against `w` is the area of `v` over the unit square minus the Hamiltonian term
of the loop `w(1, ·)` at the far end:
`𝒜_H(w(0, ·), w) = ∫ v^* σ - ∫₀¹ H(t, w(1, t)) dt`. -/
theorem cylinderAction_timeDependentFlowOf (r : ℝ) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) :
    cylinderAction σ.val H
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r z.2 (v z)) =
      rectangleIntegral σ.val v (0, 0) (1, 1) -
        ∫ t in 0..1, H t
          (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t (v (1, t))) := by
  rw [cylinderAction_def,
    rectangleIntegral_timeDependentFlowOf hσ hH hc hX r hv (zero_le_one' ℝ)]
  ring

/-- **Untwisting preserves the area of a closed family of loops.** For `w(s, t) = φ_t (v(s, t))`
as in `TauCeti.SmoothTwoForm.IsSymplectic.rectangleIntegral_timeDependentFlowOf`, if the loops of
`v` at `s = 0` and `s = 1` agree on `[0, 1]`, as for a torus, then the Hamiltonian terms of the two
ends cancel and `w` has the same area as `v` over the unit square. -/
theorem rectangleIntegral_timeDependentFlowOf_of_apply_one_eq (r : ℝ) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, v (1, t) = v (0, t)) :
    rectangleIntegral σ.val
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r z.2 (v z))
        (0, 0) (1, 1) =
      rectangleIntegral σ.val v (0, 0) (1, 1) := by
  have hint : ∫ t in 0..1, H t
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t (v (1, t))) =
      ∫ t in 0..1, H t
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t (v (0, t))) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (zero_le_one' ℝ)] at ht
      simp only [h₁ t ht]
  rw [rectangleIntegral_timeDependentFlowOf hσ hH hc hX r hv (zero_le_one' ℝ), hint]
  ring

end Area

/-! ### Area conditions and actions -/

section Action

variable (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
include hσ hH hc hX

/-- **The area conditions on seamed tori and on tori agree.** For a symplectic form `σ` and a `C²`
Hamiltonian with smooth Hamiltonian vector fields whose suspension is complete, `σ` vanishes on
`ψ⁻¹`-seamed tori, for the inverse `ψ⁻¹ = φ_{1, 0}` of the time-one map of the flow, exactly when
it vanishes on tori: untwisting by the flow carries the seamed tori to the tori, preserving their
area. -/
theorem vanishesOnSeamedTori_iff_vanishesOnTori :
    VanishesOnSeamedTori (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0)
        σ.val ↔ VanishesOnTori σ.val := by
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hback (r t : ℝ) (x : M) :
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) t r
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t x) = x := by
    rw [timeDependentFlowOf_trans hc hX₁, timeDependentFlowOf_self]
  -- A smooth map closing up in `s` has the same area as its untwisting.
  have harea {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ v)
      (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, v (1, t) = v (0, t)) :=
    rectangleIntegral_timeDependentFlowOf_of_apply_one_eq hσ hH hc hX₁ 0 (hv.of_le (by simp)) h₁
  rw [vanishesOnSeamedTori_iff, vanishesOnTori_iff]
  constructor
  · intro hT w hw h₁ h₀
    -- Twist the torus `w` back to a `ψ⁻¹`-seamed torus `v`, whose untwisting is `w`.
    set v : ℝ × ℝ → M :=
      fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) z.2 0 (w z) with hv_def
    have hvw : (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2
        (v z)) = w := funext fun z ↦ hback z.2 0 (w z)
    have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ v :=
      (contMDiff_timeDependentFlowOf_comp_iff hc hX 0).1 (hvw ▸ hw)
    have hv₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : v (1, t) = v (0, t) := by
      simp only [hv_def, h₁ t ht]
    rw [← hvw, harea hv hv₁]
    refine hT v hv hv₁ fun s hs ↦ ?_
    simp only [hv_def, h₀ s hs, timeDependentFlowOf_self]
  · intro hT v hv h₁ hseam
    -- The untwisting of a `ψ⁻¹`-seamed torus is a torus.
    have hw : IsSmoothCylinder I
        (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (v (0, t)))
        (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (v (0, t)))
        (fun z ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 z.2 (v z)) :=
      isSmoothSeamedCylinder_id_iff.1 ⟨(contMDiff_timeDependentFlowOf_comp_iff hc hX 0).2 hv,
        fun _ ↦ rfl, fun t ht ↦ by simp only [h₁ t ht], fun s hs ↦ by
          rw [id, hseam s hs, hback, timeDependentFlowOf_self]⟩
    rw [← harea hv h₁]
    exact hT _ hw.contMDiff (fun t ht ↦ (hw.apply_one t ht).trans (hw.apply_zero t).symm)
      hw.periodic

/-- **The seamed action is the action of the untwisted loops.** Let `σ` be a symplectic form
vanishing on tori, `H` a `C²` Hamiltonian with smooth Hamiltonian vector fields whose suspension
is complete, `φ_t = φ_{0, t}` its flow and `ψ⁻¹ = φ_{1, 0}`. For a `ψ⁻¹`-seamed path `γ` joined
to the reference `ψ⁻¹`-seamed path `γ₀` by a smooth `ψ⁻¹`-seamed cylinder, the action of `γ`
relative to `γ₀` for the zero Hamiltonian is the action of the loop `φ ∘ γ` for `H` relative to
the loop `φ ∘ γ₀`, plus the constant `∫₀¹ H(t, φ_t(γ₀ t)) dt` fixed by the reference. -/
theorem seamedReferenceAction_eq_referenceAction_add (hT : VanishesOnTori σ.val)
    {γ γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0) γ γ₀ v) :
    σ.seamedReferenceAction (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0)
        (fun _ _ ↦ 0) γ₀ γ =
      σ.referenceAction H
          (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ₀ t))
          (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ t)) +
        ∫ t in 0..1, H t
          (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ₀ t)) := by
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hw := (isSmoothCylinder_timeDependentFlowOf_iff hc hX).mpr hv
  rw [seamedReferenceAction_eq ((vanishesOnSeamedTori_iff_vanishesOnTori hσ hH hc hX).mpr hT) hv,
    referenceAction_eq hT hw,
    cylinderAction_timeDependentFlowOf hσ hH hc hX₁ 0 (hv.contMDiff.of_le (by simp)),
    intervalIntegral.integral_congr (g := fun t ↦ H t
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ₀ t))) fun t ht ↦ by
        rw [uIcc_of_le (zero_le_one' ℝ)] at ht
        simp only [hv.apply_one t ht] ]
  simp [cylinderAction_def]

/-- **The contractible action of an untwisted loop.** Let `σ` be a symplectic form vanishing on
spheres, `H` a `C²` Hamiltonian with smooth Hamiltonian vector fields whose suspension is
complete, `φ_t = φ_{0, t}` its flow and `ψ⁻¹ = φ_{1, 0}`. If `v` is a smooth `ψ⁻¹`-seamed cylinder
from `γ` to the backward trajectory `t ↦ φ_t⁻¹(p)` of a point `p`, then the action of the loop
`φ ∘ γ`, measured against caps, is the area of `v` minus `∫₀¹ H(t, p) dt`: the untwisting of `v`
is a cap of `φ ∘ γ` ending at `p`. -/
theorem contractibleAction_timeDependentFlowOf (hS : VanishesOnSpheres σ.val) {γ : ℝ → M}
    {v : ℝ × ℝ → M} {p : M}
    (hv : IsSmoothSeamedCylinder I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0) γ
      (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) t 0 p) v) :
    σ.contractibleAction H
        (fun t ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 t (γ t)) =
      rectangleIntegral σ.val v (0, 0) (1, 1) - ∫ t in 0..1, H t p := by
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hw := (isSmoothCylinder_timeDependentFlowOf_const_iff hc hX p).mpr hv
  rw [contractibleAction_eq hS hw,
    cylinderAction_timeDependentFlowOf hσ hH hc hX₁ 0 (hv.contMDiff.of_le (by simp)),
    intervalIntegral.integral_congr (g := fun t ↦ H t p) fun t ht ↦ by
      rw [uIcc_of_le (zero_le_one' ℝ)] at ht
      simp only [hv.apply_one t ht, timeDependentFlowOf_trans hc hX₁, timeDependentFlowOf_self] ]

end Action

end IsSymplectic

end TauCeti.SmoothTwoForm
