/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.Darboux
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Topology.OpenPartialHomeomorph.Support
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Dynamics.PeriodicPts.LocalPerturbation
import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Chart
import TauCeti.Geometry.Symplectic.Hamiltonian.RadialTwist
import TauCeti.Geometry.Symplectic.Hamiltonian.ReturnMapPerturbation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Geometry.Symplectic.Manifold.ReturnMapPerturbation

/-!
# Hamiltonian twists of a symplectic surface and nondegenerate periodic orbits

Let `(M, σ)` be a boundaryless Hausdorff symplectic surface and `p` a point of `M`. This file
builds, for every angle `θ`, a **compactly supported Hamiltonian diffeomorphism** `Φ` of `M`,
an element of `Ham_c(M, σ)` (`TauCeti.SmoothForm.compactHamiltonianGroup`), which fixes `p`, is the
identity outside a compact subset of a prescribed neighbourhood of `p`, and whose derivative at
`p` is the rotation by `θ` read through a fixed identification of `T_p M` with `ℂ`
(`IsSymplectic.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup`, in the
namespace `TauCeti.SmoothTwoForm` like the other results of this file).

As a consequence, a periodic orbit of a map `φ : M → M` whose linearized return map has determinant
one can be made nondegenerate in all iterates by composing `φ` with such a `Φ`
(`IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate`). This is the
Hamiltonian form of
`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_isNondegenerateFixedPt_iterate`, which
produces a symplectic diffeomorphism without an isotopy. The perturbation `φ ∘ Φ` differs from `φ`
by the endpoint of a compactly supported Hamiltonian isotopy. So when `φ` is a diffeomorphism, the
mapping tori of `φ` and `φ ∘ Φ` are diffeomorphic over the circle, through that isotopy
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`).

Twists at distinct orbits can be supported away from each other's orbits, so finitely many
periodic orbits are made nondegenerate in all iterates by a single element of `Ham_c(M, σ)`, the
product of one twist at a point of each orbit, which fixes the points of these orbits
(`IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate`).

**The construction.** Take a Darboux chart `κ : M → ℂ` centred at `p`, with `κ^* ω = σ` for the
standard area form `ω(z, w) = Re z Im w - Im z Re w` (`TauCeti.stdComplexSymplecticForm`). For a
smooth cutoff `k` equal to the identity near `0` and vanishing on `[ρ² / 4, ∞)`, the radial
Hamiltonian `-(θ / 2) k(‖z‖²)` of the profile `θ k` (`TauCeti.radialHamiltonian`) is supported
in a disc inside the target of `κ`, and its Hamiltonian flow on `ℂ` rotates the smaller disc where
`k` is the identity by the angle `θ` at time one (`TauCeti.hamiltonianFlow_radialHamiltonian`).
Read through `κ`, this time-one map is an element `Φ` of `Ham_c(M, σ)`
(`IsSymplectic.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow`), so
`Φ = κ⁻¹ ∘ (exp (i θ) ·) ∘ κ` near `p`, and its derivative at `p` is the rotation by `θ` read
through `dκ_p` (`PartialDiffeomorph.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation`).
Only countably many angles make some nonzero power of the perturbed return map have the eigenvalue
`1` (`TauCeti.exists_forall_isNondegenerateFixedPt_iterate_comp`).

**Small twists.** When a twist has to keep properties reached before, as in an induction over the
periods that makes all periodic points up to a cutoff nondegenerate, it has to be small. The twist
by a small angle is close to the identity in `C¹`, read in a chart fixed before the angle is chosen
(`TauCeti.exists_hamiltonianFlow_eventuallyEq_rotation`), and the countably many degenerate angles
leave arbitrarily small admissible ones
(`IsSymplectic.exists_partialDiffeomorph_forall_exists_mem_compactHamiltonianGroup`). The chart
is the Darboux chart into `ℂ` read in the model space `E` through a linear isomorphism, as the
properties stable under perturbations in charts (`TauCeti.IsStableUnderChartPerturbation`) are
measured in charts with values in `E`.

## Main results

* `IsSymplectic.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup`:
  compactly supported Hamiltonian twists at `p` realizing every rotation of `T_p M ≅ ℂ`.
* `IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate`: a compactly
  supported Hamiltonian diffeomorphism supported near a periodic point makes its orbit
  nondegenerate in all iterates.
* `IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate`: one
  compactly supported Hamiltonian diffeomorphism makes finitely many periodic orbits nondegenerate
  in all iterates at once.
* `IsSymplectic.exists_partialDiffeomorph_forall_exists_mem_compactHamiltonianGroup`: such a twist
  can be taken arbitrarily close to the identity in `C¹` in a chart fixed beforehand, so that it
  keeps any property stable under perturbations in charts
  (`TauCeti.IsStableUnderChartPerturbation`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.2 (Darboux charts) and Section 10.2 (the Hamiltonian group).
-/

public section

noncomputable section

open Complex Filter Function Set Module
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

/-- **A Hamiltonian twist in a Darboux chart.** Let `κ` be a Darboux chart to `ℂ` for a symplectic
form `σ`, and let the disc of radius `ρ` about `0` lie in its target, over `U`. For every angle `θ`
some element of `Ham_c(M, σ)` is the identity outside a compact subset of `U`, and agrees with the
rotation `κ⁻¹ ∘ (exp (i θ) ·) ∘ κ` over the disc of radius `ρ / 4`: the time-one map of the
Hamiltonian flow of the radial Hamiltonian `-(θ / 2) k(‖z‖²)` (`TauCeti.radialHamiltonian`), for a
cutoff `k` equal to the identity near `0` and vanishing for `|s| ≥ ρ² / 4`, read through `κ`. -/
private theorem exists_mem_compactHamiltonianGroup_of_darbouxChart [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞}
    (hκσ : ∀ x ∈ κ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdComplexSymplecticForm (mvfderiv I κ x v) (mvfderiv I κ x w))
    {U : Set M} {ρ : ℝ} (hρ : 0 < ρ) (hρV : ∀ z : ℂ, ‖z‖ < ρ → z ∈ κ.target ∧ κ.symm z ∈ U)
    (θ : ℝ) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧
        ∀ x ∈ κ.source, ‖κ x‖ < ρ / 4 → Φ x = κ.symm (exp (θ * Complex.I) * κ x) := by
  obtain ⟨k, hk, -, hk_zero, hk_deriv⟩ :=
    exists_contDiff_cutoff_id (r := ρ ^ 2 / 16) (R := ρ ^ 2 / 4) (by nlinarith)
  -- The radial Hamiltonian of the profile `G = θ k`, supported in the disc of radius `ρ / 2`.
  set G : ℝ → ℝ := fun s ↦ θ * k s
  have hG : ContDiff ℝ ∞ G := contDiff_const.mul hk
  have hG0 (s : ℝ) (hs : ρ ^ 2 / 4 ≤ s) : G s = 0 := by
    simp only [G, hk_zero s (hs.trans (le_abs_self s)), mul_zero]
  have hFc : HasCompactSupport (radialHamiltonian G 0) := hasCompactSupport_radialHamiltonian hG0 0
  obtain ⟨L, hX⟩ :=
    exists_lipschitzWith_hamiltonianVectorField_radialHamiltonian (hG.of_le (by simp)) hG0 0
  have hFρ (w : ℂ) (hw : w ∈ tsupport (radialHamiltonian G 0)) : ‖w‖ < ρ := by
    by_contra h
    refine absurd hw (notMem_tsupport_iff_eventuallyEq.2
      (radialHamiltonian_eventuallyEq_zero hG0 ?_))
    rw [sub_zero]
    nlinarith [not_lt.1 h]
  obtain ⟨Φ, hΦ, hΦS, hΦκ⟩ := hσ.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow hκσ
    (contDiff_radialHamiltonian hG 0) hFc (fun w hw ↦ (hρV w (hFρ w hw)).1) hX 1
  refine ⟨Φ, hΦ, ⟨_, κ.toOpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport
    hFc fun w hw ↦ (hρV w (hFρ w hw)).1, ?_, hΦS⟩, fun x hxs hx ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hρV w (hFρ w hw)).2
  -- Over the disc of radius `ρ / 4`, `G' = θ`, so the flow rotates by the angle `θ`.
  have hGd : HasDerivAt G θ (‖κ x - 0‖ ^ 2) := by
    have hs : |‖κ x - 0‖ ^ 2| < ρ ^ 2 / 16 := by
      rw [sub_zero, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (κ x)]
    simpa using (hk_deriv _ hs).const_mul θ
  rw [hΦκ x hxs, hamiltonianFlow_radialHamiltonian hX hGd.differentiableAt, hGd.deriv]
  simp [mul_comm]

/-- **Hamiltonian twists of a surface at a point.** Let `(M, σ)` be a boundaryless Hausdorff
symplectic surface, `p` a point and `U` a neighbourhood of `p`. There is a real-linear
identification `L` of `T_p M` with `ℂ` such that, for every angle `θ`, some element `Φ` of the
compactly supported Hamiltonian group `Ham_c(M, σ)` fixes `p` and every point outside a compact
subset of `U`, and has derivative at `p` the rotation by `θ` read through `L`. -/
theorem IsSymplectic.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2) {p : M} {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ L : TangentSpace I p ≃L[ℝ] ℂ, ∀ θ : ℝ, ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      HasMFDerivAt I I Φ p ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
        ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
          (L : TangentSpace I p →L[ℝ] ℂ))) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- Darboux coordinates `κ` at `p`, with values in `ℂ` and its standard area form.
  obtain ⟨κ, hpκ, hκp, hκσ⟩ :=
    hσ.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint
      (by rw [Complex.finrank_real_complex, hE]) stdComplexSymplecticForm
      (BoundarylessManifold.isInteriorPoint (I := I) (x := p))
  -- A disc about `0` in the coordinates `κ` lying over `U`, and the identification `L = dκ_p`.
  obtain ⟨ρ, hρ, hρV, L, hL⟩ := κ.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation
    (ContinuousLinearEquiv.refl ℝ ℂ) hpκ hκp hU hpU
  refine ⟨L, fun θ ↦ ?_⟩
  obtain ⟨Φ, hΦ, hΦK, hΦrot⟩ := exists_mem_compactHamiltonianGroup_of_darbouxChart hσ hκσ hρ hρV θ
  -- Near `p`, `Φ` is the rotation by `θ` in the coordinate `κ`.
  have hW : IsOpen (κ.source ∩ κ ⁻¹' Metric.ball 0 (ρ / 4)) :=
    κ.contMDiffOn.continuousOn.isOpen_inter_preimage κ.open_source Metric.isOpen_ball
  exact ⟨Φ, hΦ, hΦK, hL θ Φ <| eventually_of_mem (hW.mem_nhds ⟨hpκ, by simp [hκp, hρ]⟩)
    fun x hx ↦ hΦrot x hx.1 (by simpa using hx.2)⟩

/-- **Making a periodic orbit nondegenerate in all iterates by a Hamiltonian twist.** Let
`(M, σ)` be a boundaryless Hausdorff symplectic surface and `p` a periodic point of period `k > 0`
of a map `φ : M → M`, whose linearized return map `A`, the derivative of `φ^[k]` at `p`, has
determinant one, as for an area-preserving map. Let `U` be a neighbourhood of `p` containing no
other point of its orbit. Then some element `Φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)`, fixing `p` and every point outside a compact subset of `U`, makes the orbit
nondegenerate in all iterates: `p` is a nondegenerate fixed point of `(φ ∘ Φ)^[k * n]` for every
`n > 0`. Since `Φ` preserves `σ`, the perturbed map `φ ∘ Φ` is area preserving whenever `φ` is,
and it differs from `φ` by the endpoint of a compactly supported Hamiltonian isotopy. -/
theorem IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2)
    {φ : M → M} {p : M} {k : ℕ} (hk : 0 < k) (hp : φ^[k] p = p)
    {A : TangentSpace I p →L[ℝ] TangentSpace I p} (hA : HasMFDerivAt I I φ^[k] p A)
    (hdet : LinearMap.det (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) = 1)
    (hφ : ∀ j < k, ContinuousAt φ (φ^[j] p)) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (horb : ∀ j, 0 < j → j < k → φ^[j] p ∉ U) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k * n] p := by
  obtain ⟨L, hL⟩ :=
    hσ.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup hE hU hpU
  exact exists_forall_isNondegenerateFixedPt_iterate_comp (· ∈ SmoothForm.compactHamiltonianGroup σ)
    hk hp hA hdet hφ horb L hL

/-- A smooth Hamiltonian on `ℂ` vanishing at distance at least `r` from `0`, with the closed disc of
radius `r` inside the target of a Darboux chart `κ` to `ℂ`, has a time-one map that is, read
through `κ`, an element of `Ham_c(M, σ)` equal to the identity outside the preimage of that disc. -/
private theorem exists_mem_compactHamiltonianGroup_of_forall_le_norm [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞}
    (hκσ : ∀ x ∈ κ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdComplexSymplecticForm (mvfderiv I κ x v) (mvfderiv I κ x w))
    {r : ℝ} (hr : Metric.closedBall (0 : ℂ) r ⊆ κ.target) {H : ℂ → ℝ} (hHc : ContDiff ℝ ∞ H)
    (hHs : HasCompactSupport H) (hH0 : ∀ w, r ≤ ‖w‖ → H w = 0) {K : NNReal}
    (hX : LipschitzWith K (stdComplexSymplecticForm.hamiltonianVectorField H)) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∀ x ∉ κ.symm '' Metric.closedBall 0 r, Φ x = x) ∧
        ∀ x ∈ κ.source, Φ x = κ.symm (stdComplexSymplecticForm.hamiltonianFlow H hX 1 (κ x)) := by
  have hHB : tsupport H ⊆ Metric.closedBall 0 r := closure_minimal (fun w hw ↦ by
    by_contra hwB
    exact hw (hH0 w (by simpa [mem_closedBall_zero_iff] using (not_le.1 (by simpa using hwB)).le)))
    Metric.isClosed_closedBall
  obtain ⟨Φ, hΦ, hΦS, hΦκ⟩ :=
    hσ.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow hκσ hHc hHs (hHB.trans hr) hX 1
  exact ⟨Φ, hΦ, fun x hx ↦ hΦS x fun h ↦ hx (image_mono hHB h), hΦκ⟩

/-- **Small Hamiltonian twists in a chart.** On a boundaryless symplectic surface, for a point `p`
and an open neighbourhood `U` of `p`, there are an identification `L'` of `T_p M` with `ℂ`, a smooth
chart `κ` with values in the model space `E` and a compact set `L ⊆ U` inside its source such
that, for every `ε > 0` and every small enough angle `θ > 0`, some element `Φ` of `Ham_c(M, σ)`, the
identity outside `L` and read through `κ` as a map `ψ` within `ε` of the identity in value and
derivative, fixes `p` and has derivative at `p` the rotation by `θ` read through `L'`. It is the
time-one map of a radial Hamiltonian in Darboux coordinates at `p`
(`TauCeti.exists_hamiltonianFlow_eventuallyEq_rotation`), read in `E` through a linear isomorphism
with `ℂ`. -/
private theorem exists_forall_exists_mem_compactHamiltonianGroup_hasMFDerivAt
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2)
    {p : M} {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ (L' : TangentSpace I p ≃L[ℝ] ℂ) (κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (L : Set M),
      IsCompact L ∧ L ⊆ U ∧ L ⊆ κ.source ∧ ∀ ε > 0, ∃ δ > 0, ∀ θ : ℝ, 0 < θ → θ < δ →
        ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, ∃ ψ : E → E,
          (∀ x ∉ L, Φ x = x) ∧ (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) ∧
          (∀ z, ‖ψ z - z‖ ≤ ε) ∧ (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ E‖ ≤ ε) ∧
          Φ p = p ∧ HasMFDerivAt I I Φ p ((L'.symm : ℂ →L[ℝ] TangentSpace I p).comp
            ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
              (L' : TangentSpace I p →L[ℝ] ℂ))) := by
  have hfr : finrank ℝ ℂ = finrank ℝ E := by rw [Complex.finrank_real_complex, hE]
  -- Darboux coordinates `κ'` at `p`, with values in `ℂ` and its standard area form.
  obtain ⟨κ', hpκ, hκp, hκσ⟩ :=
    hσ.exists_darbouxChart_of_symplecticForm_of_finrank_eq hfr stdComplexSymplecticForm p
  obtain ⟨ρ, hρ, hρV, L', hL'⟩ := κ'.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation
    (ContinuousLinearEquiv.refl ℝ ℂ) hpκ hκp hU hpU
  simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl', id_eq] at hρV hL'
  obtain ⟨C, hC⟩ := exists_hamiltonianFlow_eventuallyEq_rotation (ι := Unit) (p := fun _ ↦ 0)
    (half_pos hρ) (Subsingleton.pairwise)
  -- The chart `κ = e ∘ κ'` with values in `E`, and the compact set `L` over the disc `B` of radius
  -- `ρ / 2`.
  set e : ℂ ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hfr
  set κ := κ'.trans (e.toPartialDiffeomorph (n := ∞))
  have hκs : κ.source = κ'.source := κ'.trans_toPartialDiffeomorph_source e
  set B : Set ℂ := Metric.closedBall 0 (ρ / 2)
  have hBρ (z : ℂ) (hz : z ∈ B) : ‖z‖ < ρ := (mem_closedBall_zero_iff.1 hz).trans_lt (by linarith)
  have hBt : B ⊆ κ'.target := fun z hz ↦ (hρV z (hBρ z hz)).1
  set L := κ'.symm '' B
  have hLc : IsCompact L :=
    (isCompact_closedBall _ _).image_of_continuousOn (κ'.symm.contMDiffOn.continuousOn.mono hBt)
  refine ⟨L', κ, L, hLc, image_subset_iff.2 fun z hz ↦ (hρV z (hBρ z hz)).2,
    hκs ▸ image_subset_iff.2 fun z hz ↦ κ'.map_target (hBt hz), fun ε hε ↦ ?_⟩
  -- Angles below `δ` make the twist, read through `e`, `ε`-close to the identity.
  have hsmall : ∀ᶠ D in 𝓝 (0 : ℝ), ‖(e : ℂ →L[ℝ] E)‖ * (C * D * (ρ / 2)) < ε ∧
      ‖(e : ℂ →L[ℝ] E)‖ * ‖(e.symm : E →L[ℝ] ℂ)‖ * (Real.exp (C * D) - 1) < ε := by
    have h₁ : Continuous fun D : ℝ ↦ ‖(e : ℂ →L[ℝ] E)‖ * (C * D * (ρ / 2)) := by fun_prop
    have h₂ : Continuous fun D : ℝ ↦
        ‖(e : ℂ →L[ℝ] E)‖ * ‖(e.symm : E →L[ℝ] ℂ)‖ * (Real.exp (C * D) - 1) := by fun_prop
    exact (h₁.continuousAt.eventually_lt continuousAt_const (by simpa using hε)).and
      (h₂.continuousAt.eventually_lt continuousAt_const (by simpa using hε))
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨δ, hδ, fun θ hθ0 hθδ ↦ ?_⟩
  obtain ⟨hθ₁, hθ₂⟩ := hδP (show dist θ 0 < δ by
    rwa [dist_zero_right, Real.norm_of_nonneg hθ0.le])
  obtain ⟨H, hHc, hHs, hH0, ⟨K, hX⟩, hψ⟩ := hC fun _ ↦ θ
  obtain ⟨hrot, -, hbd⟩ := hψ hX
  obtain ⟨hdisp, hderiv⟩ := hbd θ hθ0.le fun _ ↦ (abs_of_pos hθ0).le
  -- The Hamiltonian vanishes off `B`, so its flow is an element `Φ` of `Ham_c(M, σ)`.
  obtain ⟨Φ, hΦ, hΦL, hΦκ⟩ := exists_mem_compactHamiltonianGroup_of_forall_le_norm hσ hκσ hBt hHc
    hHs (fun w hw ↦ hH0 w fun _ ↦ by simpa using hw) hX
  set ψ₀ := stdComplexSymplecticForm.hamiltonianFlow H hX 1
  -- Near `p` the twist is the rotation by `θ` in the coordinates `κ'`.
  have hΦrot : ⇑Φ =ᶠ[𝓝 p] fun x ↦ κ'.symm (exp (θ * Complex.I) * κ' x) := by
    filter_upwards [κ'.open_source.mem_nhds hpκ,
      (hκp ▸ (κ'.continuousAt hpκ).tendsto : Tendsto κ' (𝓝 p) (𝓝 0)).eventually (hrot ())]
      with x hx hxr
    simp [hΦκ x hx, ψ₀, hxr, mul_comm]
  refine ⟨Φ, hΦ, ⇑e ∘ ψ₀ ∘ ⇑e.symm, hΦL,
    fun x hx ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, hL' θ Φ hΦrot⟩
  · rw [hκs] at hx
    rw [hΦκ x hx]
    simp [κ]
  · exact (e.norm_apply_apply_symm_sub_le (fun w ↦ by simpa using hdisp w) z).trans hθ₁.le
  · refine (e.norm_fderiv_comp_comp_symm_sub_id_le hderiv z).trans ?_
    nlinarith [hθ₂]

/-- **A small Hamiltonian twist in a chart makes a periodic orbit nondegenerate in all
iterates.** Let `(M, σ)` be a boundaryless symplectic surface, `p` a periodic point of period
`k > 0` of a map `φ`, continuous along the orbit, whose linearized return map `A` has determinant
one, and `U` an open neighbourhood of `p` containing no other point of the orbit. There are a
smooth chart `κ` of `M` with values in the model space `E` and a compact set `L ⊆ U` inside its
source such that, for every `ε > 0`, some element `Φ` of the compactly supported Hamiltonian
group `Ham_c(M, σ)` (`TauCeti.SmoothForm.compactHamiltonianGroup`), the identity outside `L` and
read through `κ` as a map `ψ` of `E` within `ε` of the identity in value and derivative, fixes `p`
and makes `p` a nondegenerate fixed point of `(φ ∘ Φ)^[k * n]` for every `n > 0`.

The chart and the compact set are chosen before `ε`, so the smallness of the twist can be measured
against any finitely many conditions that hold for perturbations small enough in this chart, such
as properties stable under perturbations in charts (`TauCeti.IsStableUnderChartPerturbation`).
The twist rotates a small disc about `p` in Darboux coordinates by an angle `θ` outside the
countable set of angles that leave the orbit degenerate
(`TauCeti.exists_countable_forall_isNondegenerateFixedPt_iterate_comp`), with `θ` so small that the
twist is `ε`-close to the identity. -/
theorem IsSymplectic.exists_partialDiffeomorph_forall_exists_mem_compactHamiltonianGroup
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (hE : finrank ℝ E = 2) {φ : M → M} {p : M} {k : ℕ} (hk : 0 < k) (hp : φ^[k] p = p)
    {A : TangentSpace I p →L[ℝ] TangentSpace I p} (hA : HasMFDerivAt I I φ^[k] p A)
    (hdet : LinearMap.det (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) = 1)
    (hφ : ∀ j < k, ContinuousAt φ (φ^[j] p)) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (horb : ∀ j, 0 < j → j < k → φ^[j] p ∉ U) :
    ∃ (κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (L : Set M), IsCompact L ∧ L ⊆ U ∧
      L ⊆ κ.source ∧ ∀ ε > 0, ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, ∃ ψ : E → E,
        (∀ x ∉ L, Φ x = x) ∧ (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) ∧
        (∀ z, ‖ψ z - z‖ ≤ ε) ∧ (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ E‖ ≤ ε) ∧
        Φ p = p ∧ ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k * n] p := by
  obtain ⟨L', κ, L, hLc, hLU, hLκ, htw⟩ :=
    exists_forall_exists_mem_compactHamiltonianGroup_hasMFDerivAt hσ hE hU hpU
  -- The angles leaving the orbit degenerate are countably many.
  obtain ⟨S, hS, hSn⟩ := exists_countable_forall_isNondegenerateFixedPt_iterate_comp hk hp hA hdet
    hφ L'
  refine ⟨κ, L, hLc, hLU, hLκ, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδtw⟩ := htw ε hε
  obtain ⟨θ, hθS, hθ0, hθδ⟩ := (hS.dense_compl ℝ).exists_between hδ
  obtain ⟨Φ, hΦ, ψ, hΦL, hΦκ, h₀, h₁, hΦp, hΦd⟩ := hδtw θ hθ0 hθδ
  -- The twist is the identity near the other points of the orbit, which lie outside `L`.
  refine ⟨Φ, hΦ, ψ, hΦL, hΦκ, h₀, h₁, hΦp, hSn θ hθS Φ hΦp (fun j hj hjk ↦ ?_) hΦd⟩
  exact eventually_of_mem (hLc.isClosed.isOpen_compl.mem_nhds fun h ↦ horb j hj hjk (hLU h)) hΦL

/-- The inductive step of
`IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate`. Let `O`
be a finite set of orbit points and `Φt ∈ Ham_c(M, σ)` fix `O`, be supported away from the points
of `O` other than the `p i`, `i ∈ t`, and make the orbits of these `p i` nondegenerate. If `a ∉ t`
indexes a periodic point whose orbit lies in `O` and avoids the `p i`, `i ∈ t`, and their orbits
avoid `p a`, then a twist at `p a` composed with `Φt` makes the orbits of the `p i`,
`i ∈ insert a t`, nondegenerate. -/
private theorem exists_mul_mem_compactHamiltonianGroup_insert [DecidableEq M] {ι : Type*}
    [DecidableEq ι] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2)
    {φ : M → M} {p : ι → M} {k : ι → ℕ} {O : Finset M} {t : Finset ι} {a : ι} {U : Set M}
    (hU : IsOpen U) (haU : p a ∈ U) (hk : 0 < k a) (hp : φ^[k a] (p a) = p a)
    {A : TangentSpace I (p a) →L[ℝ] TangentSpace I (p a)} (hA : HasMFDerivAt I I φ^[k a] (p a) A)
    (hdet : LinearMap.det (A : TangentSpace I (p a) →ₗ[ℝ] TangentSpace I (p a)) = 1)
    (hmin : ∀ j, 0 < j → j < k a → φ^[j] (p a) ≠ p a)
    (hφ : ∀ i ∈ insert a t, ∀ j, ContinuousAt φ (φ^[j] (p i)))
    (hOa : ∀ j, φ^[j] (p a) ∈ O \ t.image p) (hOt : ∀ i ∈ t, ∀ j, φ^[j] (p i) ∈ O.erase (p a))
    {Φt : M ≃ₘ⟮I, I⟯ M} (hΦt : Φt ∈ SmoothForm.compactHamiltonianGroup σ) {Kt : Set M}
    (hKt : IsCompact Kt) (hKtU : Kt ⊆ U \ ↑(O \ t.image p)) (hΦtK : ∀ x ∉ Kt, Φt x = x)
    (hΦtO : ∀ x ∈ O, Φt x = x)
    (hΦt_nd : ∀ i ∈ t, ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φt)^[k i * n] (p i)) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U \ ↑(O \ (insert a t).image p) ∧ ∀ x ∉ K, Φ x = x) ∧
      (∀ x ∈ O, Φ x = x) ∧
      ∀ i ∈ insert a t, ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k i * n] (p i) := by
  have ha : a ∈ insert a t := Finset.mem_insert_self a t
  have hO (i) (hi : i ∈ insert a t) (j : ℕ) : φ^[j] (p i) ∈ O := by
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(Finset.mem_sdiff.1 (hOa j)).1, Finset.mem_of_mem_erase (hOt i hi j)]
  -- `Φt` fixes `O`, so the orbits of `φ ∘ Φt` through the `p i` are those of `φ`.
  have horb (i) (hi : i ∈ insert a t) (j : ℕ) : (φ ∘ Φt)^[j] (p i) = φ^[j] (p i) :=
    Function.iterate_comp_apply_eq_of_forall_apply_iterate_eq fun l _ ↦ hΦtO _ (hO i hi l)
  have hcont (i) (hi : i ∈ insert a t) (j : ℕ) :
      ContinuousAt (φ ∘ Φt) ((φ ∘ Φt)^[j] (p i)) := by
    rw [horb i hi]
    exact (hφ i hi j).comp_of_eq Φt.continuous.continuousAt (hΦtO _ (hO i hi j))
  -- Near the orbit of `p a`, `Φt` is the identity, so the return map of `p a` is unchanged.
  have hA' : HasMFDerivAt I I (φ ∘ Φt)^[k a] (p a) A := hA.congr_of_eventuallyEq <|
    Function.iterate_comp_eventuallyEq_iterate (fun j _ ↦ hφ a ha j) fun j _ ↦
      eventually_of_mem (hKt.isClosed.isOpen_compl.mem_nhds fun h ↦ (hKtU h).2 (hOa j)) hΦtK
  -- A twist at `p a`, supported away from the other points of `O`.
  obtain ⟨Φa, hΦa, ⟨Ka, hKa, hKaU, hΦaK⟩, hΦa_a, hΦa_nd⟩ :=
    hσ.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate hE hk
      (by rw [horb a ha]; exact hp) hA' hdet (fun j _ ↦ hcont a ha j)
      (hU.sdiff (O.erase (p a)).finite_toSet.isClosed) ⟨haU, by simp⟩ fun j hj hjk h ↦ h.2 <| by
        rw [horb a ha]
        exact Finset.mem_erase.2 ⟨hmin j hj hjk, hO a ha j⟩
  have hΦa_id {x} (hx : x ∈ O.erase (p a)) : ⇑Φa =ᶠ[𝓝 x] id :=
    eventually_of_mem (hKa.isClosed.isOpen_compl.mem_nhds fun h ↦ (hKaU h).2 hx) hΦaK
  have hΦa_O {x} (hx : x ∈ O) : Φa x = x := by
    by_cases hxa : x = p a
    · rw [hxa, hΦa_a]
    · exact (hΦa_id (Finset.mem_erase.2 ⟨hxa, hx⟩)).eq_of_nhds
  -- The points of `O` left free by the new support avoid `p a` and the `p i`, `i ∈ t`.
  have hsub_t : O \ (insert a t).image p ⊆ O \ t.image p :=
    Finset.sdiff_subset_sdiff le_rfl (Finset.image_subset_image (Finset.subset_insert a t))
  have hsub_a : O \ (insert a t).image p ⊆ O.erase (p a) := fun x hx ↦ Finset.mem_erase.2
    ⟨fun e ↦ (Finset.mem_sdiff.1 hx).2 (e ▸ Finset.mem_image_of_mem p ha), Finset.sdiff_subset hx⟩
  refine ⟨Φt * Φa, mul_mem hΦt hΦa, ⟨Kt ∪ Ka, hKt.union hKa, union_subset
    (fun x hx ↦ ⟨(hKtU hx).1, fun h ↦ (hKtU hx).2 (hsub_t h)⟩)
    (fun x hx ↦ ⟨(hKaU hx).1, fun h ↦ (hKaU hx).2 (hsub_a h)⟩), fun x hx ↦ ?_⟩,
    fun x hx ↦ ?_, fun i hi n hn ↦ ?_⟩
  · rw [mem_union, not_or] at hx
    rw [Diffeomorph.mul_apply, hΦaK x hx.2, hΦtK x hx.1]
  · rw [Diffeomorph.mul_apply, hΦa_O hx, hΦtO x hx]
  · rw [Diffeomorph.coe_mul, ← Function.comp_assoc]
    rcases Finset.mem_insert.1 hi with rfl | hit
    · exact hΦa_nd n hn
    -- Near the orbit of `p i`, `i ∈ t`, which avoids `p a`, `Φa` is the identity.
    refine (hΦt_nd i hit n hn).congr_of_eventuallyEq <|
      Function.iterate_comp_eventuallyEq_iterate (fun j _ ↦ hcont i hi j) fun j _ ↦ ?_
    rw [horb i hi]
    exact hΦa_id (hOt i hit j)

/-- **Making finitely many periodic orbits nondegenerate at once.** Let `(M, σ)` be a boundaryless
Hausdorff symplectic surface, `φ : M → M` a map and `p i` finitely many periodic points of `φ`,
of periods `k i > 0`. The only orbit point `φ^[j] (p i')`, `j < k i'`, equal to some `p i` is
`p i'` itself, at `j = 0`: the `p i` lie on pairwise distinct orbits, of least periods `k i`.
Suppose that each linearized return map, the derivative of `φ^[k i]` at `p i`, has determinant
one, as for an area-preserving map, that `φ` is continuous along the orbits, and let `U` be an
open set containing the `p i`. Then some element `Φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)`, fixing every point outside a compact subset of `U`, fixes the points of these
orbits and makes all of them nondegenerate in all iterates: each `p i` is a nondegenerate fixed
point of `(φ ∘ Φ)^[k i * n]` for every `n > 0`. Since `Φ` fixes the orbits, they are also the
orbits of `φ ∘ Φ` (`Function.iterate_comp_apply_eq_of_forall_apply_iterate_eq`).

`Φ` is a product of Hamiltonian twists at the points `p i`
(`IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate`), each supported
away from the other orbit points, so that it changes the linearized return map of its own orbit
only. This is the surface counterpart of
`TauCeti.exists_hamiltonianFlow_forall_det_one_sub_pow_ne_zero_of_finite` on `ℂ`, without its
`C¹` bounds. -/
theorem IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2) {ι : Type*} [Finite ι]
    {φ : M → M} {p : ι → M} {k : ι → ℕ} (hk : ∀ i, 0 < k i) (hp : ∀ i, φ^[k i] (p i) = p i)
    (hdet : ∀ i, ∃ A : TangentSpace I (p i) →L[ℝ] TangentSpace I (p i),
      HasMFDerivAt I I φ^[k i] (p i) A ∧
        LinearMap.det (A : TangentSpace I (p i) →ₗ[ℝ] TangentSpace I (p i)) = 1)
    (hφ : ∀ i, ∀ j < k i, ContinuousAt φ (φ^[j] (p i)))
    (horb : ∀ i i' j, j < k i' → (0 < j ∨ i' ≠ i) → φ^[j] (p i') ≠ p i)
    {U : Set M} (hU : IsOpen U) (hpU : ∀ i, p i ∈ U) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ (∀ i j, Φ (φ^[j] (p i)) = φ^[j] (p i)) ∧
      ∀ i n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k i * n] (p i) := by
  classical
  have := Fintype.ofFinite ι
  -- The finite set `O` of the points of the orbits.
  set O : Finset M := Finset.univ.biUnion fun i ↦ (Finset.range (k i)).image fun j ↦ φ^[j] (p i)
  have hmod (i) (j : ℕ) : φ^[j] (p i) = φ^[j % k i] (p i) :=
    (IsPeriodicPt.iterate_mod_apply (hp i) j).symm
  have hO (i) (j : ℕ) : φ^[j] (p i) ∈ O := by
    rw [hmod i]
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ (hk i)))⟩
  have hφ' (i) (j : ℕ) : ContinuousAt φ (φ^[j] (p i)) := by
    rw [hmod i]
    exact hφ i _ (Nat.mod_lt _ (hk i))
  have hdisj {i i'} (h : i' ≠ i) (j : ℕ) : φ^[j] (p i') ≠ p i := by
    rw [hmod i']
    exact horb i i' _ (Nat.mod_lt _ (hk i')) (Or.inr h)
  -- Twist at the points `p i`, `i ∈ t`, one at a time, away from the other points of `O`.
  suffices h : ∀ t : Finset ι, ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U \ ↑(O \ t.image p) ∧ ∀ x ∉ K, Φ x = x) ∧ (∀ x ∈ O, Φ x = x) ∧
      ∀ i ∈ t, ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k i * n] (p i) by
    obtain ⟨Φ, hΦ, ⟨K, hK, hKU, hΦK⟩, hΦO, hnd⟩ := h Finset.univ
    exact ⟨Φ, hΦ, ⟨K, hK, hKU.trans sdiff_subset, hΦK⟩, fun i j ↦ hΦO _ (hO i j),
      fun i ↦ hnd i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl,
      by simp⟩
  | insert a t hat ih =>
    obtain ⟨Φt, hΦt, ⟨Kt, hKt, hKtU, hΦtK⟩, hΦtO, hΦt_nd⟩ := ih
    obtain ⟨A, hA, hdetA⟩ := hdet a
    refine exists_mul_mem_compactHamiltonianGroup_insert hσ hE hU (hpU a) (hk a) (hp a) hA hdetA
      (fun j hj hjk ↦ horb a a j hjk (Or.inl hj)) (fun i _ ↦ hφ' i) (fun j ↦ ?_)
      (fun i hi j ↦ Finset.mem_erase.2 ⟨hdisj (ne_of_mem_of_not_mem hi hat) j, hO i j⟩)
      hΦt hKt hKtU hΦtK hΦtO hΦt_nd
    refine Finset.mem_sdiff.2 ⟨hO a j, fun h ↦ ?_⟩
    obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 h
    exact hdisj (fun e : a = i ↦ hat (e ▸ hi)) j hia.symm

end SmoothTwoForm

end TauCeti
