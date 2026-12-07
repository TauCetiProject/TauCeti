/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Stokes.LocalIdentities
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.MeasureTheory.Constructions.Pi.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary work and Lorentz reciprocity on coordinate boxes

`boxBoundaryWork` is the existing oriented `TauCeti.boxBoundarySum` applied to the work flux
`σ(u,p) v`. Its face formula pairs the comparison velocity with the front traction `σ eᵢ`
and subtracts the pairing with the same coordinate traction on the back face, whose outward
normal is `-eᵢ`.

The box work identity integrates the local stress identity by Mathlib's divergence theorem.
The comparison velocity can be any `C¹` field. For a single incompressible solution,
`boxBoundaryWork_dissipation` identifies total work with the integrated strain contraction, and
`boxBoundaryWork_dissipation_nonneg` gives its sign for nonnegative viscosity.
For two incompressible solutions with the same viscosity, the box work identity gives Lorentz
reciprocity with body forces. The velocities and pressures have
the required regularity at every point of the closed box, and the equations hold in its interior.
The results allow degenerate boxes. A constant pressure shift changes boundary work by a
multiple of the total comparison flux.

`boxBoundaryWork_sub_eq_boxBoundarySum_reciprocalFlux` identifies the difference of the two
work integrals with the boundary flux of the reciprocal field. The stress-gradient pairing,
strain-pressure work and work-flux divergence are integrable on arbitrary compact sets.

## References

* Sangtae Kim and Seppo J. Karrila, *Microhydrodynamics: Principles and Selected Applications*,
  Butterworth–Heinemann, 1991, §2.2–2.3.
* `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`, Mathlib's box divergence
  theorem.
-/

public section

open Matrix MeasureTheory Set TauCeti.PDE
open scoped Topology

namespace TauCeti.Stokes

variable {n : ℕ}

/-- Work of the stress of `(u,p)` against the comparison field `v` on the oriented boundary
of a coordinate box. -/
noncomputable def boxBoundaryWork (a b : Fin (n + 1) → ℝ) (μ : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) : ℝ :=
  boxBoundarySum a b fun i x ↦ (stress μ u p x *ᵥ v x) i

/-- Boundary work is the existing box boundary flux of the work flux. -/
theorem boxBoundaryWork_eq_boxBoundarySum (a b : Fin (n + 1) → ℝ) (μ : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    boxBoundaryWork a b μ u p v =
      boxBoundarySum a b (fun i x ↦ (stress μ u p x *ᵥ v x) i) := (rfl)

/-- The boundary flux of the reciprocal field is the difference of the two boundary works. -/
theorem boxBoundaryWork_sub_eq_boxBoundarySum_reciprocalFlux {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) (μ : ℝ) {u v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p q : (Fin (n + 1) → ℝ) → ℝ}
    (huv : ContinuousOn (fun x ↦ stress μ u p x *ᵥ v x) (Icc a b))
    (hvu : ContinuousOn (fun x ↦ stress μ v q x *ᵥ u x) (Icc a b)) :
    boxBoundaryWork a b μ u p v - boxBoundaryWork a b μ v q u =
      boxBoundarySum a b (fun i x ↦ reciprocalFlux μ u p v q x i) := by
  have hadd := boxBoundarySum_add_of_continuousOn hab
    (F := fun i x ↦ (stress μ u p x *ᵥ v x) i)
    (G := fun i x ↦ -(stress μ v q x *ᵥ u x) i)
    (fun i ↦ (continuous_apply i).comp_continuousOn huv)
    (fun i ↦ ((continuous_apply i).comp_continuousOn hvu).neg)
  simpa only [boxBoundaryWork_eq_boxBoundarySum, reciprocalFlux_eq_sub, Pi.sub_apply,
    sub_eq_add_neg, boxBoundarySum_neg] using hadd.symm

/-- The coordinate component of the work flux is the pairing with the coordinate traction. -/
private theorem stress_mulVec_apply_eq_dotProduct (μ : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (stress μ u p x *ᵥ v x) i = v x ⬝ᵥ (stress μ u p x *ᵥ Pi.single i 1) := by
  rw [← dotProduct_single_one (stress μ u p x *ᵥ v x) i, stress_mulVec_dotProduct]

/-- Opposing face formula for boundary work. The minus sign on the back face is its outward
normal orientation. -/
theorem boxBoundaryWork_eq_sum_faceIntegrals (a b : Fin (n + 1) → ℝ) (μ : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    boxBoundaryWork a b μ u p v =
      ∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        v (i.insertNth (b i) y) ⬝ᵥ
          (stress μ u p (i.insertNth (b i) y) *ᵥ Pi.single i 1)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          v (i.insertNth (a i) y) ⬝ᵥ
            (stress μ u p (i.insertNth (a i) y) *ᵥ Pi.single i 1)) := by
  simp only [boxBoundaryWork_eq_boxBoundarySum, boxBoundarySum_def,
    stress_mulVec_apply_eq_dotProduct]

/-- All coordinate traction pairings are integrable on every closed coordinate slice of the
box. The pressure and the comparison field only need continuity. -/
theorem integrableOn_dotProduct_stress_mulVec_insertNth {a b : Fin (n + 1) → ℝ} (μ : ℝ)
    {u v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hp : ContinuousOn p (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (i : Fin (n + 1)) {c : ℝ} (hc : c ∈ Icc (a i) (b i)) :
    IntegrableOn (fun y ↦ v (i.insertNth c y) ⬝ᵥ
      (stress μ u p (i.insertNth c y) *ᵥ Pi.single i 1))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
  simp_rw [← stress_mulVec_apply_eq_dotProduct]
  exact ((continuous_apply i).comp_continuousOn
    (continuousOn_stress_mulVec μ hu hp hv)).integrableOn_insertNth_Icc (μ := volume) i hc

section Compact

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)}
  {ρ : Measure (ι → ℝ)} [IsFiniteMeasureOnCompacts ρ]
  {u v : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ}

/-- The trace pairing of the stress with the comparison velocity gradient is integrable on a
compact set for `C¹` velocities and continuous pressure. -/
theorem integrableOn_trace_transpose_stress_mul_velocityGradient (hs : IsCompact s) (μ : ℝ)
    (hu : ∀ x ∈ s, ContDiffAt ℝ 1 u x) (hp : ContinuousOn p s)
    (hv : ∀ x ∈ s, ContDiffAt ℝ 1 v x) :
    IntegrableOn (fun x ↦ ((stress μ u p x)ᵀ * velocityGradient v x).trace) s ρ := by
  have hc : ContinuousOn (fun x ↦ ((stress μ u p x)ᵀ * velocityGradient v x).trace)
      s := continuousOn_iff_continuous_domRestrict.mpr
    (((continuousOn_stress μ hu hp).domRestrict.matrix_transpose).matrix_mul
      (continuousOn_velocityGradient hv).domRestrict).matrix_trace
  exact hc.integrableOn_compact hs

/-- The strain-pressure work density is integrable on a compact set for `C¹` velocities
and continuous pressure. -/
theorem integrableOn_two_mul_trace_sub_mul_trace_velocityGradient (hs : IsCompact s) (μ : ℝ)
    (hu : ∀ x ∈ s, ContDiffAt ℝ 1 u x) (hp : ContinuousOn p s)
    (hv : ∀ x ∈ s, ContDiffAt ℝ 1 v x) :
    IntegrableOn (fun x ↦ 2 * μ * ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
      coefficientSymmetricPart (velocityGradient v x)).trace -
        p x * (velocityGradient v x).trace) s ρ := by
  simpa only [stress_def, trace_transpose_newtonianStress_mul] using
    integrableOn_trace_transpose_stress_mul_velocityGradient (ρ := ρ) hs μ hu hp hv

/-- The divergence of the work flux is integrable on a compact set for a `C²` velocity,
`C¹` pressure and `C¹` comparison field. -/
theorem integrableOn_trace_velocityGradient_stress_mulVec (hs : IsCompact s) (μ : ℝ)
    (hu : ∀ x ∈ s, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ s, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ s, ContDiffAt ℝ 1 v x) :
    IntegrableOn (fun x ↦ (velocityGradient (fun y ↦ stress μ u p y *ᵥ v y) x).trace) s ρ := by
  simpa only [trace_velocityGradient] using
    (continuousOn_trace_fderiv fun x hx ↦ contDiffAt_stress_mulVec μ (hu x hx) (hp x hx)
      (hv x hx)).integrableOn_compact (μ := ρ) hs

end Compact

private theorem ae_trace_velocityGradient_stress_mulVec {a b : Fin (n + 1) → ℝ} (μ : ℝ)
    {u v f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (hm : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)),
      stressDivergence (stress μ u p) x + f x = 0) :
    (fun x ↦ (velocityGradient (fun y ↦ stress μ u p y *ᵥ v y) x).trace) =ᵐ[
      volume.restrict (Icc a b)] (fun x ↦ 2 * μ *
        ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
          coefficientSymmetricPart (velocityGradient v x)).trace -
        p x * (velocityGradient v x).trace - v x ⬝ᵥ f x) := by
  refine ae_restrict_Icc_mem_pi_Ioo.mono fun x hx ↦ ?_
  have hxc := Ioo_subset_Icc_self (Set.pi_univ_Ioo_subset a b hx)
  exact trace_velocityGradient_stress_mulVec_of_stressDivergence_add_eq_zero μ
    ((hu x hxc).fderiv_right (m := 1) le_rfl |>.differentiableAt one_ne_zero)
    ((hp x hxc).differentiableAt one_ne_zero) ((hv x hxc).differentiableAt one_ne_zero) (hm x hx)

/-- The body-force work is integrable for any force satisfying the momentum equation in the box
interior. Its pairing agrees almost everywhere with a difference of continuous densities. -/
theorem integrableOn_dotProduct_of_stressDivergence_add_eq_zero {a b : Fin (n + 1) → ℝ} (μ : ℝ)
    {u v f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (hm : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)),
      stressDivergence (stress μ u p) x + f x = 0) :
    IntegrableOn (fun x ↦ v x ⬝ᵥ f x) (Icc a b) := by
  have hi := integrableOn_two_mul_trace_sub_mul_trace_velocityGradient
    (ρ := volume) isCompact_Icc μ
    (fun x hx ↦ (hu x hx).of_le (by norm_num))
    (fun x hx ↦ (hp x hx).continuousAt.continuousWithinAt) hv
  have hd := integrableOn_trace_velocityGradient_stress_mulVec (ρ := volume) isCompact_Icc μ
    hu hp hv
  refine (hi.sub hd).congr ((ae_trace_velocityGradient_stress_mulVec μ hu hp hv hm).mono ?_)
  intro x hx
  simp only [Pi.sub_apply]
  dsimp only at hx ⊢
  linarith

/-- **Box work identity.** Integrating the momentum equation against any `C¹` comparison field
gives the boundary work plus body-force work as the strain-pressure work. -/
theorem boxBoundaryWork_add_setIntegral_dotProduct {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (μ : ℝ)
    {u v f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (hm : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)),
      stressDivergence (stress μ u p) x + f x = 0) :
    boxBoundaryWork a b μ u p v + (∫ x in Icc a b, v x ⬝ᵥ f x) =
      ∫ x in Icc a b, 2 * μ *
        ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
          coefficientSymmetricPart (velocityGradient v x)).trace -
        p x * (velocityGradient v x).trace := by
  have hflux : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun y ↦ stress μ u p y *ᵥ v y) x :=
    fun x hx ↦ contDiffAt_stress_mulVec μ (hu x hx) (hp x hx) (hv x hx)
  have hc := continuousOn_stress_mulVec μ (fun x hx ↦ (hu x hx).of_le (by norm_num))
    (fun x hx ↦ (hp x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt)
  have hdiv := integrableOn_trace_velocityGradient_stress_mulVec (ρ := volume) isCompact_Icc μ
    hu hp hv
  simp only [trace_velocityGradient_eq_sum] at hdiv
  have hd := integral_divergence_eq_boxBoundarySum hab countable_empty
    (continuousOn_pi.1 hc)
    (fun x hx ↦ hasFDerivAt_pi'.1
      ((hflux x (Ioo_subset_Icc_self (Set.pi_univ_Ioo_subset a b hx.1))).differentiableAt
        one_ne_zero).hasFDerivAt) hdiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ← trace_velocityGradient_eq_sum] at hd
  have hi := integrableOn_two_mul_trace_sub_mul_trace_velocityGradient
    (ρ := volume) isCompact_Icc μ
    (fun x hx ↦ (hu x hx).of_le (by norm_num))
    (fun x hx ↦ (hp x hx).continuousAt.continuousWithinAt) hv
  rw [integral_congr_ae (ae_trace_velocityGradient_stress_mulVec μ hu hp hv hm), integral_sub
    hi (integrableOn_dotProduct_of_stressDivergence_add_eq_zero μ hu hp hv hm)] at hd
  rw [boxBoundaryWork_eq_boxBoundarySum]
  linarith

/-- The box work identity with zero body force against an arbitrary `C¹` comparison field. -/
theorem boxBoundaryWork_eq_setIntegral_of_stressDivergence_eq_zero {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) (μ : ℝ)
    {u v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (hm : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)),
      stressDivergence (stress μ u p) x = 0) :
    boxBoundaryWork a b μ u p v = ∫ x in Icc a b, 2 * μ *
      ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
        coefficientSymmetricPart (velocityGradient v x)).trace -
      p x * (velocityGradient v x).trace := by
  simpa using boxBoundaryWork_add_setIntegral_dotProduct hab μ hu hp hv
    (f := 0) (fun x hx ↦ by simpa using hm x hx)

/-- For ordered box endpoints `a ≤ b`, a velocity that is `C²` at every point of the closed box,
a pressure that is `C¹` at every point of the closed box, and an incompressible Stokes solution
satisfying the Stokes equations only in the open box, boundary work plus body-force work equals
`2 * μ` times the integral of the symmetric velocity gradient contracted with itself. The identity
holds for any real viscosity. -/
theorem boxBoundaryWork_dissipation {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) {μ : ℝ}
    {u f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hsol : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), IsStokesSolutionAt μ u p f x) :
    boxBoundaryWork a b μ u p u + (∫ x in Icc a b, u x ⬝ᵥ f x) =
      2 * μ * ∫ x in Icc a b, ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
        coefficientSymmetricPart (velocityGradient u x)).trace := by
  have hu₁ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x :=
    fun x hx ↦ (hu x hx).of_le (by norm_num)
  rw [boxBoundaryWork_add_setIntegral_dotProduct hab μ hu hp hu₁
    (fun x hx ↦ (hsol x hx).stressDivergence_add_eq_zero), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_restrict_Icc_mem_pi_Ioo.mono fun x hx ↦ ?_
  simp only [(hsol x hx).trace_velocityGradient_eq_zero, mul_zero, sub_zero]

/-- For ordered box endpoints `a ≤ b`, a velocity that is `C²` at every point of the closed box,
a pressure that is `C¹` at every point of the closed box, and an incompressible Stokes solution
satisfying the Stokes equations only in the open box, the sum of boundary work and body-force work
against the solution velocity is nonnegative when the viscosity is nonnegative. -/
theorem boxBoundaryWork_dissipation_nonneg {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {μ : ℝ} (hμ : 0 ≤ μ)
    {u f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hsol : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), IsStokesSolutionAt μ u p f x) :
    0 ≤ boxBoundaryWork a b μ u p u + (∫ x in Icc a b, u x ⬝ᵥ f x) := by
  rw [boxBoundaryWork_dissipation hab hu hp hsol]
  exact mul_nonneg (mul_nonneg zero_le_two hμ)
    (integral_nonneg fun _ ↦ Matrix.trace_transpose_mul_self_nonneg _)

/-- **Lorentz reciprocity on a box.** The total traction and body-force work of two
incompressible solutions is symmetric. Both solutions have the same real viscosity. -/
theorem boxBoundaryWork_reciprocity {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (μ : ℝ)
    {u v f g : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p q : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x)
    (hq : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 q x)
    (huf : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), IsStokesSolutionAt μ u p f x)
    (hvg : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), IsStokesSolutionAt μ v q g x) :
    boxBoundaryWork a b μ u p v + (∫ x in Icc a b, v x ⬝ᵥ f x) =
      boxBoundaryWork a b μ v q u + (∫ x in Icc a b, u x ⬝ᵥ g x) := by
  rw [boxBoundaryWork_add_setIntegral_dotProduct hab μ hu hp
      (fun x hx ↦ (hv x hx).of_le (by norm_num))
      (fun x hx ↦ (huf x hx).stressDivergence_add_eq_zero),
    boxBoundaryWork_add_setIntegral_dotProduct hab μ hv hq
      (fun x hx ↦ (hu x hx).of_le (by norm_num))
      (fun x hx ↦ (hvg x hx).stressDivergence_add_eq_zero)]
  apply integral_congr_ae
  refine ae_restrict_Icc_mem_pi_Ioo.mono fun x hx ↦ ?_
  simpa only [trace_transpose_newtonianStress_mul] using
    trace_transpose_newtonianStress_mul_eq_of_trace_eq_zero μ (p x) (q x)
      (huf x hx).trace_velocityGradient_eq_zero (hvg x hx).trace_velocityGradient_eq_zero

/-- With zero body forces, the two boundary-work integrals in Lorentz reciprocity coincide. -/
theorem boxBoundaryWork_reciprocity_of_force_eq_zero {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) (μ : ℝ)
    {u v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {p q : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x)
    (hq : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 q x)
    (hu₀ : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), IsStokesSolutionAt μ u p 0 x)
    (hv₀ : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), IsStokesSolutionAt μ v q 0 x) :
    boxBoundaryWork a b μ u p v = boxBoundaryWork a b μ v q u := by
  simpa using boxBoundaryWork_reciprocity hab μ hu hp hv hq hu₀ hv₀

/-- In one dimension each face is a zero-dimensional box, so the face integrals reduce to
the oriented endpoint traction pairings. -/
theorem boxBoundaryWork_fin_one (a b : Fin 1 → ℝ) (μ : ℝ)
    (u v : (Fin 1 → ℝ) → Fin 1 → ℝ) (p : (Fin 1 → ℝ) → ℝ) :
    boxBoundaryWork a b μ u p v =
      v b ⬝ᵥ (stress μ u p b *ᵥ Pi.single 0 1) -
        v a ⬝ᵥ (stress μ u p a *ᵥ Pi.single 0 1) := by
  rw [boxBoundaryWork_eq_sum_faceIntegrals, Fin.sum_univ_one,
    Measure.volume_pi_eq_dirac Fin.elim0]
  have hm : Fin.elim0 ∈ Icc (a ∘ (0 : Fin 1).succAbove) (b ∘ (0 : Fin 1).succAbove) :=
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hi (c : Fin 1 → ℝ) : (0 : Fin 1).insertNth (c 0) Fin.elim0 = c :=
    Fin.insertNth_eq_iff.mpr ⟨rfl, Subsingleton.elim _ _⟩
  rw [setIntegral_dirac, setIntegral_dirac, ite_eq_left hm, ite_eq_left hm, hi, hi]

/-- Boundary work is additive in the comparison field whenever its two work fluxes are
continuous on the closed box. -/
theorem boxBoundaryWork_add_right {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (μ : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    {v w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hv : ContinuousOn (fun x ↦ stress μ u p x *ᵥ v x) (Icc a b))
    (hw : ContinuousOn (fun x ↦ stress μ u p x *ᵥ w x) (Icc a b)) :
    boxBoundaryWork a b μ u p (v + w) =
      boxBoundaryWork a b μ u p v + boxBoundaryWork a b μ u p w := by
  simp only [boxBoundaryWork_eq_boxBoundarySum, Pi.add_apply, mulVec_add]
  exact boxBoundarySum_add_of_continuousOn hab
    (fun i ↦ (continuous_apply i).comp_continuousOn hv)
    (fun i ↦ (continuous_apply i).comp_continuousOn hw)

/-- Scaling the comparison field scales boundary work. -/
theorem boxBoundaryWork_smul_right (a b : Fin (n + 1) → ℝ) (μ c : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    boxBoundaryWork a b μ u p (c • v) = c • boxBoundaryWork a b μ u p v := by
  simp only [boxBoundaryWork_eq_boxBoundarySum, Pi.smul_apply, mulVec_smul]
  exact boxBoundarySum_smul a b c _

/-- Boundary work is additive over a finite family of comparison fields whenever each work flux
is continuous on the closed box. -/
theorem boxBoundaryWork_finsetSum_right {κ : Type*} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (μ : ℝ) (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (p : (Fin (n + 1) → ℝ) → ℝ)
    {s : Finset κ} {v : κ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hv : ∀ k ∈ s, ContinuousOn (fun x ↦ stress μ u p x *ᵥ v k x) (Icc a b)) :
    boxBoundaryWork a b μ u p (∑ k ∈ s, v k) = ∑ k ∈ s, boxBoundaryWork a b μ u p (v k) := by
  simp only [boxBoundaryWork_eq_boxBoundarySum, Finset.sum_apply, mulVec_sum]
  exact boxBoundarySum_finsetSum_of_continuousOn hab
    fun k hk i ↦ (continuous_apply i).comp_continuousOn (hv k hk)

/-- Boundary work is additive in the velocity-pressure pair when its work fluxes are
continuous and both velocities are differentiable on the closed box. -/
theorem boxBoundaryWork_add_left {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (μ : ℝ)
    {u w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (p q : (Fin (n + 1) → ℝ) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hu : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hw : ∀ x ∈ Icc a b, DifferentiableAt ℝ w x)
    (huv : ContinuousOn (fun x ↦ stress μ u p x *ᵥ v x) (Icc a b))
    (hwv : ContinuousOn (fun x ↦ stress μ w q x *ᵥ v x) (Icc a b)) :
    boxBoundaryWork a b μ (u + w) (p + q) v =
      boxBoundaryWork a b μ u p v + boxBoundaryWork a b μ w q v := by
  simp only [boxBoundaryWork_eq_boxBoundarySum]
  calc
    _ = boxBoundarySum a b (fun i x ↦
        (stress μ u p x *ᵥ v x) i + (stress μ w q x *ᵥ v x) i) := by
      apply boxBoundarySum_congr hab
      intro i x hx
      simp only [stress_add μ p q (hu x hx) (hw x hx), add_mulVec, Pi.add_apply]
    _ = _ := boxBoundarySum_add_of_continuousOn hab
      (fun i ↦ (continuous_apply i).comp_continuousOn huv)
      (fun i ↦ (continuous_apply i).comp_continuousOn hwv)

/-- Scaling a velocity-pressure pair scales boundary work. -/
theorem boxBoundaryWork_smul_left (a b : Fin (n + 1) → ℝ) (μ c : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    boxBoundaryWork a b μ (c • u) (c • p) v = c • boxBoundaryWork a b μ u p v := by
  simp only [boxBoundaryWork_eq_boxBoundarySum, stress_const_smul, smul_mulVec, Pi.smul_apply]
  exact boxBoundarySum_smul a b c _

/-- Boundary work is additive over a finite family of velocity-pressure pairs when each velocity
is differentiable on the closed box and each work flux is continuous there. -/
theorem boxBoundaryWork_finsetSum_left {κ : Type*} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (μ : ℝ) {s : Finset κ} {u : κ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (p : κ → (Fin (n + 1) → ℝ) → ℝ) (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hu : ∀ k ∈ s, ∀ x ∈ Icc a b, DifferentiableAt ℝ (u k) x)
    (huv : ∀ k ∈ s, ContinuousOn (fun x ↦ stress μ (u k) (p k) x *ᵥ v x) (Icc a b)) :
    boxBoundaryWork a b μ (∑ k ∈ s, u k) (∑ k ∈ s, p k) v =
      ∑ k ∈ s, boxBoundaryWork a b μ (u k) (p k) v := by
  simp only [boxBoundaryWork_eq_boxBoundarySum]
  rw [← boxBoundarySum_finsetSum_of_continuousOn hab
    (F := fun k i x ↦ (stress μ (u k) (p k) x *ᵥ v x) i)
    fun k hk i ↦ (continuous_apply i).comp_continuousOn (huv k hk)]
  refine boxBoundarySum_congr hab fun i x hx ↦ ?_
  simp only [stress_finsetSum μ fun k hk ↦ hu k hk x hx, sum_mulVec, Finset.sum_apply]

/-- Boundary work against the zero comparison field vanishes. -/
@[simp]
theorem boxBoundaryWork_zero_right (a b : Fin (n + 1) → ℝ) (μ : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (p : (Fin (n + 1) → ℝ) → ℝ) :
    boxBoundaryWork a b μ u p 0 = 0 := by
  simp [boxBoundaryWork_eq_boxBoundarySum]

/-- The zero velocity-pressure pair does zero boundary work. -/
@[simp]
theorem boxBoundaryWork_zero_left (a b : Fin (n + 1) → ℝ) (μ : ℝ)
    (v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    boxBoundaryWork a b μ 0 0 v = 0 := by
  simpa using boxBoundaryWork_smul_left a b μ 0 0 0 v

/-- Constant pressure changes contribute only the constant times total comparison flux. -/
theorem boxBoundaryWork_add_pressure {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (μ c : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    {v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hwork : ContinuousOn (fun x ↦ stress μ u p x *ᵥ v x) (Icc a b))
    (hv : ContinuousOn v (Icc a b)) :
    boxBoundaryWork a b μ u (fun x ↦ p x + c) v =
      boxBoundaryWork a b μ u p v - c * boxBoundarySum a b (fun i x ↦ v x i) := by
  have hs (x : Fin (n + 1) → ℝ) :
      stress μ u (fun y ↦ p y + c) x *ᵥ v x =
        stress μ u p x *ᵥ v x + (-c) • v x := by
    rw [stress_def, newtonianStress_add_pressure, sub_mulVec, smul_mulVec, one_mulVec]
    simp only [stress_def, sub_eq_add_neg, neg_smul]
  simp only [boxBoundaryWork_eq_boxBoundarySum, hs, Pi.add_apply, Pi.smul_apply]
  have hadd := boxBoundarySum_add_of_continuousOn hab
    (F := fun i x ↦ (stress μ u p x *ᵥ v x) i)
    (G := fun i x ↦ (-c) • v x i)
    (fun i ↦ (continuous_apply i).comp_continuousOn hwork)
    (fun i ↦ ((continuous_apply i).comp_continuousOn hv).const_smul (-c))
  rw [hadd, boxBoundarySum_smul]
  simp [sub_eq_add_neg]

/-- The total boundary work is invariant under constant pressure shifts for a comparison
field continuous on the box and differentiable with zero divergence in its interior. -/
theorem boxBoundaryWork_add_pressure_of_trace_velocityGradient_eq_zero
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (μ c : ℝ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : (Fin (n + 1) → ℝ) → ℝ)
    {v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hwork : ContinuousOn (fun x ↦ stress μ u p x *ᵥ v x) (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (hdv : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), DifferentiableAt ℝ v x)
    (hdiv : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)),
      (velocityGradient v x).trace = 0) :
    boxBoundaryWork a b μ u (fun x ↦ p x + c) v = boxBoundaryWork a b μ u p v := by
  have hflux : boxBoundarySum a b (fun i x ↦ v x i) = 0 := by
    apply boxBoundarySum_eq_zero_of_hasFDerivAt hab
      (D := fun i x ↦ (ContinuousLinearMap.proj i).comp (fderiv ℝ v x))
      (fun i ↦ (continuous_apply i).comp_continuousOn hv)
    · intro x hx i
      exact (ContinuousLinearMap.proj i).hasFDerivAt.comp x (hdv x hx).hasFDerivAt
    · intro x hx
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ← trace_velocityGradient_eq_sum] using hdiv x hx
  rw [boxBoundaryWork_add_pressure hab μ c u p hwork hv, hflux, mul_zero, sub_zero]

end TauCeti.Stokes
