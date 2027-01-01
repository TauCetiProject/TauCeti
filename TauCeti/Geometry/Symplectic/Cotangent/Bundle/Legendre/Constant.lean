/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hamilton
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Metric
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The kinetic Hamiltonian of a metric with constant coefficients

Let `g` be a nondegenerate metric of any signature on a finite-dimensional real normed space `E`
whose value at every point is one bilinear form `B`, for instance the Minkowski metric. In the
global coordinates `(q, p)` of `T*E` its kinetic Hamiltonian `½ g⁻¹(p, p)` does not depend on `q`,
so Hamilton's equations read `q' = p^♯`, `p' = 0`: the momentum is constant and the position moves
on the straight line with velocity `p^♯`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`, for a metric `g` with
`g x v w = B v w` for all `x`:

* `hamiltonianVectorField_kineticHamiltonian_of_forall_apply_eq`: the Hamiltonian vector field of
  the kinetic Hamiltonian is `(p^♯, 0)`.
* `isMIntegralCurve_kineticHamiltonian_iff_of_forall_apply_eq`: its integral curves are
  `t ↦ (q + t p^♯, p)`.

## References

* R. Abraham, J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.7.
-/

public section

open Bundle TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k} {B : E →L[ℝ] E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
/-- The inverse of the flat map of a metric with constant coefficients `B` is the inverse of `B`. -/
private theorem inverse_eq_of_forall_apply_eq (hg : ∀ x v w : E, g x v w = B v w) (x : E) :
    (g x).inverse = B.inverse := by
  have h : g x = B := ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext (hg x v)
  exact congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ ↦ A.inverse) h

/-- The sharp map of a metric with constant coefficients `B` is the inverse of `B`. -/
private theorem sharp_eq_inverse_of_forall_apply_eq (hg : ∀ x v w : E, g x v w = B v w) (x : E)
    (φ : E →L[ℝ] ℝ) : g.sharp x (φ : E →ₗ[ℝ] ℝ) = B.inverse φ :=
  (g.inverse_apply x φ).symm.trans (DFunLike.congr_fun (inverse_eq_of_forall_apply_eq hg x) φ)

/-- **Hamilton's equations for a metric with constant coefficients**: the Hamiltonian vector field
of the kinetic Hamiltonian `½ g⁻¹(p, p)` is `(p^♯, 0)` in the coordinates `(q, p)` of `T*E`. -/
theorem hamiltonianVectorField_kineticHamiltonian_of_forall_apply_eq
    (hg : ∀ x v w : E, g x v w = B v w) (z : CotangentBundle 𝓘(ℝ, E) E) :
    (symplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField g.kineticHamiltonian z =
      ((g.sharp z.proj z.snd, 0) : E × (E →L[ℝ] ℝ)) := by
  let S : (E →L[ℝ] ℝ) →L[ℝ] E := B.inverse
  have hsymm (φ ψ : E →L[ℝ] ℝ) : ψ (S φ) = φ (S ψ) := by
    have hS : S = (g (0 : E)).inverse := (inverse_eq_of_forall_apply_eq hg 0).symm
    rw [hS]
    exact g.isStrong.apply_inverse_apply_comm (0 : E) ψ φ
  -- In coordinates the kinetic Hamiltonian is `(q, p) ↦ ½ p (S p)`.
  have hH : g.kineticHamiltonian =
      (fun y : E × StrongDual ℝ E ↦ 2⁻¹ * y.2 (S y.2)) ∘ modelSpaceDiffeomorph E := by
    funext p
    rw [kineticHamiltonian_eq_apply_sharp, Function.comp_apply, modelSpaceDiffeomorph_apply]
    exact congrArg (fun v : E ↦ 2⁻¹ * (p.snd : E →L[ℝ] ℝ) v)
      (sharp_eq_inverse_of_forall_apply_eq hg p.proj p.snd)
  have hd (y : E × StrongDual ℝ E) :
      HasFDerivAt (fun y : E × StrongDual ℝ E ↦ 2⁻¹ * y.2 (S y.2))
        ((0 : StrongDual ℝ E).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
          (ContinuousLinearMap.apply ℝ ℝ (S y.2)).comp
            (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) y := by
    have h2 : HasFDerivAt (fun y : E × StrongDual ℝ E ↦ y.2)
      (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)) y := hasFDerivAt_snd
    refine ((h2.clm_apply (S.hasFDerivAt.comp y h2)).const_mul 2⁻¹).congr_fderiv ?_
    ext v
    · simp
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, add_apply,
        smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.apply_apply, zero_apply, zero_add, hsymm v y.2,
        Function.comp_apply]
      ring
  rw [hH, symplecticForm_hamiltonianVectorField_comp_modelSpaceDiffeomorph_of_hasFDerivAt (hd _),
    neg_zero, snd_modelSpaceDiffeomorph]
  exact congrArg (fun v : E ↦ ((v, 0) : E × (E →L[ℝ] ℝ)))
    (sharp_eq_inverse_of_forall_apply_eq hg z.proj z.snd).symm

/-- The integral curves of the field `(q, p) ↦ (S p, 0)` on a product of normed spaces are the lines
`t ↦ (q + t S(p), p)`. -/
private theorem isMIntegralCurve_apply_snd_zero_iff {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (S : G → F) {c : ℝ → F × G} :
    IsMIntegralCurve (I := 𝓘(ℝ, F × G)) c (fun y ↦ ((S y.2, 0) : F × G)) ↔
      ∀ t, c t = ((c 0).1 + t • S (c 0).2, (c 0).2) := by
  refine ⟨fun h t ↦ ?_, fun h ↦ isMIntegralCurve_iff_isIntegralCurve.2 fun t ↦ ?_⟩
  · have h' := isMIntegralCurve_iff_isMIntegralCurveOn.1 h
    have hfst (y v : F × G) : mvfderiv 𝓘(ℝ, F × G) Prod.fst y v = v.1 :=
      (mvfderiv_eq_fderiv_apply _ y v).trans (by rw [fderiv_fst, ContinuousLinearMap.coe_fst'])
    have hsnd (y v : F × G) : mvfderiv 𝓘(ℝ, F × G) Prod.snd y v = v.2 :=
      (mvfderiv_eq_fderiv_apply _ y v).trans (by rw [fderiv_snd, ContinuousLinearMap.coe_snd'])
    have hp (r : ℝ) : (c r).2 = (c 0).2 := by
      simpa using h'.apply_eq_add_smul_of_mvfderiv_apply_eq (g := Prod.snd) (c := 0)
        isPreconnected_univ (fun _ _ ↦ differentiableAt_snd.mdifferentiableAt)
        (fun u _ ↦ hsnd (c u) (S (c u).2, 0))
        (Set.mem_univ 0) (Set.mem_univ r)
    refine Prod.ext ?_ (hp t)
    simpa using h'.apply_eq_add_smul_of_mvfderiv_apply_eq (g := Prod.fst) (c := S (c 0).2)
      isPreconnected_univ (fun _ _ ↦ differentiableAt_fst.mdifferentiableAt)
      (fun u _ ↦ (hfst (c u) (S (c u).2, 0)).trans (congrArg S (hp u)))
      (Set.mem_univ 0) (Set.mem_univ t)
  · have h1 : HasDerivAt (fun t : ℝ ↦ (c 0).1 + t • S (c 0).2) (S (c 0).2) t := by
      simpa using ((hasDerivAt_id' t).smul_const (S (c 0).2)).const_add (c 0).1
    rw [h t, funext h]
    exact h1.prodMk (hasDerivAt_const t (c 0).2)

/-- **The Hamiltonian flow of a metric with constant coefficients is by straight lines.** A curve in
`T*E` whose momentum at time `0` has sharp `u` is an integral curve of the Hamiltonian vector field
of `½ g⁻¹(p, p)` exactly when its momentum is constant and its position moves on the line with
velocity `u`. -/
theorem isMIntegralCurve_kineticHamiltonian_iff_of_forall_apply_eq
    (hg : ∀ x v w : E, g x v w = B v w) {δ : ℝ → CotangentBundle 𝓘(ℝ, E) E} {u : E}
    (hu : g.sharp (δ 0).proj (δ 0).snd = u) :
    IsMIntegralCurve δ ((symplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField g.kineticHamiltonian) ↔
      ∀ t, δ t = TotalSpace.mk' (E →L[ℝ] ℝ) ((δ 0).proj + t • u) (δ 0).snd := by
  let S : (E →L[ℝ] ℝ) →L[ℝ] E := B.inverse
  obtain rfl : S (δ 0).snd = u :=
    (sharp_eq_inverse_of_forall_apply_eq hg _ (δ 0).snd).symm.trans hu
  -- In the global coordinates `(q, p)` the vector field is `(S p, 0)`.
  have hconj := (modelSpaceDiffeomorph E).isMIntegralCurveOn_comp_iff (by simp)
    (X := (symplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField g.kineticHamiltonian)
    (Y := fun y ↦ ((S y.2, 0) : E × (E →L[ℝ] ℝ))) (γ := δ) (s := Set.univ) fun z ↦ by
      rw [mfderiv_modelSpaceDiffeomorph_apply,
        hamiltonianVectorField_kineticHamiltonian_of_forall_apply_eq hg,
        modelSpaceDiffeomorph_apply]
      exact congrArg (fun v : E ↦ ((v, 0) : E × (E →L[ℝ] ℝ)))
        (sharp_eq_inverse_of_forall_apply_eq hg z.proj z.snd)
  refine isMIntegralCurve_iff_isMIntegralCurveOn.trans <| hconj.symm.trans <|
    isMIntegralCurve_iff_isMIntegralCurveOn.symm.trans <|
    (isMIntegralCurve_apply_snd_zero_iff S).trans <|
    forall_congr' fun t ↦ Iff.trans ?_ (modelSpaceDiffeomorph E).injective.eq_iff
  simp only [Diffeomorph.coe_toEquiv, Function.comp_apply, modelSpaceDiffeomorph_apply]
  -- The fibres of `T*E` are `E →L[ℝ] ℝ` by definition, so the two sides are the same equation.
  exact Iff.rfl

end TauCeti.Manifold.ContMDiffNondegenerateMetric
