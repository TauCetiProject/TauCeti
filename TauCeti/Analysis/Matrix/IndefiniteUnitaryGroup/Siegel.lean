/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism

/-!
# Biholomorphisms of the Siegel domain as elements of `U(1, q)`

Let `e` be a unitary splitting of the coordinates of the complex unit ball into a horizontal
vector and a last coordinate, so that `w ↦ siegelCayley (e w)` maps the ball onto the Siegel
domain. By Cartan's classification of the biholomorphisms of the ball
(`TauCeti.Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn`), every biholomorphism of
the Siegel domain is induced by an element of `U(1, q)`, unique up to a unit scalar. If it is the
restriction of a homeomorphism of the ambient space, the two maps still correspond on the closed
ball, where the pole goes to infinity; in particular the element of `U(1, q)` fixes the pole.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.exists_siegelCayley_ballMap_eq`: existence.
* `TauCeti.Matrix.indefiniteUnitaryGroup.mk_eq_mk_of_siegelCayley_ballMap_eq`: uniqueness in
  `PU(1, q)`.
* `TauCeti.Matrix.indefiniteUnitaryGroup.siegelCayleyOnePoint_ballMap_eq`: the extension to the
  closed ball.
-/

public section

open Matrix Matrix.GeneralLinearGroup Metric Set WithLp

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

private theorem mem_source {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    e w ∈ siegelCayley.source :=
  ball_subset_siegelCayley_source (by simpa using hw)

private theorem siegelCayley_mem {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    siegelCayley (e w) ∈ siegelDomain E :=
  (siegelCayley_isImage_ball.apply_mem_iff (mem_source e hw)).2 (by simpa using hw)

/-- The Cayley transform in the coordinates `e` is injective on the open ball. -/
theorem injOn_siegelCayley_comp : InjOn (fun w ↦ siegelCayley (e w)) (ball 0 1) :=
  fun _ hx _ hy h ↦ e.injective (siegelCayley.injOn (mem_source e hx) (mem_source e hy) h)

/-- A map of the ambient space of the Siegel domain, conjugated back to the ball. -/
private noncomputable def conjugate (f : E × ℂ → E × ℂ) (w : EuclideanSpace ℂ q) :=
  e.symm (siegelCayley.symm (f (siegelCayley (e w))))

variable {f f' : E × ℂ → E × ℂ}

private theorem mapsTo_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E)) :
    MapsTo (conjugate e f) (ball 0 1) (ball 0 1) := by
  intro w hw
  have hn := hf (siegelCayley_mem e hw)
  simpa only [conjugate, mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using
    (siegelCayley_isImage_ball.symm_apply_mem_iff
      (siegelDomain_subset_siegelCayley_target hn)).2 hn

private theorem siegelCayley_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    siegelCayley (e (conjugate e f w)) = f (siegelCayley (e w)) := by
  rw [conjugate, e.apply_symm_apply, siegelCayley.right_inv
    (siegelDomain_subset_siegelCayley_target (hf (siegelCayley_mem e hw)))]

private theorem differentiableOn_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    (hd : DifferentiableOn ℂ f (siegelDomain E)) :
    DifferentiableOn ℂ (conjugate e f) (ball 0 1) := by
  intro w hw
  have hw' := siegelCayley_mem e hw
  have h := analyticOnNhd_siegelCayley _ (mem_source e hw)
  have h' := analyticOnNhd_siegelCayley_symm _ (siegelDomain_subset_siegelCayley_target (hf hw'))
  apply DifferentiableAt.differentiableWithinAt
  exact e.symm.toContinuousLinearEquiv.differentiableAt.comp w
    (h'.differentiableAt.comp w ((hd.differentiableAt (isOpen_siegelDomain.mem_nhds hw')).comp w
      (h.differentiableAt.comp w e.toContinuousLinearEquiv.differentiableAt)))

private theorem leftInvOn_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    (hf' : MapsTo f' (siegelDomain E) (siegelDomain E)) (h : LeftInvOn f' f (siegelDomain E)) :
    LeftInvOn (conjugate e f') (conjugate e f) (ball 0 1) := by
  intro w hw
  have hm := mapsTo_conjugate e hf hw
  apply injOn_siegelCayley_comp e (mapsTo_conjugate e hf' hm) hw
  simp only [siegelCayley_conjugate e hf' hm, siegelCayley_conjugate e hf hw,
    h (siegelCayley_mem e hw)]

variable [DecidableEq q]

/-- **Every biholomorphism of the Siegel domain is induced by an element of `U(1, q)`**: if `f`
restricts to a biholomorphism of the Siegel domain with inverse `f'`, there is `g ∈ U(1, q)` whose
fractional linear map corresponds to `f` under the Cayley transform. -/
theorem exists_siegelCayley_ballMap_eq (hd : DifferentiableOn ℂ f (siegelDomain E))
    (hd' : DifferentiableOn ℂ f' (siegelDomain E))
    (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    (hf' : MapsTo f' (siegelDomain E) (siegelDomain E))
    (hinv : InvOn f' f (siegelDomain E) (siegelDomain E)) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q ℂ, ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) = f (siegelCayley (e w)) := by
  obtain ⟨g, hg⟩ := exists_eqOn_ballMap_of_invOn (differentiableOn_conjugate e hf hd)
    (differentiableOn_conjugate e hf' hd') (mapsTo_conjugate e hf) (mapsTo_conjugate e hf')
    ⟨leftInvOn_conjugate e hf hf' hinv.1, leftInvOn_conjugate e hf' hf hinv.2⟩
  exact ⟨g, fun w hw ↦ by rw [← hg hw, siegelCayley_conjugate e hf hw]⟩

/-- Two elements of `U(1, q)` inducing the same map of the Siegel domain have the same class in
`PU(1, q)`. -/
theorem mk_eq_mk_of_siegelCayley_ballMap_eq {g h : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (hgh : ∀ w ∈ ball 0 1, siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
      siegelCayley (e (ballMap (h : GL (Fin 1 ⊕ q) ℂ) w))) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = h :=
  eqOn_ballMap_ball_iff.mp fun w hw ↦ injOn_siegelCayley_comp e
    (mapsTo_ballMap_ball g.property hw) (mapsTo_ballMap_ball h.property hw) (hgh w hw)

/-- **The correspondence on the closed ball.** If `g ∈ U(1, q)` corresponds on the open ball to a
homeomorphism `f` of the ambient space of the Siegel domain, it does so on the closed ball, for the
Cayley transform with values in the one-point compactification and the extension of `f` fixing
infinity. -/
theorem siegelCayleyOnePoint_ballMap_eq {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (f : E × ℂ ≃ₜ E × ℂ) (hg : ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) = f (siegelCayley (e w)))
    {w : EuclideanSpace ℂ q} (hw : w ∈ closedBall 0 1) :
    siegelCayleyOnePoint (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
      OnePoint.map f (siegelCayleyOnePoint (e w)) := by
  let C := fun w ↦ siegelCayleyOnePoint (e w)
  have hC : ContinuousOn C (closedBall 0 1) :=
    continuousOn_siegelCayleyOnePoint.comp e.continuous.continuousOn (by simp [MapsTo])
  have hcoe {x} (hx : x ∈ ball 0 1) : C x = ↑(siegelCayley (e x)) :=
    siegelCayleyOnePoint_of_ne fun h ↦ (mem_siegelCayley_source.mp (mem_source e hx))
      (by simp [h])
  let A := f.onePointCongr
  have h : EqOn (C ∘ ballMap (g : GL (Fin 1 ⊕ q) ℂ)) (A ∘ C) (ball 0 1) := by
    intro x hx
    rw [Function.comp_apply, Function.comp_apply, hcoe (mapsTo_ballMap_ball g.property hx),
      hcoe hx, hg x hx]
    simp only [A, Homeomorph.onePointCongr_apply, OnePoint.map_some]
  have : FiniteDimensional ℂ (E × ℂ) :=
    (e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv).finiteDimensional
  have := FiniteDimensional.proper ℂ (E × ℂ)
  exact h.of_subset_closure (hC.comp (continuousOn_ballMap_closedBall g.property)
    (mapsTo_ballMap_closedBall g.property)) (A.continuous.comp_continuousOn hC)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero]) hw

end TauCeti.Matrix.indefiniteUnitaryGroup
