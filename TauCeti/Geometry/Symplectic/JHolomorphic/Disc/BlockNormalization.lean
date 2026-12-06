/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Ring.CayleyChart
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.FDeriv.PartialDerivatives
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart

/-!
# A chart foliated by pseudoholomorphic discs

Let `J` be a field of real endomorphisms of a finite-dimensional complex normed space `F`, of class
`C³` near `0`, with `J(0) = i` and `J(x)² = -1` near `0`: an almost complex structure written in
coordinates centred at a point where it is standard. Fix `ξ₀ ∈ F` and a real-linear map
`ι : X → F` parametrizing a complement of the complex line through `ξ₀`, so that
`(ζ, y) ↦ ζ ξ₀ + ι y` is a bijection `ℂ × X → F`. Through each transverse point `ι y` there is a
`J`-holomorphic disc `u_y` with `u_y(0) = ι y` and first jet `∂ₛu_y(0) = ξ₀`. This file shows that
these discs are the leaves of a `C¹` chart
(`TauCeti.exists_openPartialHomeomorph_fderiv_apply_I_mul_eq`): the map `Φ (z, y) = u_y(z)` is a
`C¹` diffeomorphism from a neighbourhood of `(0, 0)` onto an open subset of `F`, with derivative
`(ζ, y) ↦ ζ ξ₀ + ι y` at the origin, and since its slices are `J`-holomorphic its derivative
intertwines `i` on the factor `ℂ × 0` with `J`. So the structure pushed forward by the inverse chart
`Ψ = Φ⁻¹` has the block form `[[i, J₃], [0, J₄]]`, with `J₃ = 0` and `J₄ = i` at the origin when
`ι` is complex linear. This normalization is the first step of the proof of the local normal form
of pseudoholomorphic curves of Micallef and White.

The construction has four steps.

* **Recentring.** The endomorphism `i + J(ι y)` intertwines `i` and `J(ι y)`, so in the linear
  coordinates `w ↦ ι y + (i + J(ι y)) w` the structure becomes a structure `J'_y` that is standard
  at the centre, and the structures `J'_y(w)` are jointly `C³` in `(y, w)`.
* **Discs.** One rescaling `w ↦ t w` makes the Beltrami coefficients `-cayleyCoord i (J'_y (t w))`
  small for all `y` near `0`, and their Beltrami discs (`TauCeti.beltramiDisc`), rescaled back as
  in `TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling`, are `J'_y`-holomorphic discs with
  the prescribed first jets.
* **Regularity.** The discs and their derivatives depend `C¹` on `y` as Hölder functions on the
  unit disc (`TauCeti.exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le`).
  Together with the regularity of each disc this makes `Φ` jointly `C¹`, by the criterion of
  continuous partial derivatives along a basis (`TauCeti.contDiffOn_one_of_hasDerivAt_coord`).
* **Inversion.** At the origin, `Φ(0, y) = ι y` gives the derivative `ι` in `y`, and the
  Cauchy–Riemann equation of the slice through `0`, where `J = i`, gives the derivative
  `ζ ↦ ζ ξ₀` in `z`. So the derivative of `Φ` at the origin is the bijection
  `(ζ, y) ↦ ζ ξ₀ + ι y`, and the inverse function theorem
  (`TauCeti.ContDiffOn.exists_openPartialHomeomorph`) gives the chart.

Only `C¹` regularity of the chart is proved: higher regularity would need higher Hölder regularity
of the discs in the point of the disc.

## Main results

* `TauCeti.exists_openPartialHomeomorph_fderiv_apply_I_mul_eq`: the chart foliated by
  `J`-holomorphic discs through the transverse points, in which `J` has the block form above.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E, §E.6 (the normalization E.6.2).
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. (2) 141 (1995), 35–85.
-/

public section

noncomputable section

open Complex Metric Set Function Filter
open scoped NNReal Topology

namespace TauCeti

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Recentring a structure at a transverse point -/

section Recenter

/-- The real endomorphism `i + J x`, which intertwines `i` and `J x` when `J x² = -1`. -/
private def centreMap (J : F → F →L[ℝ] F) (x : F) : F →L[ℝ] F :=
  ContinuousLinearMap.lsmul ℝ ℂ I + J x

/-- The structure `J` read near the point `ι y` in the linear coordinates
`w ↦ ι y + (i + J (ι y)) w`, in which it is standard at the centre. -/
private def recenter (J : F → F →L[ℝ] F) (ι : X →L[ℝ] F) (y : X) (w : F) : F →L[ℝ] F :=
  Ring.inverse (centreMap J (ι y)) * J (ι y + centreMap J (ι y) w) * centreMap J (ι y)

variable {J : F → F →L[ℝ] F} {ι : X →L[ℝ] F} {y : X}

/-- At the centre the recentred structure is `i`, because `i + J x` intertwines `i` and `J x`. -/
private theorem recenter_zero (hJJ : J (ι y) * J (ι y) = -1) (hu : IsUnit (centreMap J (ι y))) :
    recenter J ι y 0 = ContinuousLinearMap.lsmul ℝ ℂ I := by
  rw [recenter, map_zero, add_zero, mul_assoc, centreMap,
    ← add_mul_eq_mul_add_of_mul_self_eq_neg_one ContinuousLinearMap.lsmul_I_mul_lsmul_I hJJ,
    ← mul_assoc, ← centreMap, Ring.inverse_mul_cancel _ hu, one_mul]

/-- The recentred structure squares to `-1` where `J` does. -/
private theorem recenter_mul_self {w : F}
    (hJJ : J (ι y + centreMap J (ι y) w) * J (ι y + centreMap J (ι y) w) = -1)
    (hu : IsUnit (centreMap J (ι y))) :
    recenter J ι y w * recenter J ι y w = -1 := by
  simp only [recenter]
  set B := centreMap J (ι y)
  set A := J (ι y + B w)
  calc Ring.inverse B * A * B * (Ring.inverse B * A * B) =
        Ring.inverse B * (A * (B * Ring.inverse B) * A) * B := by noncomm_ring
    _ = -1 := by
      rw [Ring.mul_inverse_cancel _ hu, mul_one, hJJ, mul_neg_one, neg_mul,
        Ring.inverse_mul_cancel _ hu]

/-- **Transport of the Cauchy–Riemann equation.** If `u` solves the equation of the recentred
structure at `z`, then `z ↦ ι y + (i + J (ι y)) u z` solves that of `J` there. -/
private theorem fderiv_one_add_apply_fderiv_I_eq_zero_of_recenter {u : ℂ → F} {z : ℂ}
    (hd : DifferentiableAt ℝ u z)
    (hu : fderiv ℝ u z 1 + recenter J ι y (u z) (fderiv ℝ u z I) = 0)
    (hB : IsUnit (centreMap J (ι y))) :
    fderiv ℝ (fun z ↦ ι y + centreMap J (ι y) (u z)) z 1 +
      J (ι y + centreMap J (ι y) (u z))
        (fderiv ℝ (fun z ↦ ι y + centreMap J (ι y) (u z)) z I) = 0 := by
  set B := centreMap J (ι y)
  have hfd : fderiv ℝ (fun z ↦ ι y + B (u z)) z = B.comp (fderiv ℝ u z) :=
    ((B.hasFDerivAt.comp z hd.hasFDerivAt).const_add (ι y)).fderiv
  have h := congrArg B hu
  rw [map_add, map_zero] at h
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← h]
  simp only [recenter, mul_apply_eq_comp]
  rw [← mul_apply_eq_comp B, Ring.mul_inverse_cancel _ hB, one_apply_eq_self]

/-- The recentred structures are jointly `C³` near `(0, 0)` when `J` is `C³` near `0`. -/
private theorem contDiffAt_uncurry_recenter [CompleteSpace F] (hJ : ContDiffAt ℝ 3 J 0)
    (hu : IsUnit (centreMap J 0)) : ContDiffAt ℝ 3 (uncurry (recenter J ι)) (0, 0) := by
  have h0 : ι ((0, 0) : X × F).1 = 0 := map_zero ι
  have hJ' : ContDiffAt ℝ 3 J (ι ((0, 0) : X × F).1) := by rwa [h0]
  have hι : ContDiffAt ℝ 3 (fun q : X × F ↦ ι q.1) (0, 0) :=
    (ι.contDiff.comp contDiff_fst).contDiffAt
  have hB : ContDiffAt ℝ 3 (fun q : X × F ↦ centreMap J (ι q.1)) (0, 0) :=
    contDiffAt_const.add (hJ'.comp (f := fun q : X × F ↦ ι q.1) _ hι)
  have hinv : ContDiffAt ℝ 3 (fun q : X × F ↦ Ring.inverse (centreMap J (ι q.1))) (0, 0) := by
    have h : ContDiffAt ℝ 3 Ring.inverse (centreMap J (ι ((0, 0) : X × F).1)) := by
      rw [h0, ← hu.unit_spec]
      exact contDiffAt_ringInverse ℝ hu.unit
    exact h.comp (f := fun q : X × F ↦ centreMap J (ι q.1)) _ hB
  have hJw : ContDiffAt ℝ 3 (fun q : X × F ↦ J (ι q.1 + centreMap J (ι q.1) q.2)) (0, 0) := by
    have h : ContDiffAt ℝ 3 J (ι ((0, 0) : X × F).1 + centreMap J (ι ((0, 0) : X × F).1)
        ((0, 0) : X × F).2) := by rwa [h0, map_zero, add_zero]
    exact h.comp (f := fun q : X × F ↦ ι q.1 + centreMap J (ι q.1) q.2) _
      (hι.add (hB.clm_apply contDiffAt_snd))
  exact (hinv.mul hJw).mul hB

/-- The rescaled Beltrami coefficient `(y, w) ↦ -cayleyCoord i (J' y (t w))` of a family of
structures `J'` is `C³` at `(y, w)` when `J'` is `C³` at `(y, t w)` and `i + J' y (t w)` is
invertible. -/
private theorem contDiffAt_neg_cayleyCoord_smul [CompleteSpace F] {R : X → F → F →L[ℝ] F} {t : ℝ}
    {q : X × F}
    (hR : ContDiffAt ℝ 3 (uncurry R) (q.1, t • q.2))
    (hu : IsUnit (ContinuousLinearMap.lsmul ℝ ℂ I + R q.1 (t • q.2))) :
    ContDiffAt ℝ 3 (fun q : X × F ↦
      -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (R q.1 (t • q.2))) q := by
  have hR' : ContDiffAt ℝ 3 (fun q : X × F ↦ R q.1 (t • q.2)) q :=
    hR.comp q (contDiffAt_fst.prodMk (contDiffAt_snd.const_smul t))
  have hinv : ContDiffAt ℝ 3 Ring.inverse (ContinuousLinearMap.lsmul ℝ ℂ I + R q.1 (t • q.2)) :=
    hu.unit_spec ▸ contDiffAt_ringInverse ℝ hu.unit
  simp only [cayleyCoord_def]
  exact ((contDiffAt_const.sub hR').mul (hinv.comp q (contDiffAt_const.add hR'))).neg

/-- **The recentred structures near the origin.** For `J` of class `C³` near `0`, standard at `0`
and squaring to `-1` nearby: for `y` near `0`, `i + J (ι y)` is invertible and `C³` in `y`, and
the recentred structure is standard at the centre; and near `(0, 0)` the recentred structures are
jointly `C³`, square to `-1`, and `i + J' y w` is invertible. -/
private theorem eventually_recenter [CompleteSpace F] (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) :
    (∀ᶠ y in 𝓝 (0 : X), IsUnit (centreMap J (ι y)) ∧
      ContDiffAt ℝ 3 (fun y ↦ centreMap J (ι y)) y ∧ ∀ v, recenter J ι y 0 v = I • v) ∧
    ∀ᶠ q in 𝓝 ((0 : X), (0 : F)), ContDiffAt ℝ 3 (uncurry (recenter J ι)) q ∧
      (∀ v, recenter J ι q.1 q.2 (recenter J ι q.1 q.2 v) = -v) ∧
      IsUnit (ContinuousLinearMap.lsmul ℝ ℂ I + recenter J ι q.1 q.2) := by
  have hu0 : IsUnit (centreMap J 0) := isUnit_lsmul_I_add_of_apply_eq hJ0
  have hJ' : ContDiffAt ℝ 3 J (ι 0) := by rwa [map_zero]
  have hC : ContDiffAt ℝ 3 (fun y : X ↦ centreMap J (ι y)) 0 :=
    contDiffAt_const.add (hJ'.comp (f := ι) 0 ι.contDiff.contDiffAt)
  have hy : ∀ᶠ y in 𝓝 (0 : X), IsUnit (centreMap J (ι y)) ∧
      ContDiffAt ℝ 3 (fun y ↦ centreMap J (ι y)) y ∧ J (ι y) * J (ι y) = -1 := by
    refine (hC.continuousAt.eventually (Units.isOpen.mem_nhds (by simpa using hu0))).and
      ((hC.eventually (by simp)).and ?_)
    filter_upwards [(ι.continuous.tendsto 0).eventually (by simpa using hJJ)] with y hy
    exact mul_self_eq_neg_one hy
  have hR0 : ∀ᶠ y in 𝓝 (0 : X), IsUnit (centreMap J (ι y)) ∧
      ContDiffAt ℝ 3 (fun y ↦ centreMap J (ι y)) y ∧ ∀ v, recenter J ι y 0 v = I • v :=
    hy.mono fun y h ↦ ⟨h.1, h.2.1, fun v ↦ by simp [recenter_zero h.2.2 h.1]⟩
  -- Near `(0, 0)` the point `ι y + (i + J (ι y)) w` stays where `J² = -1`.
  have hm : Tendsto (fun q : X × F ↦ ι q.1 + centreMap J (ι q.1) q.2) (𝓝 (0, 0)) (𝓝 0) := by
    have hcf : ContinuousAt (fun q : X × F ↦ centreMap J (ι q.1)) (0, 0) :=
      hC.continuousAt.comp (f := Prod.fst) (x := ((0 : X), (0 : F))) continuousAt_fst
    have h := (((ι.continuous.comp continuous_fst).continuousAt (x := ((0 : X), (0 : F)))).add
      (hcf.clm_apply continuousAt_snd)).tendsto
    simp only [Pi.add_def, Function.comp_apply, map_zero, zero_add] at h
    exact h
  have hsq : ∀ᶠ q in 𝓝 ((0 : X), (0 : F)),
      ∀ v, recenter J ι q.1 q.2 (recenter J ι q.1 q.2 v) = -v := by
    filter_upwards [hm.eventually hJJ, (continuous_fst.tendsto ((0 : X), (0 : F))).eventually hy]
      with q hq hq'
    intro v
    rw [← mul_apply_eq_comp, recenter_mul_self (mul_self_eq_neg_one hq) hq'.1]
    simp
  have hR3 := contDiffAt_uncurry_recenter (ι := ι) hJ hu0
  exact ⟨hR0, (hR3.eventually (by simp)).and
    ((eventually_contDiffAt_and_isUnit (hR3.of_le (by norm_num)) hR0.self_of_nhds.2.2 hsq).mono
      fun q h ↦ h.2)⟩

end Recenter

/-! ### Joint regularity of a family of discs -/

section Joint

variable {P G : Type*} [NormedAddCommGroup P] [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0}

open scoped Classical in
/-- The values `(z, p) ↦ V p z` of a family `V` of Hölder functions on the closed unit disc,
continuous in `p` on `U` and extended by `0` off the disc, are jointly continuous on
`ball 0 1 ×ˢ U`. -/
private theorem continuousOn_dite_holderSpace {V : P → HolderSpace α (closedBall (0 : ℂ) 1) G}
    {U : Set P} (hV : ContinuousOn V U) :
    ContinuousOn (fun q : ℂ × P ↦
      if h : q.1 ∈ closedBall (0 : ℂ) 1 then V q.2 ⟨q.1, h⟩ else 0) (ball 0 1 ×ˢ U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ q : ball (0 : ℂ) 1 ×ˢ U, (q : ℂ × P).1 ∈ closedBall (0 : ℂ) 1 :=
    fun q ↦ ball_subset_closedBall q.property.1
  have h1 := (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp_continuousOn
    hV).comp_continuous (continuous_snd.comp continuous_subtypeVal)
      fun q : ball (0 : ℂ) 1 ×ˢ U ↦ q.property.2
  have hc := continuous_eval.comp
    (h1.prodMk ((continuous_fst.comp continuous_subtypeVal).subtype_mk hmem))
  refine hc.congr fun q ↦ ?_
  simp only [Set.domRestrict_apply, Function.comp_apply, hmem q, ↓reduceDIte,
    HolderSpace.toBoundedContinuousFunctionCLM_apply, HolderSpace.toBoundedContinuousFunction_apply]

variable [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Joint `C¹` regularity of a family of discs.** Let `W p = (V p, D p)` be a `C¹` family, over
an open set `U` of a finite-dimensional parameter space, of pairs of Hölder functions on the closed
unit disc. If `f (z, p) = V p z` and the derivative of `z ↦ f (z, p)` at each point `z` of the open
unit disc is `D p z`, then `f` is `C¹` jointly in `(z, p)` on `ball 0 1 ×ˢ U`. -/
private theorem contDiffOn_one_of_holderSpace
    {W : P → HolderSpace α (closedBall (0 : ℂ) 1) G ×
      HolderSpace α (closedBall (0 : ℂ) 1) (ℂ →L[ℝ] G)}
    {U : Set P} (hU : IsOpen U) (hW : ContDiffOn ℝ 1 W U) {f : ℂ × P → G}
    (hf : ∀ (z : closedBall (0 : ℂ) 1) (p : P), p ∈ U → f (z, p) = (W p).1 z)
    (hfd : ∀ z (hz : z ∈ ball (0 : ℂ) 1) (p : P), p ∈ U →
      HasFDerivAt (fun z ↦ f (z, p)) ((W p).2 ⟨z, ball_subset_closedBall hz⟩) z) :
    ContDiffOn ℝ 1 f (ball 0 1 ×ˢ U) := by
  classical
  set b := Complex.basisOneI.prod (Module.finBasis ℝ P)
  -- The partial derivatives along the basis vectors `(bᵢ, 0)` and `(0, bⱼ)`.
  set g : Fin 2 ⊕ Fin (Module.finrank ℝ P) → ℂ × P → G := Sum.elim
    (fun i q ↦ (if h : q.1 ∈ closedBall (0 : ℂ) 1 then (W q.2).2 ⟨q.1, h⟩ else 0)
      (Complex.basisOneI i))
    (fun j q ↦ if h : q.1 ∈ closedBall (0 : ℂ) 1 then
      (fderiv ℝ W q.2 (Module.finBasis ℝ P j)).1 ⟨q.1, h⟩ else 0)
  have hb : ∀ k, b.equivFunL.symm (Pi.single k 1) = b k := Basis.equivFun_symm_single b
  refine (contDiffOn_one_of_hasDerivAt_coord b.equivFunL (g := g) (isOpen_ball.prod hU) ?_
    fun k ↦ ?_).1
  · rintro ⟨z, p⟩ ⟨hz, hp⟩ k
    rw [hb k]
    rcases k with i | j
    · -- Along `(bᵢ, 0)`, the derivative of the disc `z ↦ f (z, p)`.
      have hline : HasDerivAt (fun r : ℝ ↦ z + r • Complex.basisOneI i) (Complex.basisOneI i) 0 :=
        by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.basisOneI i)).const_add z
      have h := (hfd z hz p hp).comp_hasDerivAt_of_eq 0 hline (by simp)
      convert h using 1
      · funext r
        simp [b]
      · simp only [g, Sum.elim_inl, ball_subset_closedBall hz, ↓reduceDIte]
    · -- Along `(0, bⱼ)`, the derivative of the evaluation of the `C¹` family `W`.
      set v := Module.finBasis ℝ P j
      have hline : HasDerivAt (fun r : ℝ ↦ p + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have hW' : HasFDerivAt W (fderiv ℝ W p) p :=
        ((hW.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
      have h := ((HolderSpace.evalCLM ⟨z, ball_subset_closedBall hz⟩).comp
        (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt.comp_hasDerivAt 0
          (hW'.comp_hasDerivAt_of_eq 0 hline (by simp))
      have hev : ∀ᶠ r in 𝓝 (0 : ℝ), p + r • v ∈ U :=
        hline.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hp)
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev] with r hr
        simp only [b, Function.comp_apply]
        simpa using hf ⟨z, ball_subset_closedBall hz⟩ _ hr
      · simp only [g, Sum.elim_inr, ball_subset_closedBall hz, ↓reduceDIte, v]
        simp
  · rcases k with i | j
    · exact (continuousOn_dite_holderSpace hW.continuousOn.snd).clm_apply continuousOn_const
    · exact continuousOn_dite_holderSpace
        (((hW.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).fst)

end Joint

/-! ### Rescaled Beltrami discs with a large first jet -/

section Rescaled

/-- A disc `v` of the Beltrami equation for the rescaled coefficient `x ↦ -cayleyCoord i (K (t x))`
of a structure `K`, with first jet `μ ξ`, rescales to the disc `u(z) = t v(z / (t μ))` with first
jet `ξ`, which solves `∂ₛu + K(u) ∂ₜu = 0` on the disc of radius `t μ / 2`, as long as
`K(t x)² = -1` and `i + K(t x)` is invertible for `‖x‖ ≤ 2`. This is the form of the rescaling in
`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling` for first jets of any size. -/
private theorem rescaled_beltrami_disc {K : F → F →L[ℝ] F} {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ)
    {v : ℂ → F} {ξ : F} (hvC : ContDiffOn ℝ 1 v (ball 0 2)) (hv0 : v 0 = 0)
    (hv1 : fderiv ℝ v 0 1 = μ • ξ) (hvb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ 2)
    (hvbel : ∀ z ∈ ball (0 : ℂ) 2⁻¹, conjWirtingerDeriv v z 1 =
      -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (K (t • v z)) (wirtingerDeriv v z 1))
    (hK : ∀ x ∈ closedBall (0 : F) 2, (∀ w, K (t • x) (K (t • x) w) = -w) ∧
      IsUnit (ContinuousLinearMap.lsmul ℝ ℂ I + K (t • x))) :
    ContDiffOn ℝ 1 (fun z ↦ t • v ((t * μ)⁻¹ • z)) (ball 0 (t * μ / 2)) ∧
      fderiv ℝ (fun z ↦ t • v ((t * μ)⁻¹ • z)) 0 1 = ξ ∧
      ∀ z ∈ ball (0 : ℂ) (t * μ / 2), fderiv ℝ (fun z ↦ t • v ((t * μ)⁻¹ • z)) z 1 +
        K (t • v ((t * μ)⁻¹ • z)) (fderiv ℝ (fun z ↦ t • v ((t * μ)⁻¹ • z)) z I) = 0 := by
  obtain ⟨huC, -, hu1, hu⟩ := rescale_props ht hμ hvC hv0 hv1
  refine ⟨huC, hu1, fun z hz ↦ ?_⟩
  obtain ⟨hz2, hDu⟩ := hu z hz
  have hz1 : (t * μ)⁻¹ • z ∈ closedBall (0 : ℂ) 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hz2
  -- The derivative of `u` is a positive multiple of that of `v`, which solves the equation.
  have hy := hK _ (mem_closedBall_zero_iff.2 (hvb _ hz1))
  have hv : fderiv ℝ v ((t * μ)⁻¹ • z) 1 +
      K (t • v ((t * μ)⁻¹ • z)) (fderiv ℝ v ((t * μ)⁻¹ • z) I) = 0 := by
    refine apply_one_add_apply_apply_I_eq_zero hy.1 hy.2 ?_
    rw [← conjWirtingerDeriv_eq_complexAntilinearPart, ← wirtingerDeriv_eq_complexLinearPart]
    exact hvbel _ hz2
  rw [hDu, hDu, map_smul, ← smul_add, hv, smul_zero]

end Rescaled

/-! ### The chart -/

section Chart

variable {J : F → F →L[ℝ] F} {ι : X →L[ℝ] F}

/-- The rescaled Beltrami coefficient `x ↦ -cayleyCoord i (J' y (t x))` of the recentred
structure at `ι y`. -/
private def rescaledCoeff (J : F → F →L[ℝ] F) (ι : X →L[ℝ] F) (t : ℝ) (y : X) (x : F) :
    F →L[ℝ] F :=
  -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (recenter J ι y (t • x))

/-- The first jet, in recentred and rescaled coordinates, of the disc through `ι y` with first jet
`ξ₀`. -/
private def discJet (J : F → F →L[ℝ] F) (ι : X →L[ℝ] F) (μ : ℝ) (ξ₀ : F) (y : X) : F :=
  μ • Ring.inverse (centreMap J (ι y)) ξ₀

/-- One rescaling `t` makes the rescaled Beltrami coefficients of the recentred structures small
for every `y` near `0`, and keeps them `C³` on the ball of radius `4`. -/
private theorem exists_rescaledCoeff [CompleteSpace F] (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {η : ℝ}
    (hη : 0 < η) :
    ∃ r > 0, ∃ t > (0 : ℝ), ∀ p ∈ closedBall (0 : X) r,
      rescaledCoeff J ι t p 0 = 0 ∧
      (∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ (rescaledCoeff J ι t p) x) ∧
      (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ (rescaledCoeff J ι t p) x‖ ≤ η) ∧
      (∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
        ‖fderiv ℝ (rescaledCoeff J ι t p) x - fderiv ℝ (rescaledCoeff J ι t p) y‖ ≤
          η * ‖x - y‖) ∧
      (∀ x ∈ closedBall (0 : F) 2, (∀ w, recenter J ι p (t • x) (recenter J ι p (t • x) w) = -w) ∧
        IsUnit (ContinuousLinearMap.lsmul ℝ ℂ I + recenter J ι p (t • x))) ∧
      ∀ x ∈ closedBall (0 : F) 4, ContDiffAt ℝ 3 (uncurry (rescaledCoeff J ι t)) (p, x) := by
  obtain ⟨hy, hq⟩ := eventually_recenter (ι := ι) hJ hJ0 hJJ
  obtain ⟨ρ, hρ, hρq⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hq
  obtain ⟨r, hr, hrρ, t, ht, -, htr, -, -, hQt, -⟩ :=
    exists_rescaled_beltrami_family (J := recenter J ι) (p₀ := 0)
      (hq.self_of_nhds.1.of_le (by norm_num)) (hy.mono fun y h ↦ h.2.2)
      (hq.mono fun q h ↦ h.2.1) hη hρ
  refine ⟨r, hr, t, ht, fun p hp ↦ ⟨(hQt p hp).1, (hQt p hp).2.1, (hQt p hp).2.2.1,
    (hQt p hp).2.2.2.1, (hQt p hp).2.2.2.2, fun x hx ↦ ?_⟩⟩
  -- The point `(p, t x)` stays in the ball where the recentred structures are `C³`.
  have h := hρq (closedBall_subset_closedBall hrρ (mk_smul_mem_closedBall ht.le htr hp hx))
  exact contDiffAt_neg_cayleyCoord_smul (q := (p, x)) h.1 h.2.2

/-- **A `C¹` family of discs through the transverse points.** For `y` near `0`, the Beltrami discs
of the rescaled recentred structures at `ι y`, with first jets `discJet J ι μ ξ₀ y`, are discs of
the Beltrami equation of the structure at `ι y`, and they are `C¹` jointly in the point of the disc
and in `y`. -/
private theorem exists_beltramiDisc_family [FiniteDimensional ℂ F] [FiniteDimensional ℝ X]
    (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) (ξ₀ : F) :
    ∃ t > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ r > (0 : ℝ),
      ContDiffOn ℝ 1 (fun q : ℂ × X ↦
        beltramiDisc (rescaledCoeff J ι t q.2) (discJet J ι μ ξ₀ q.2) q.1)
        (ball 0 1 ×ˢ ball 0 r) ∧
      ∀ y ∈ ball (0 : X) r, IsUnit (centreMap J (ι y)) ∧
        ContDiffAt ℝ 3 (fun y ↦ centreMap J (ι y)) y ∧
        (∀ x ∈ closedBall (0 : F) 2,
          (∀ w, recenter J ι y (t • x) (recenter J ι y (t • x) w) = -w) ∧
          IsUnit (ContinuousLinearMap.lsmul ℝ ℂ I + recenter J ι y (t • x))) ∧
        ContDiffOn ℝ 1 (beltramiDisc (rescaledCoeff J ι t y) (discJet J ι μ ξ₀ y)) (ball 0 2) ∧
        fderiv ℝ (beltramiDisc (rescaledCoeff J ι t y) (discJet J ι μ ξ₀ y)) 0 1 =
          discJet J ι μ ξ₀ y ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          ‖beltramiDisc (rescaledCoeff J ι t y) (discJet J ι μ ξ₀ y) z‖ ≤ 2) ∧
        ∀ z ∈ ball (0 : ℂ) 2⁻¹,
          conjWirtingerDeriv (beltramiDisc (rescaledCoeff J ι t y) (discJet J ι μ ξ₀ y)) z 1 =
            rescaledCoeff J ι t y (beltramiDisc (rescaledCoeff J ι t y) (discJet J ι μ ξ₀ y) z)
              (wirtingerDeriv (beltramiDisc (rescaledCoeff J ι t y) (discJet J ι μ ξ₀ y)) z 1) := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨η, hη, -, -, hdisc, -, -, hsmooth⟩ :=
    exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le (F := F)
  obtain ⟨r, hr, t, ht, hQ⟩ := exists_rescaledCoeff (ι := ι) hJ hJ0 hJJ hη
  obtain ⟨hy, -⟩ := eventually_recenter (ι := ι) hJ hJ0 hJJ
  -- Scale the first jets so that the jet at `0` lies in the open unit ball.
  set μ : ℝ := (‖Ring.inverse (centreMap J 0) ξ₀‖ + 1)⁻¹ with hμdef
  have hμ : 0 < μ := by positivity
  have hβ : ContDiffAt ℝ 1 (discJet J ι μ ξ₀) 0 := by
    have hu0 : IsUnit (centreMap J 0) := isUnit_lsmul_I_add_of_apply_eq hJ0
    have hinv : ContDiffAt ℝ 1 Ring.inverse (centreMap J (ι 0)) := by
      rw [map_zero, ← hu0.unit_spec]
      exact contDiffAt_ringInverse ℝ _
    exact ((hinv.comp (f := fun y ↦ centreMap J (ι y)) 0
      (hy.self_of_nhds.2.1.of_le (by norm_num))).clm_apply contDiffAt_const).const_smul μ
  have hβ0 : ‖discJet J ι μ ξ₀ 0‖ < 1 := by
    rw [discJet, map_zero, norm_smul, Real.norm_of_nonneg hμ.le, hμdef,
      inv_mul_lt_one₀ (by positivity)]
    linarith
  -- The discs and their derivatives are a `C¹` family of Hölder functions of `y`.
  have hball := closedBall_mem_nhds (0 : X) hr
  obtain ⟨Ψ, hΨ, hΨeq⟩ := hsmooth (rescaledCoeff J ι t) 0 _ 1 one_ne_zero hβ0
    (Filter.mem_of_superset hball fun p hp x hx ↦ by exact_mod_cast (hQ p hp).2.2.2.2.2 x hx)
    (Filter.mem_of_superset hball fun p hp ↦ ⟨(hQ p hp).1, (hQ p hp).2.2.1, (hQ p hp).2.2.2.1⟩)
  have hW : ContDiffAt ℝ 1 (fun y ↦ Ψ (y, discJet J ι μ ξ₀ y)) 0 :=
    hΨ.comp 0 (contDiffAt_id.prodMk hβ)
  obtain ⟨r₂, hr₂, hall⟩ := Metric.eventually_nhds_iff_ball.mp ((hW.eventually (by simp)).and
    ((hβ.continuousAt.norm.eventually (gt_mem_nhds hβ0)).and
      ((show ∀ᶠ y in 𝓝 (0 : X), y ∈ ball (0 : X) r from ball_mem_nhds 0 hr).and hy)))
  have hd := fun y (hy' : y ∈ ball (0 : X) r₂) ↦
    have hp := hQ y (ball_subset_closedBall (hall y hy').2.2.1)
    (hdisc _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1).1 _ (hall y hy').2.1.le
  refine ⟨t, ht, μ, hμ, r₂, hr₂, ?_, fun y hy' ↦ ?_⟩
  · refine contDiffOn_one_of_holderSpace (W := fun y ↦ Ψ (y, discJet J ι μ ξ₀ y))
      (f := fun q : ℂ × X ↦ beltramiDisc (rescaledCoeff J ι t q.2) (discJet J ι μ ξ₀ q.2) q.1)
      isOpen_ball (fun y hy' ↦ (hall y hy').1.contDiffWithinAt)
      (fun z p _ ↦ (hΨeq (p, discJet J ι μ ξ₀ p) z).1.symm) fun z hz p hp ↦ ?_
    have hdiff := ((hd p hp).1.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by norm_num) hz))).differentiableAt one_ne_zero
    rw [(hΨeq (p, discJet J ι μ ξ₀ p) ⟨z, ball_subset_closedBall hz⟩).2]
    exact hdiff.hasFDerivAt
  · obtain ⟨hC, -, h1, hb, hbel⟩ := hd y hy'
    exact ⟨(hall y hy').2.2.2.1, (hall y hy').2.2.2.2.1,
      (hQ y (ball_subset_closedBall (hall y hy').2.2.1)).2.2.2.2.1, hC, h1, hb, hbel⟩

/-- **The Cauchy–Riemann equation as complex linearity.** If `A² = -1` and the real-linear map
`D : ℂ → F` solves `D 1 + A (D i) = 0`, then `D (i ζ) = A (D ζ)` for every `ζ`. -/
private theorem apply_I_mul_eq_of_add_eq_zero {D : ℂ →L[ℝ] F} {A : F →L[ℝ] F}
    (hA : ∀ v, A (A v) = -v) (h : D 1 + A (D I) = 0) (ζ : ℂ) : D (I * ζ) = A (D ζ) := by
  have hJI : A (D I) = -D 1 := eq_neg_of_add_eq_zero_right h
  have hJ1 : A (D 1) = D I := by rw [eq_neg_of_add_eq_zero_left h, map_neg, hA, neg_neg]
  -- Both sides are real-linear in `ζ = re ζ + (im ζ) i`, and `i ζ = -(im ζ) + (re ζ) i`.
  have hv : ζ = ζ.re • (1 : ℂ) + ζ.im • I := by simp
  have hIv : I * ζ = (-ζ.im) • (1 : ℂ) + ζ.re • I := by simp [Complex.ext_iff]
  rw [hIv, map_add, map_smul, map_smul]
  conv_rhs => rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hJ1, hJI]
  rw [smul_neg, neg_smul]
  abel

/-- A real-linear map `D : ℂ → F` with `D i = i D 1` is multiplication `ζ ↦ ζ • D 1`. -/
private theorem apply_eq_smul_of_apply_I {D : ℂ →L[ℝ] F} (h : D I = I • D 1) (ζ : ℂ) :
    D ζ = ζ • D 1 := by
  have hv : ζ = ζ.re • (1 : ℂ) + ζ.im • I := by simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, h]
  conv_rhs => rw [← Complex.re_add_im ζ]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- **A `C¹` map foliated by `J`-holomorphic discs through the transverse points.** There is a
`C¹` map `Φ` on a product of balls `|z| < ε`, `‖y‖ < r` such that each slice `z ↦ Φ (z, y)` is a
`J`-holomorphic disc through `ι y` with first jet `ξ₀`. -/
private theorem exists_disc_chart [FiniteDimensional ℂ F] [FiniteDimensional ℝ X]
    (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) (ξ₀ : F) :
    ∃ ε > 0, ∃ r > 0, ∃ Φ : ℂ × X → F, ContDiffOn ℝ 1 Φ (ball 0 ε ×ˢ ball 0 r) ∧
      ∀ y ∈ ball (0 : X) r, Φ (0, y) = ι y ∧ fderiv ℝ (fun z ↦ Φ (z, y)) 0 1 = ξ₀ ∧
        ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ (fun z ↦ Φ (z, y)) z 1 +
          J (Φ (z, y)) (fderiv ℝ (fun z ↦ Φ (z, y)) z I) = 0 := by
  obtain ⟨t, ht, μ, hμ, r, hr, hV, hy⟩ := exists_beltramiDisc_family (ι := ι) hJ hJ0 hJJ ξ₀
  have hε : 0 < t * μ / 2 := by positivity
  refine ⟨t * μ / 2, hε, r, hr, fun q ↦ ι q.2 + centreMap J (ι q.2)
    (t • beltramiDisc (rescaledCoeff J ι t q.2) (discJet J ι μ ξ₀ q.2) ((t * μ)⁻¹ • q.1)), ?_,
    fun y hy' ↦ ?_⟩
  · -- The rescaled discs, the linear coordinate changes and the centres are `C¹`.
    have hmaps : MapsTo (fun q : ℂ × X ↦ ((t * μ)⁻¹ • q.1, q.2)) (ball 0 (t * μ / 2) ×ˢ ball 0 r)
        (ball 0 1 ×ˢ ball 0 r) := fun q hq ↦ by
      refine ⟨?_, hq.2⟩
      have h := hq.1
      rw [mem_ball_zero_iff] at h ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
      linarith
    have hdisc := (hV.comp ((contDiff_fst.const_smul (t * μ)⁻¹).prodMk contDiff_snd).contDiffOn
      hmaps).const_smul t
    have hB : ContDiffOn ℝ 1 (fun q : ℂ × X ↦ centreMap J (ι q.2))
        (ball 0 (t * μ / 2) ×ˢ ball 0 r) := fun q hq ↦
      (((hy q.2 hq.2).2.1.of_le (by norm_num)).comp (f := Prod.snd) q
        contDiffAt_snd).contDiffWithinAt
    exact (ι.contDiff.comp contDiff_snd).contDiffOn.add (hB.clm_apply hdisc)
  · obtain ⟨hB, -, hK, hvC, hv1, hvb, hvbel⟩ := hy y hy'
    obtain ⟨huC, hu1, hu⟩ := rescaled_beltrami_disc (K := recenter J ι y) ht hμ hvC
      (beltramiDisc_apply_zero _ _) hv1 hvb hvbel hK
    have hd : ∀ z ∈ ball (0 : ℂ) (t * μ / 2), DifferentiableAt ℝ (fun z ↦ t •
        beltramiDisc (rescaledCoeff J ι t y) (discJet J ι μ ξ₀ y) ((t * μ)⁻¹ • z)) z :=
      fun z hz ↦ (huC.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    refine ⟨by simp, ?_, fun z hz ↦ fderiv_one_add_apply_fderiv_I_eq_zero_of_recenter (hd z hz)
      (hu z hz) hB⟩
    -- The first jet `(i + J (ι y)) (i + J (ι y))⁻¹ ξ₀ = ξ₀`.
    have h := ((centreMap J (ι y)).hasFDerivAt.comp 0 (hd 0 (mem_ball_self hε)).hasFDerivAt
      |>.const_add (ι y))
    simp only [Function.comp_def] at h
    beta_reduce
    rw [h.fderiv, ContinuousLinearMap.comp_apply, hu1, ← mul_apply_eq_comp,
      Ring.mul_inverse_cancel _ hB, one_apply_eq_self]

/-- **A chart foliated by `J`-holomorphic discs, in which `J` is block triangular.** Let `J` be
a field of real endomorphisms of a finite-dimensional complex normed space `F`, of class `C³` near
`0`, equal to `i` at `0` and squaring to `-1` near `0`, as for an almost complex structure written
in coordinates centred at a point where it is standard. Let `ξ₀ ∈ F` and let `ι : X → F` be a
real-linear parametrization of a complement of the complex line through `ξ₀`, in the sense that
`(ζ, y) ↦ ζ ξ₀ + ι y` is a bijection `ℂ × X → F`.

Then there is a `C¹` diffeomorphism `Φ` from a neighbourhood of `(0, 0)` in `ℂ × X` onto an open
subset of `F`, with `C¹` inverse, such that:

* for every `y`, the slice `z ↦ Φ (z, y)` is a disc through the transverse point `ι y`,
  `Φ (0, y) = ι y`, with first jet `∂ₛΦ (0, y) = ξ₀`;
* the derivative of `Φ` at `(0, 0)` is `(ζ, y) ↦ ζ ξ₀ + ι y`;
* the slices are `J`-holomorphic: `DΦ(q) (i ζ, 0) = J (Φ q) (DΦ(q) (ζ, 0))` at every point `q`.

In the coordinates of the inverse chart `Ψ = Φ⁻¹`, the last property says that the pushed forward
structure `Ψ_* J = DΦ⁻¹ ∘ J ∘ DΦ` preserves the factor `ℂ × 0` and acts there as `i`: it has the
block form `[[i, J₃], [0, J₄]]`. Since `J 0 = i`, at `(0, 0)` the pushed forward structure is
`DΦ(0)⁻¹ ∘ i ∘ DΦ(0)` for the derivative `DΦ(0) (ζ, y) = ζ ξ₀ + ι y` above; when `ι` is complex
linear, so is `DΦ(0)`, and then `J₃ = 0` and `J₄ = i` at `(0, 0)`. -/
theorem exists_openPartialHomeomorph_fderiv_apply_I_mul_eq [FiniteDimensional ℂ F]
    {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {ξ₀ : F}
    {ι : X →L[ℝ] F} (hbij : Bijective fun q : ℂ × X ↦ q.1 • ξ₀ + ι q.2) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × X) F, ((0 : ℂ), (0 : X)) ∈ Φ.source ∧
      ContDiffOn ℝ 1 Φ Φ.source ∧ ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      (∀ y, ((0 : ℂ), y) ∈ Φ.source → Φ (0, y) = ι y ∧ fderiv ℝ (fun z ↦ Φ (z, y)) 0 1 = ξ₀) ∧
      (∀ ζ y, fderiv ℝ Φ (0, 0) (ζ, y) = ζ • ξ₀ + ι y) ∧
      ∀ q ∈ Φ.source, ∀ ζ : ℂ, fderiv ℝ Φ q (I * ζ, 0) = J (Φ q) (fderiv ℝ Φ q (ζ, 0)) := by
  -- `X` embeds into `F` through `ι`, so it is finite dimensional.
  have : FiniteDimensional ℝ X := FiniteDimensional.of_injective (ι : X →ₗ[ℝ] F) fun y y' h ↦
    congrArg Prod.snd (hbij.1 (a₁ := (0, y)) (a₂ := (0, y')) (by simpa using h))
  obtain ⟨ε, hε, r, hr, Φ, hΦ, hΦy⟩ := exists_disc_chart (ι := ι) hJ hJ0 hJJ ξ₀
  set S := ball (0 : ℂ) ε ×ˢ ball (0 : X) r
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  have h0S : ((0 : ℂ), (0 : X)) ∈ S := ⟨mem_ball_self hε, mem_ball_self hr⟩
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ Φ q := fun q hq ↦
    (hΦ.differentiableOn one_ne_zero q hq).differentiableAt (hS.mem_nhds hq)
  -- On `ℂ × 0`, the derivative of `Φ` is that of the slice, which is complex linear.
  have hblock : ∀ q ∈ S, (∀ v, J (Φ q) (J (Φ q) v) = -v) → ∀ ζ : ℂ,
      fderiv ℝ Φ q (I * ζ, 0) = J (Φ q) (fderiv ℝ Φ q (ζ, 0)) := fun q hq hJq ζ ↦ by
    have h := fderiv_slice_left (hdiff q hq)
    have hcr := (hΦy q.2 hq.2).2.2 q.1 hq.1
    simp only [Prod.mk.eta] at h hcr
    have hζ := congrArg (fun D ↦ D ζ) h
    have hIζ := congrArg (fun D ↦ D (I * ζ)) h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hζ hIζ
    rw [← hζ, ← hIζ, apply_I_mul_eq_of_add_eq_zero hJq hcr]
  -- The derivative at the origin.
  have hL : ∀ ζ y, fderiv ℝ Φ (0, 0) (ζ, y) = ζ • ξ₀ + ι y := fun ζ y ↦ by
    rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right (hdiff _ h0S)]
    obtain ⟨hΦ0, h1, hcr⟩ := hΦy 0 (mem_ball_self hr)
    have hJ00 : ∀ v, J (Φ (0, 0)) v = I • v := by rwa [hΦ0, map_zero]
    have hI := apply_I_mul_eq_of_add_eq_zero (fun v ↦ by simp [hJ00, smul_smul]) (hcr 0
      (mem_ball_self hε)) 1
    rw [mul_one, hJ00, h1] at hI
    have hy : (fun y ↦ Φ (0, y)) =ᶠ[𝓝 (0 : X)] ι :=
      Filter.mem_of_superset (ball_mem_nhds 0 hr) fun y hy ↦ (hΦy y hy).1
    rw [apply_eq_smul_of_apply_I (by rw [hI, h1]), h1, hy.fderiv_eq, ι.fderiv]
  -- The inverse function theorem at the origin, where the derivative is the bijection `L`, on the
  -- open set where `J² = -1`.
  set L : (ℂ × X) ≃L[ℝ] F := (LinearEquiv.ofBijective (((ContinuousLinearMap.fst ℝ ℂ X).smulRight
    ξ₀ + ι.comp (ContinuousLinearMap.snd ℝ ℂ X) : ℂ × X →L[ℝ] F) : ℂ × X →ₗ[ℝ] F)
      hbij).toContinuousLinearEquiv
  have hL' : (L : ℂ × X →L[ℝ] F) = fderiv ℝ Φ (0, 0) :=
    ContinuousLinearMap.ext fun q ↦ by simpa [L] using (hL q.1 q.2).symm
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.mp hJJ
  have hT : IsOpen (S ∩ Φ ⁻¹' U) := hΦ.continuousOn.isOpen_inter_preimage hS hUo
  have h0T : ((0 : ℂ), (0 : X)) ∈ S ∩ Φ ⁻¹' U :=
    ⟨h0S, by rw [mem_preimage, (hΦy 0 (mem_ball_self hr)).1, map_zero]; exact h0U⟩
  obtain ⟨Θ, rfl, h0Θ, hΘT, hΘinv⟩ :=
    ContDiffOn.exists_openPartialHomeomorph (hΦ.mono inter_subset_left) hT h0T le_rfl hL'
  exact ⟨Θ, h0Θ, hΦ.mono fun q hq ↦ (hΘT hq).1, hΘinv,
    fun y hy ↦ ⟨(hΦy y (hΘT hy).1.2).1, (hΦy y (hΘT hy).1.2).2.1⟩, hL,
    fun q hq ↦ hblock q (hΘT hq).1 (hU _ (hΘT hq).2)⟩

end Chart

end TauCeti
