/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Analysis.Sobolev.Cylinder.Frame
import TauCeti.Geometry.Symplectic.AlmostComplex.Frame
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.FrameTrivialization

/-!
# The linearized Floer operator in unitary frames near the ends

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`. This file collects the pointwise facts by which the linearized Floer operator
`D_u - c(s)` along a map `u` of the cylinder, read in a frame `Φ` carrying `i` to `J(z, u z)`,
becomes an operator with principal part `∂s + i ∂t` whose ends are invertible stationary models.
They are shared by the Fredholm theory on weighted spaces
(`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_of_cylindrical_of_compatible`)
and on `W^{1,p}`
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_unitaryFrame`: every `ω`-compatible structure `J` has a unitary frame `G J`, invertible,
  symplectic from `Im ⟪·, ·⟫` to `ω` and carrying `i` to `J`, depending `C²` on `C²` families.
* `exists_loop_isInvertible_jetOperator_stationaryJetCoeff`: read in a loop of unitary frames,
  `S_t - δ J_t`, `S_t = dX_{H_t}(x(t))`, becomes a loop `T` on the circle, and when its return map
  is nondegenerate the stationary cylinder operator `∂s + i (∂t - T_t)` is an isomorphism
  `W^{1,p} ≃ Lᵖ` for every `2 ≤ p < ∞`.
* `floerLinearizationCoeff_sub_smul_eq_of_eventuallyEq`: where the data, the map and the weight
  slope are those of a stationary cylinder, the zeroth-order part of `D_u - c(s)` is that of
  `∂s + J_t (∂t - (S_t - δ J_t))`.
* `firstOrderJetCoeff_frame_eq_stationaryJetCoeff`: there, read in a frame equal to a loop of
  frames, `D_u - c(s)` is the stationary cylinder operator `∂s + i (∂t - T_t)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  on real Cauchy–Riemann operators in unitary trivializations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure frameJetCoeff)

section UnitaryFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Unitary frames in a complex inner product space.** When `ω = Im ⟪·, ·⟫`, every
`ω`-compatible structure `J` has a frame `G J`, invertible, symplectic from `Im ⟪·, ·⟫` to `ω` and
carrying `i` to `J`, which depends `C²` on `J` along `C²` families `J(z, y)` over the cylinder and
the target (`TauCeti.SymplecticForm.unitaryFrame` for the inner product `Re ⟪·, ·⟫`). -/
theorem exists_unitaryFrame (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) :
    ∃ G : AlmostComplexStructure F → F →L[ℝ] F,
      (∀ {K : (ℝ × ℝ) × F → AlmostComplexStructure F},
        (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
          (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q)) ∧
      ∀ J, ω.Compatible J → (G J).IsInvertible ∧ (∀ v, J (G J v) = G J (Complex.I • v)) ∧
        ∀ v w, ω (G J v) (G J w) = (inner ℂ v w).im := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hg (v w : F) : ω v (AlmostComplexStructure.ofComplexModule F w) = inner ℝ v w :=
    ω.apply_ofComplexModule_eq_inner hω v w
  refine ⟨ω.unitaryFrame, fun hK hKc ↦ hK.unitaryFrame hKc,
    fun J hJ ↦ ⟨hJ.isInvertible_unitaryFrame, fun v ↦ ?_, fun v w ↦ ?_⟩⟩
  · rw [hJ.apply_unitaryFrame hg, AlmostComplexStructure.ofComplexModule_apply]
  · rw [hJ.apply_unitaryFrame_unitaryFrame hg, hω]

end UnitaryFrame

section EndModel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The end model in a unitary frame.** Let `x` be a one-periodic orbit of a one-periodic,
jointly `C³` Hamiltonian `H`, let `Φ_t` be a `C²` one-periodic loop of invertible maps of `F`
carrying `Im ⟪·, ·⟫` to `ω` and `i` to `J_t`, and let `δ` be such that `S_t - δ J_t`,
`S_t = dX_{H_t}(x(t))`, has a nondegenerate return map. Read in the frame, `S - δ J` becomes a loop
`T` on the circle, and the stationary cylinder operator `∂s + i (∂t - T_t)` is an isomorphism
`W^{1,p}(ℝ × S¹, F) ≃ Lᵖ(ℝ × S¹, F)` for every `2 ≤ p < ∞`. -/
theorem exists_loop_isInvertible_jetOperator_stationaryJetCoeff (ω : SymplecticForm F)
    {H : ℝ → F → ℝ} (hH : ContDiff ℝ 3 (uncurry H)) (hHp : Periodic H 1) {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    {Je : ℝ → AlmostComplexStructure F} {Φ : ℝ → F →L[ℝ] F} (hΦ : ContDiff ℝ 2 Φ)
    (hΦp : Periodic Φ 1) (hΦi : ∀ t, (Φ t).IsInvertible)
    (hΦω : ∀ t v w, ω (Φ t v) (Φ t w) = (inner ℂ v w).im)
    (hΦJ : ∀ t v, Je t (Φ t v) = Φ t (Complex.I • v)) (hJep : Periodic Je 1) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (Je t).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ T t) =
        trivializedCoeff Φ (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
          δ • (Je t).toLinearMap.toContinuousLinearMap) ∧
      ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
          (W1p F p).subtypeL).IsInvertible := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- `S_t = dX_{H_t}(x(t))` is a `C¹` one-periodic loop of infinitesimally symplectic maps.
  have hS₁ := ω.contDiff_fderiv_hamiltonianVectorField_comp (n := 1) hH
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx)
  have hSp := ω.periodic_fderiv_hamiltonianVectorField_comp hHp hxp
  -- `J_t = Φ_t i Φ_t⁻¹` is a `C¹` one-periodic loop of `ω`-compatible structures.
  have hJec (t : ℝ) : ω.Compatible (Je t) :=
    ω.compatible_of_isInvertible_of_forall_eq_im_inner (hΦi t) (hΦω t) (hΦJ t)
  have hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap := by
    have heq : (fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) = fun t ↦
        Φ t ∘L (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap ∘L
          (Φ t).inverse := funext fun t ↦ ContinuousLinearMap.ext fun v ↦ by
      conv_lhs => rw [← (hΦi t).self_apply_inverse v]
      simp [hΦJ, AlmostComplexStructure.ofComplexModule_apply]
    rw [heq]
    exact (hΦ.of_le one_le_two).clm_comp
      (contDiff_const.clm_comp ((hΦ.clm_inverse hΦi).of_le one_le_two))
  have hJep' : Periodic (fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) 1 := fun t ↦ by
    simp only [hJep t]
  -- `S_t - δ J_t` is infinitesimally symplectic, as both `S_t` and `J_t` are.
  have hSω (t : ℝ) (v w : F) :
      ω ((fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (Je t).toLinearMap.toContinuousLinearMap) v) w +
      ω v ((fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (Je t).toLinearMap.toContinuousLinearMap) w) = 0 := by
    have h₁ := ω.apply_fderiv_hamiltonianVectorField_add (H := H t)
      (((hH.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt (x := x t)) v w
    have h₂ := (hJec t).invariant.apply_add_apply_eq_zero v w
    simp only [sub_apply, smul_apply, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
    linear_combination h₁ - δ * h₂
  obtain ⟨T, hT, hT₁, hTω, hTdet⟩ := ω.exists_loop_eq_trivializedCoeff hΦ hΦp hΦi hΦω
    (hS₁.sub (hJe.const_smul δ)) (hSp.sub (hJep'.smul δ)) hSω hdet
  exact ⟨T, hT,
    Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hT₁ hTω hTdet hp hpt⟩

end EndModel

section Point

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a point where the Floer data, the map and the weight slope are those of the stationary
cylinder over an orbit `x` of an end Hamiltonian `H`, with almost complex structures `J_t` and
slope `δ`, the zeroth-order part of `D_u - c(s)` is that of `∂s + J_t (∂t - (S_t - δ J_t))`,
`S_t = dX_{H_t}(x(t))`, at `t = z.2`. -/
theorem floerLinearizationCoeff_sub_smul_eq_of_eventuallyEq (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {c : ℝ → ℝ} {Je : ℝ → V → AlmostComplexStructure V} {He : ℝ → V → ℝ} {xe : ℝ → V}
    (hxe : ∀ t, HasDerivAt xe (ω.hamiltonianVectorField (He t) (xe t)) t) {δ : ℝ} {z : ℝ × ℝ}
    (hJz : J z = Je z.2) (hKs : Ks z = 0) (hKt : Kt z = He z.2)
    (hu : u =ᶠ[𝓝 z] fun w ↦ xe w.2) (hc : c z.1 = δ) :
    ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        c z.1 • ContinuousLinearMap.id ℝ V =
      -(Je z.2 (xe z.2)).toLinearMap.toContinuousLinearMap.comp
        (fderiv ℝ (ω.hamiltonianVectorField (He z.2)) (xe z.2) -
          δ • (Je z.2 (xe z.2)).toLinearMap.toContinuousLinearMap) := by
  -- The coefficient only sees the data at `z`, `u z` and `du(z)`, which are stationary.
  have hcoeff : ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      Ks Kt u z = ω.floerLinearizationCoeff
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ He w.2) (fun w ↦ xe w.2) z := by
    rw [ω.floerLinearizationCoeff_congr_data u
      (J' := fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ He w.2) (by simp only [hJz]) hKs hKt]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [floerLinearizationCoeff_apply, floerLinearizationCoeff_apply, hu.fderiv_eq,
      hu.eq_of_nhds]
  -- At the stationary cylinder, the zeroth-order part is `-J_t S_t`.
  have hstat (v : V) : ω.floerLinearizationCoeff
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ He w.2)
        (fun w ↦ xe w.2) z v =
      -Je z.2 (xe z.2) (fderiv ℝ (ω.hamiltonianVectorField (He z.2)) (xe z.2) v) := by
    have h := congrArg (fun M ↦ M z (v, 0, 0)) (ω.floerJetCoeff_eq_stationaryJetCoeff Je He hxe)
    simpa [floerJetCoeff_apply, Floer.stationaryJetCoeff_apply] using h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [hcoeff, sub_apply, hstat, hc]
  simp only [smul_apply, id_apply, comp_sub, comp_smulₛₗ, RingHom.id_apply, neg_sub, sub_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.apply_apply, smul_neg]
  abel

end Point

section FramePoint

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The operator in the frame at a stationary point.** At a point where the Floer data, the map,
the weight slope and the frame `Φ` are those of the stationary cylinder over an orbit `x` of an end
Hamiltonian `H`, with structures `J_t`, slope `δ` and a loop of frames `Φ_t` carrying `i` to
`J_t(x(t))`, the operator `D_u - c(s)` read in the frame `Φ` has the coefficient field of the
stationary cylinder operator `∂s + i (∂t - T_t)`, where `T` is `S_t - δ J_t(x(t))` read in the loop
of frames, `S_t = dX_{H_t}(x(t))`. -/
theorem firstOrderJetCoeff_frame_eq_stationaryJetCoeff (ω : SymplecticForm F)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {u : ℝ × ℝ → F}
    {c : ℝ → ℝ} {Φ : ℝ × ℝ → F →L[ℝ] F} {Je : ℝ → F → AlmostComplexStructure F}
    {He : ℝ → F → ℝ} {xe : ℝ → F}
    (hxe : ∀ t, HasDerivAt xe (ω.hamiltonianVectorField (He t) (xe t)) t)
    {Φe : ℝ → F →L[ℝ] F} (hΦei : ∀ t, (Φe t).IsInvertible)
    (hΦeJ : ∀ t v, Je t (xe t) (Φe t v) = Φe t (Complex.I • v)) {δ : ℝ} {z : ℝ × ℝ}
    (hJz : J z = Je z.2) (hKs : Ks z = 0) (hKt : Kt z = He z.2)
    (hu : u =ᶠ[𝓝 z] fun w ↦ xe w.2) (hc : c z.1 = δ) (hΦ : Φ =ᶠ[𝓝 z] fun w ↦ Φe w.2) :
    firstOrderJetCoeff ((Φ z).inverse.comp
        ((J z (u z)).toLinearMap.toContinuousLinearMap.comp (Φ z)))
      ((Φ z).inverse.comp ((ω.floerLinearizationCoeff
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
          c z.1 • ContinuousLinearMap.id ℝ F).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
        (J z (u z)).toLinearMap.toContinuousLinearMap.comp (fderiv ℝ Φ z (0, 1)))) =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (trivializedCoeff Φe fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (He t)) (xe t) -
          δ • (Je t (xe t)).toLinearMap.toContinuousLinearMap) z := by
  have hJu : J z (u z) = Je z.2 (xe z.2) := by rw [hJz, hu.eq_of_nhds]
  rw [ω.floerLinearizationCoeff_sub_smul_eq_of_eventuallyEq hxe hJz hKs hKt hu hc, hJu,
    hΦ.fderiv_eq, hΦ.eq_of_nhds, Floer.stationaryJetCoeff_eq_firstOrderJetCoeff]
  exact firstOrderJetCoeff_frame_loop_eq
    (J := fun t ↦ (Je t (xe t)).toLinearMap.toContinuousLinearMap)
    (J₀ := fun _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
    (S := fun w ↦ fderiv ℝ (ω.hamiltonianVectorField (He w.2)) (xe w.2) -
      δ • (Je w.2 (xe w.2)).toLinearMap.toContinuousLinearMap) hΦei
    (fun t ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [hΦeJ, AlmostComplexStructure.ofComplexModule_apply]) z

end FramePoint

end TauCeti.SymplecticForm
