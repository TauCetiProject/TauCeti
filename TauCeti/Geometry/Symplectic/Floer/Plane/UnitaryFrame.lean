/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Truncation
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Existence
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame.Matching
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Compactness.Compact

/-!
# Unitary frames along a PSS plane which are orbit frames on the end

Let `u : ℂ → M` be a map of a PSS plane into a closed symplectic manifold `(M, σ)`, with compatible
almost complex structures `J z`, which converges along the end to a contractible one-periodic orbit
`x` of a Hamiltonian `H`. The linearized Floer operator along `u` is an operator on functions with
values in a fixed complex inner product space `F` once a unitary frame `χ z : F ≃ T_(u z) M` of
`u^* TM` over the whole plane is given, and its behaviour on the end is known if there `χ` is a
unitary frame near the orbit: `χ z = Θ_t(u z)`, for the angular coordinate `t` of `z` and
a family `Θ_t(y) : F → T_y M` as in `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`. This file
constructs such a frame.

Every frame near the orbit gives a frame of `u^* TM` far out on the end, but it need not extend over
the plane: the obstruction is a winding number. Conversely the plane is contractible, so `u^* TM`
has a unitary frame over all of it. On the end the two differ by a family `k(s, t)` of unitary
automorphisms of `F`. The global frame is changed there so that `k` does not depend on the height
`s` far out, and the frame near the orbit is composed with the loop `t ↦ k(t)`, which gives another
unitary frame near the orbit.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `exists_contMDiff_unitary_frame_eq_comp_loop`: a `Cⁿ` unitary frame along a map of the plane which
  far out on the end is a given one, up to a loop of unitary automorphisms.
* `exists_contMDiff_unitary_frame_isUnitaryOrbitFrame`: a `Cⁿ` unitary frame along a map of the
  plane converging to a periodic orbit which far out on the end is a unitary frame near the orbit.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 12.1 and Appendix C (trivializations over surfaces with boundary).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti.Manifold
open TauCeti.Complex (realChart realChart_apply realChart_mk)
open scoped ContDiff Manifold Topology Real

namespace TauCeti.Floer.PSSPlane

local notation "𝕀" => unitInterval

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

/-! ### The retraction of the end -/

/-- The points of the plane, in real coordinates, whose signed height on the end is more than
`T`. -/
private def endPart (T : ℝ) : Set (ℝ × ℝ) :=
  {z | Real.exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖}

private theorem mem_endPart {T : ℝ} {z : ℝ × ℝ} :
    z ∈ endPart T ↔ Real.exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖ := Iff.rfl

private theorem isOpen_endPart (T : ℝ) : IsOpen (endPart T) := by
  simpa only [endPart] using
    isOpen_lt continuous_const Complex.equivRealProdCLM.symm.continuous.norm

private theorem realChart_mem_endPart (p : PSSPlane) {T : ℝ} {ζ : ℝ × ℝ} :
    realChart p.cylindricalEndLift ζ ∈ endPart T ↔ T < p.endSign * ζ.1 :=
  mem_endPart.trans p.exp_lt_norm_symm_realChart_cylindricalEndLift_iff

private theorem exists_eq_realChart_of_mem_endPart (p : PSSPlane) {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ endPart T) :
    ∃ ζ : ℝ × ℝ, T < p.endSign * ζ.1 ∧ realChart p.cylindricalEndLift ζ = z := by
  obtain ⟨ζ, hζ, -, hζz⟩ := p.exists_realChart_cylindricalEndLift_eq (mem_endPart.1 hz)
  exact ⟨ζ, hζ, hζz⟩

private theorem endPart_mono {T T' : ℝ} (h : T ≤ T') : endPart T' ⊆ endPart T := fun _ hz ↦
  mem_endPart.2 <| (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h Real.two_pi_pos.le)).trans_lt
    (mem_endPart.1 hz)

/-- **The retraction of the end.** For heights `T < T'` there is a smooth map `r` of the part of the
end above a height `b ∈ (T, T')` into itself which fixes the points of height at most some
`c ∈ (b, T')` and moves every point of height at least `T'` down to the height `T'`, at the same
angle. -/
private theorem exists_retraction_endPart (p : PSSPlane) {T T' : ℝ} (hTT' : T < T') :
    ∃ b c : ℝ, T < b ∧ b < c ∧ c < T' ∧ ∃ r : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ r (endPart b) ∧
      MapsTo r (endPart b) (endPart b) ∧ (∀ z ∈ endPart b, z ∉ endPart c → r z = z) ∧
      ∀ ζ : ℝ × ℝ, T' ≤ p.endSign * ζ.1 → r (realChart p.cylindricalEndLift ζ) =
        realChart p.cylindricalEndLift (p.endSign * T', ζ.2) := by
  obtain ⟨b, hTb, hbT'⟩ := exists_between hTT'
  obtain ⟨c, hbc, hcT'⟩ := exists_between hbT'
  obtain ⟨P, hP, hPm, -, hPT', hPid⟩ := exists_contDiff_monotone_truncation hTb hbc.le hcT'
  -- The height of a point, and the retraction, which rescales it to the height `P`.
  let h (z : ℝ × ℝ) : ℝ := Real.log ‖Complex.equivRealProdCLM.symm z‖ / (2 * π)
  let r (z : ℝ × ℝ) : ℝ × ℝ := Real.exp (2 * π * (P (h z) - h z)) • z
  have hlift (ζ : ℝ × ℝ) : h (realChart p.cylindricalEndLift ζ) = p.endSign * ζ.1 := by
    simp only [h]
    rw [p.norm_symm_realChart_cylindricalEndLift, Real.log_exp,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hr (ζ : ℝ × ℝ) : r (realChart p.cylindricalEndLift ζ) =
      realChart p.cylindricalEndLift (p.endSign * P (p.endSign * ζ.1), ζ.2) := by
    simp only [r, hlift]
    rw [realChart_apply, realChart_apply, ← map_smul, cylindricalEndLift_def,
      cylindricalEndLift_def, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    simp only [Complex.equivRealProdCLM_symm_apply]
    have hε : (p.endSign : ℂ) * p.endSign = 1 := mod_cast p.endSign_mul_endSign
    push_cast
    linear_combination -(2 * π * (P (p.endSign * ζ.1) : ℂ)) * hε
  refine ⟨b, c, hTb, hbc, hcT', r, fun z hz ↦ ContDiffAt.contDiffWithinAt ?_, fun z hz ↦ ?_,
    fun z hz hzc ↦ ?_, fun ζ hζ ↦ by rw [hr, hPT' _ hζ]⟩
  · have hz₀ : Complex.equivRealProdCLM.symm z ≠ 0 :=
      norm_pos_iff.1 ((Real.exp_pos _).trans (mem_endPart.1 hz))
    have hh : ContDiffAt ℝ ∞ h z :=
      ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt.norm ℝ hz₀).log
        (norm_ne_zero_iff.2 hz₀)).div_const _
    exact ((contDiffAt_const.mul ((hP.contDiffAt.comp z hh).sub hh)).exp).smul contDiffAt_id
  · obtain ⟨ζ, hζ, rfl⟩ := p.exists_eq_realChart_of_mem_endPart hz
    rw [hr, realChart_mem_endPart, ← mul_assoc, endSign_mul_endSign, one_mul]
    rcases le_total (p.endSign * ζ.1) c with h | h
    · rwa [hPid _ ⟨hζ.le, h⟩]
    · exact hbc.trans_le ((hPid c ⟨hbc.le, le_rfl⟩).ge.trans (hPm h))
  · obtain ⟨ζ, hζ, rfl⟩ := p.exists_eq_realChart_of_mem_endPart hz
    rw [realChart_mem_endPart, not_lt] at hzc
    rw [hr, hPid _ ⟨hζ.le, hzc⟩, ← mul_assoc, endSign_mul_endSign, one_mul]

/-! ### Matching a frame on the end -/

section Frame

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {u : ℝ × ℝ → M} {n : ℕ∞}

/-- **Unitary frames along a plane with a prescribed end, up to a loop.** Let `σ` be a nondegenerate
two-form on `M`, `u` a map of the plane into `M`, and `J z` complex structures on `T_(u z) M`
compatible with `σ` which form a `Cⁿ` map into the endomorphism bundle, so that `u` is `Cⁿ`. Let `ψ`
be a frame of `u^* TM` over the points `|w| > exp (2π T)` of the end of a PSS plane with end lift
`φ`, which is `Cⁿ`, complex linear for `J` and carries `Im ⟪·, ·⟫` to `σ`. Then for every `T' > T`
there are a frame `χ` of `u^* TM` with the same properties over the whole plane and a `Cⁿ` loop `g`
of unitary automorphisms of `F` with `χ = ψ ∘ g(t)` at the points `φ(s, t)` of height at least
`T'`. -/
theorem exists_contMDiff_unitary_frame_eq_comp_loop [T2Space M] [SigmaCompactSpace M]
    (p : PSSPlane) (h : σ.IsNondegenerate) {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (h.symplecticFormAt (u z)).Compatible (J z))
    (hJs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u z)
        (J z).toLinearMap.toContinuousLinearMap)
    {T T' : ℝ} (hTT' : T < T') {ψ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, ψ q.1 q.2⟩ : TangentBundle I M))
      ({z | Real.exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖} ×ˢ univ))
    (hψJ : ∀ z, Real.exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖ →
      ∀ v, ψ z (Complex.I • v) = J z (ψ z v))
    (hψσ : ∀ z, Real.exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖ →
      ∀ v w, σ.eval₂ (u z) (ψ z v) (ψ z w) = (inner ℂ v w).im) :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)) (g : ℝ → F ≃ₗᵢ[ℂ] F),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ z v, χ z (Complex.I • v) = J z (χ z v)) ∧
      (∀ z v w, σ.eval₂ (u z) (χ z v) (χ z w) = (inner ℂ v w).im) ∧
      (∀ v, ContDiff ℝ n fun t ↦ g t v) ∧ Periodic g 1 ∧
      ∀ ζ : ℝ × ℝ, T' ≤ p.endSign * ζ.1 → ∀ v, χ (realChart p.cylindricalEndLift ζ) v =
        ψ (realChart p.cylindricalEndLift ζ) (g ζ.2 v) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ F) :=
    ⟨(ψ 0).toLinearEquiv.finrank_eq.symm.trans (finrank_real_of_complex F)⟩
  obtain ⟨φ, hφ, hφJ, hφσ⟩ := h.exists_contMDiff_unitary_frame_of_contractible (G := F) hJ hJs
  obtain ⟨b, c, hTb, hbc, hcT', r, hr, hrb, hrc, hrT'⟩ := p.exists_retraction_endPart hTT'
  have hbT {z : ℝ × ℝ} (hz : z ∈ endPart b) : z ∈ endPart T := endPart_mono hTb.le hz
  -- The points of height at least `c` are closed, and `r` is the identity below them.
  obtain ⟨d, hbd, hdc⟩ := exists_between hbc
  have hC : IsClosed {z : ℝ × ℝ | Real.exp (2 * π * d) ≤ ‖Complex.equivRealProdCLM.symm z‖} :=
    isClosed_le continuous_const Complex.equivRealProdCLM.symm.continuous.norm
  obtain ⟨χ, k, hχ, hχJ, hχσ, -, hkn, -, hχψ⟩ :=
    SmoothTwoForm.exists_contMDiffOn_unitary_frame_eq_comp (Ω := univ) (isOpen_endPart b)
      (subset_univ _) (fun z hz ↦ mem_endPart.2 <| (Real.exp_lt_exp.2
        (mul_lt_mul_of_pos_left hbd Real.two_pi_pos)).trans_le hz) (isOpen_univ.sdiff hC)
      hφ.contMDiffOn (fun z _ ↦ hφJ z) (fun z _ ↦ hφσ z)
      (hψ.mono (prod_mono_left fun _ hz ↦ mem_endPart.1 (hbT hz)))
      (fun z hz ↦ hψJ z (mem_endPart.1 (hbT hz))) (fun z hz ↦ hψσ z (mem_endPart.1 (hbT hz)))
      (hr.of_le (mod_cast le_top)).contMDiffOn hrb
      fun z hz ↦ hrc z hz.1 fun hzc ↦ hz.2 (le_of_lt (mem_endPart.1 (endPart_mono hdc.le hzc)))
  have hbT' : b < p.endSign * (p.endSign * T') := by
    rw [← mul_assoc, endSign_mul_endSign, one_mul]
    exact hbc.trans hcT'
  refine ⟨χ, fun t ↦ k (realChart p.cylindricalEndLift (p.endSign * T', t)),
    contMDiffOn_univ.1 (univ_prod_univ ▸ hχ), fun z ↦ hχJ z (mem_univ z),
    fun z ↦ hχσ z (mem_univ z), fun v ↦ contDiff_iff_contDiffAt.2 fun t ↦ ?_,
    fun t ↦ by simp only [realChart_cylindricalEndLift_add_one], fun ζ hζ v ↦ ?_⟩
  · exact (hkn _ (p.realChart_mem_endPart.2 hbT') v).contDiffAt.comp (g := fun z ↦ k z v)
      (f := fun t ↦ realChart p.cylindricalEndLift (p.endSign * T', t)) t
        ((TauCeti.Complex.contDiff_realChart p.contDiff_cylindricalEndLift).comp
          (contDiff_const.prodMk contDiff_id)).contDiffAt
  · rw [hχψ _ (p.realChart_mem_endPart.2 ((hbc.trans hcT').trans_le hζ)), hrT' ζ hζ]

/-! ### Orbit frames on the end -/

variable [T2Space M] [I.Boundaryless] {H : ℝ → M → ℝ}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- **Uniform convergence along the end.** If the end loops of `u` converge to a one-periodic curve
`y`, then far out on the end the points `(t, u(φ(ε s, t)))` lie in any given neighbourhood of the
graph of `y` in `S¹ × M`, for all angles `t`. -/
private theorem exists_forall_mem_of_tendsto_endLoopMap (p : PSSPlane) {y : ℝ → M}
    (hux : ∀ t : 𝕀, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y t)))
    {W : Set (AddCircle (1 : ℝ) × M)} (hW : IsOpen W)
    (hyW : ∀ t : ℝ, ((t : AddCircle (1 : ℝ)), y t) ∈ W) (T₀ : ℝ) :
    ∃ T, T₀ ≤ T ∧ ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 →
      ((ζ.2 : AddCircle (1 : ℝ)), u (realChart p.cylindricalEndLift ζ)) ∈ W := by
  have hev : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ((t : AddCircle (1 : ℝ)), p.endLoopMap u (s, t)) ∈ W :=
    isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhds
      (g := fun t : ℝ ↦ ((t : AddCircle (1 : ℝ)), y t)) hW
      (fun t ht ↦ (((AddCircle.contMDiff_coe 1 0).continuous.tendsto t).comp
        tendsto_snd).prodMk_nhds (hux ⟨t, ht⟩)) fun t _ ↦ hyW t
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨max T₀ T, le_max_left _ _, fun ζ hζ ↦ ?_⟩
  -- Both coordinates have period one in the angle, so the angle can be taken in `[0, 1)`.
  have hper : Periodic (fun t : ℝ ↦ ((t : AddCircle (1 : ℝ)), p.endLoopMap u (p.endSign * ζ.1, t)))
      1 := fun t ↦ Prod.ext (AddCircle.coe_add_period 1 t) (p.periodic_endLoopMap u _ t)
  obtain ⟨t, ht, hζt⟩ := hper.exists_mem_Ico₀ one_pos ζ.2
  have h := hT _ ((le_max_right _ _).trans hζ) t (Ico_subset_Icc_self ht)
  have hζu : p.endLoopMap u (p.endSign * ζ.1, ζ.2) = u (realChart p.cylindricalEndLift ζ) := by
    rw [endLoopMap_apply, ← mul_assoc, endSign_mul_endSign, one_mul, ← realChart_mk]
  rw [← hζu]
  exact hζt ▸ h

omit [T2Space M] [I.Boundaryless] in
/-- **The frame on the end read from a frame near the orbit.** Let `Θ` be a family of maps
`F → T_y M` over an open subset `W` of `S¹ × M` which is `Cⁿ` and unitary for `Jₑ`, and suppose that
`(t, u(φ(ε s, t))) ∈ W` for the points of the end of height at least `T`. Then the maps `Θ_t(u z)`,
for the angular coordinate `t` of `z`, are a `Cⁿ` unitary frame of `u^* TM` beyond the height
`T`. -/
private theorem exists_unitary_frame_of_orbitFrame (p : PSSPlane)
    (hF : finrank ℝ F = finrank ℝ E) {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    {Jₑ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {T : ℝ}
    (hJe : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → J (realChart p.cylindricalEndLift ζ) =
      Jₑ ζ.2 (u (realChart p.cylindricalEndLift ζ)))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u) {W : Set (AddCircle (1 : ℝ) × M)} (hW : IsOpen W)
    (huW : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 →
      ((ζ.2 : AddCircle (1 : ℝ)), u (realChart p.cylindricalEndLift ζ)) ∈ W)
    {Θ : AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y}
    (hΘ : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent n
      (fun q : (AddCircle (1 : ℝ) × M) × F ↦ (⟨q.1.2, Θ q.1.1 q.1.2 q.2⟩ : TangentBundle I M))
      (W ×ˢ univ))
    (hΘW : ∀ (t : ℝ) y, ((t : AddCircle (1 : ℝ)), y) ∈ W → (Θ t y).IsInvertible ∧
      (∀ v, Θ t y (Complex.I • v) = Jₑ t y (Θ t y v)) ∧
      ∀ v w, σ.eval₂ y (Θ t y v) (Θ t y w) = (inner ℂ v w).im) :
    ∃ ψ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, ψ q.1 q.2⟩ : TangentBundle I M)) (endPart T ×ˢ univ) ∧
      (∀ z ∈ endPart T, ∀ v, ψ z (Complex.I • v) = J z (ψ z v)) ∧
      (∀ z ∈ endPart T, ∀ v w, σ.eval₂ (u z) (ψ z v) (ψ z w) = (inner ℂ v w).im) ∧
      ∀ ζ : ℝ × ℝ, T < p.endSign * ζ.1 → ∀ v, ψ (realChart p.cylindricalEndLift ζ) v =
        Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v := by
  classical
  -- The angular coordinate of a point of the plane, read in the circle.
  let a (z : ℝ × ℝ) : AddCircle (1 : ℝ) := (p.endCoord (Complex.equivRealProdCLM.symm z)).im
  have ha (ζ : ℝ × ℝ) : a (realChart p.cylindricalEndLift ζ) = ζ.2 := by
    simp only [a]
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
    refine (p.apply_im_endCoord_cylindricalEndLift (f := fun t : ℝ ↦ (t : AddCircle (1 : ℝ)))
      (AddCircle.coe_add_period 1) _).trans ?_
    rw [Complex.equivRealProdCLM_symm_apply_im]
  have haW {z : ℝ × ℝ} (hz : z ∈ endPart T) : (a z, u z) ∈ W := by
    obtain ⟨ζ, hζ, rfl⟩ := p.exists_eq_realChart_of_mem_endPart hz
    exact ha ζ ▸ huW ζ hζ.le
  have hacm {z : ℝ × ℝ} (hz : z ∈ endPart T) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) n a z :=
    ContMDiffAt.comp (g := fun q : ℂ × ℝ ↦ ((p.endCoord q.1).im : AddCircle (1 : ℝ)))
      (f := fun z ↦ (Complex.equivRealProdCLM.symm z, (0 : ℝ))) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) z
      (p.contMDiffAt_comp_im_endCoord (f := fun t (_ : ℝ) ↦ (t : AddCircle (1 : ℝ)))
        (fun t ↦ funext fun _ ↦ AddCircle.coe_add_period 1 t)
        ((AddCircle.contMDiff_coe 1 n).comp contMDiff_fst)
        (norm_pos_iff.1 ((Real.exp_pos _).trans (mem_endPart.1 hz))) 0)
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
  let ψ (z : ℝ × ℝ) : F ≃L[ℝ] TangentSpace I (u z) :=
    if h : (Θ (a z) (u z)).IsInvertible then h.toContinuousLinearEquiv
    else (ContinuousLinearEquiv.ofFinrankEq hF : F ≃L[ℝ] E)
  have hψ (ζ : ℝ × ℝ) (hζ : T < p.endSign * ζ.1) (v : F) :
      ψ (realChart p.cylindricalEndLift ζ) v =
        Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v := by
    have h := (hΘW _ _ (huW ζ hζ.le)).1
    rw [← ha ζ] at h ⊢
    simp [ψ, h]
  refine ⟨ψ, ?_, fun z hz v ↦ ?_, fun z hz v w ↦ ?_, hψ⟩
  · rintro ⟨z, v⟩ ⟨hz, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine ((hΘ.contMDiffAt (x := ((a z, u z), v))
      (prod_mem_nhds (hW.mem_nhds (haW hz)) univ_mem)).comp (z, v)
        ((((hacm hz).prodMk hu.contMDiffAt).comp (z, v) contMDiffAt_fst).prodMk
          contMDiffAt_snd)).congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds ((isOpen_endPart T).mem_nhds hz) univ_mem] with q hq
    obtain ⟨ζ, hζ, hζq⟩ := p.exists_eq_realChart_of_mem_endPart hq.1
    simp only [comp_apply]
    rw [← hζq, hψ ζ hζ, ha]
  · obtain ⟨ζ, hζ, rfl⟩ := p.exists_eq_realChart_of_mem_endPart hz
    rw [hψ ζ hζ, hψ ζ hζ, hJe ζ hζ.le, (hΘW _ _ (huW ζ hζ.le)).2.1]
  · obtain ⟨ζ, hζ, rfl⟩ := p.exists_eq_realChart_of_mem_endPart hz
    rw [hψ ζ hζ, hψ ζ hζ, (hΘW _ _ (huW ζ hζ.le)).2.2]

/-- **Unitary frames along a plane which are orbit frames on the end.** Let `(M, σ)` be a closed
symplectic manifold, let `H` be a one-periodic Hamiltonian of class `Cⁿ⁺²`, `4 ≤ n ≤ ∞`, and let
`x` be a contractible one-periodic orbit of `H`. Let `u` be a `Cⁿ` map of a PSS plane into `M` whose
end loops converge to `x`, and let `J z` be almost complex structures on `M` compatible with `σ`,
`Cⁿ` near the graph of `u`, which beyond the height `T₀` on the end are a `Cⁿ` family `Jₑ(t)`
depending only on the angle. Let `F` be a complex inner product space of the real dimension of `M`.

Then there are a height `T ≥ T₀`, a unitary frame `Θ` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`) and a frame `χ z : F ≃ T_(u z) M` over the whole
plane, `Cⁿ` into the tangent bundle, complex linear for `J` and carrying `Im ⟪·, ·⟫` to `σ`, which
beyond the height `T` is `Θ_t(u z)`, where `t` is the angular coordinate of `z`. The orbit need not
be nondegenerate and `u` need not solve an equation. -/
theorem exists_contMDiff_unitary_frame_isUnitaryOrbitFrame [CompactSpace M] (p : PSSPlane)
    (hσ : σ.IsSymplectic) (hn : 4 ≤ n) (hF : finrank ℝ F = finrank ℝ E) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H))
    {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    {Jₑ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {T₀ : ℝ}
    (hJσ : ∀ z y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (J z y))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hJₑ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u)
    (hux : ∀ t : 𝕀, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.val t))) :
    ∃ T, T₀ ≤ T ∧ ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
      (Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y) (Ψ : ℝ → F →L[ℝ] E),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      SmoothTwoForm.IsSymplecticFrame σ (imInnerSymplecticForm F) u χ ∧
      (∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v)) ∧
      σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) H
        (x.val 0) Θ Ψ ∧
      ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → ∀ v,
        χ (realChart p.cylindricalEndLift ζ) v =
          Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v := by
  have hend (t : ℝ) : T₀ ≤ p.endSign * (p.endSign * T₀, t).1 := by
    rw [← mul_assoc, endSign_mul_endSign, one_mul]
  have hJₑe (t : ℝ) (y : M) : Jₑ t y = J (realChart p.cylindricalEndLift (p.endSign * T₀, t)) y :=
    (hJe _ (hend t) y).symm
  have hX := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hHs.of_le (by rw [one_add_one_eq_two]; exact le_add_self))
  have hflow := timeDependentFlowOf_contractiblePeriodicSolutions_apply hX x 0
  have hper := (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2
  obtain ⟨W, hW, hxW, Θ, Ψ, hΘ, hΘs, hΘW⟩ := hσ.exists_isUnitaryOrbitFrame (F := F) hn hH hHs
    (J := Jₑ) (fun t ↦ funext fun y ↦ by
      rw [hJₑe, hJₑe, realChart_cylindricalEndLift_add_one]) hJₑ
    (fun t y ↦ hJₑe t y ▸ hJσ _ y) hF
    (mem_timeDependentFlowDomain.2 <| IsCompleteVectorField.mem_flowDomain
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX) _ _)
    ((hflow 1).trans (by simpa using hper 0))
  obtain ⟨T, hT₀, hTW⟩ := p.exists_forall_mem_of_tendsto_endLoopMap hux hW
    (fun t ↦ hflow t ▸ hxW t) T₀
  obtain ⟨ψ, hψ, hψJ, hψσ, hψΘ⟩ := p.exists_unitary_frame_of_orbitFrame hF
    (J := fun z ↦ J z (u z)) (fun ζ hζ ↦ hJe ζ (hT₀.trans hζ) _) hu hW hTW hΘs hΘW
  obtain ⟨χ, g, hχ, hχJ, hχσ, hg, hg1, hχψ⟩ := p.exists_contMDiff_unitary_frame_eq_comp_loop
    hσ.isNondegenerate (J := fun z ↦ J z (u z)) (fun z ↦ hJσ z (u z))
    (fun z ↦ (hJ z).comp z (contMDiffAt_id.prodMk hu.contMDiffAt)) (lt_add_one T)
    (hψ.mono (prod_mono_left fun _ ↦ mem_endPart.2)) (fun z hz ↦ hψJ z (mem_endPart.2 hz))
    fun z hz ↦ hψσ z (mem_endPart.2 hz)
  refine ⟨T + 1, hT₀.trans (by linarith), χ,
    fun t y ↦ Θ t y ∘L (g t : F →L[ℂ] F).restrictScalars ℝ,
    fun t ↦ Ψ t ∘L (g t : F →L[ℂ] F).restrictScalars ℝ, hχ,
    ⟨hχ.continuous, fun z v w ↦ by rw [hχσ, imInnerSymplecticForm_apply]⟩,
    fun z v ↦ (hχJ z v).symm, hΘ.comp_unitary_loop
      (fun v ↦ (hg v).of_le (WithTop.coe_le_coe.2 hn)) hg1, fun ζ hζ v ↦ ?_⟩
  rw [hχψ ζ hζ, hψΘ ζ ((lt_add_one T).trans_le hζ)]
  simp

end Frame

end TauCeti.Floer.PSSPlane
