/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap

/-!
# The linearized Floer operator of a manifold on conformal jets, in a complex frame

Let `u` be a map from an open set of the plane to a manifold `M` and `Φ z : F → T_{u z} M` a frame
along `u`, modelled on a finite-dimensional complex vector space `F`, which carries `i` to the
almost complex structure `J` along `u`. Read in this frame the linearized Floer operator `D_u`
(`TauCeti.SmoothTwoForm.floerLinearization`) is the operator `∂_s + i ∂_t + C` on maps into `F`,
with `C` the zeroth-order coefficient `TauCeti.SmoothTwoForm.floerFrameCoeff`. For a conformal
weight `ρ` on the domain, the elements of the Sobolev space `W^{1,2}` of the metric `ρ (ds² + dt²)`
are the jets `(√ρ ζ, ∂_s ζ, ∂_t ζ)`, and the operator acts on them through the coefficient field

`M(z) (a, b, c) = b + i c + ρ(z)^(-1/2) C(z) a`

(`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`). This is the frame version, for a map into a
manifold, of `TauCeti.SymplecticForm.floerConformalJetCoeff`.

* It depends on `u` and `Φ` only through the frame as a family of maps into the tangent bundle
  (`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff_congr`).
* On the jet of `ζ` it is the linearized operator: `Φ (M (jet ζ)) = D_u (Φ ζ)`
  (`TauCeti.SmoothTwoForm.apply_floerFrameConformalJetCoeff_jet`).
* It is continuous where the data and the frame are `C¹` along `u`
  (`TauCeti.SmoothTwoForm.continuousAt_floerFrameConformalJetCoeff`).
* Read along a conformal band chart `φ` of the domain, at a point where `u` solves the Floer
  equation, it is the rotation `r⁻¹ (a + b i)` of the chart followed by the coefficient field on
  jets of the operator of the pulled-back data along `u ∘ φ` in the frame `Φ ∘ φ`
  (`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff_comp_transferCoeff`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix B (the linearized operator in a unitary trivialization).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the linearized operator on surfaces with cylindrical ends.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

section Definition

variable (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
  (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)

/-- The coefficient field on the conformal jets `(√ρ ζ, ∂_s ζ, ∂_t ζ)` of the linearized Floer
operator along `u` read in a complex frame `Φ`: at `z`, the linear map
`(a, b, c) ↦ b + i c + ρ(z)^(-1/2) C(z) a`, where `C` is the zeroth-order coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff`. -/
def floerFrameConformalJetCoeff (Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)) (z : ℝ × ℝ) :
    F × F × F →L[ℝ] F :=
  firstOrderJetCoeff (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
    ((√(ρ z))⁻¹ • ω.floerFrameCoeff cov J Ks Kt u Φ z)

/-- The coefficient field on conformal jets is that of `∂_s + i ∂_t + ρ^(-1/2) C`. -/
theorem floerFrameConformalJetCoeff_def (Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)) (z : ℝ × ℝ) :
    ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ z = firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • ω.floerFrameCoeff cov J Ks Kt u Φ z) :=
  (rfl)

/-- The coefficient field on conformal jets, evaluated on a jet. -/
theorem floerFrameConformalJetCoeff_apply (Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)) (z : ℝ × ℝ)
    (v : F × F × F) :
    ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ z v =
      v.2.1 + Complex.I • v.2.2 + (√(ρ z))⁻¹ • ω.floerFrameCoeff cov J Ks Kt u Φ z v.1 := by
  rw [floerFrameConformalJetCoeff_def, firstOrderJetCoeff_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply]

variable {u} in
/-- The coefficient field on conformal jets depends on the map `u` and the frame `Φ` only through
the frame as a family of maps into the tangent bundle. -/
theorem floerFrameConformalJetCoeff_congr {u' : ℝ × ℝ → M} {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)}
    {Φ' : ∀ w, F →L[ℝ] TangentSpace I (u' w)}
    (h : ∀ w v, (⟨u' w, Φ' w v⟩ : TangentBundle I M) = ⟨u w, Φ w v⟩) :
    ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u' Φ' =
      ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ := by
  obtain rfl : u' = u := funext fun w ↦ congrArg TotalSpace.proj (h w 0)
  obtain rfl : Φ' = Φ := funext fun w ↦ ContinuousLinearMap.ext fun v ↦
    TotalSpace.mk_injective (F := E) (u' w) (h w v)
  rfl

variable {ρ J Ks Kt u} in
/-- **The coefficient field computes the linearized operator.** Let `Φ` be a frame along `u` which
is invertible at `z`, carries `i` to `J` there, and is differentiable at `z` as a map into the
tangent bundle. On the conformal jet of a map `ζ` into `F` differentiable at `z`, the coefficient
field gives `D_u (Φ ζ)` read in the frame. -/
theorem apply_floerFrameConformalJetCoeff_jet {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {z : ℝ × ℝ}
    (hρ : 0 < ρ z) (hΦi : (Φ z).IsInvertible)
    (hΦ : ∀ v, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) z)
    (hJΦ : ∀ v, J z (u z) (Φ z v) = Φ z (Complex.I • v)) {ζ : ℝ × ℝ → F}
    (hζ : DifferentiableAt ℝ ζ z) :
    Φ z (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ z (ConformalSobolev.jet ρ ζ z)) =
      ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w (ζ w)) z := by
  have hs : HasDerivAt (fun s : ℝ ↦ (s, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have ht : HasDerivAt (fun t : ℝ ↦ (z.1, t)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hζs := hζ.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, z.2)) z.1 hs
  have hζt := hζ.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (z.1, t)) z.2 ht
  have h := ω.floerLinearization_apply_eq_apply_floerFrameCoeff cov J Ks Kt u hΦi
    (fun v ↦ (hΦ v).differentiableAt_sectionCoord_fst)
    (fun v ↦ (hΦ v).differentiableAt_sectionCoord_snd) hJΦ
    hζs.differentiableAt hζt.differentiableAt
  rw [h, floerFrameConformalJetCoeff_apply, ConformalSobolev.jet_apply]
  simp only [map_smul, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hρ).ne', one_smul]
  congr 3
  · exact hζs.deriv.symm
  · exact congrArg (Complex.I • ·) hζt.deriv.symm

end Definition

/-- **The coefficient field on conformal jets is continuous** at a point `z` where the weight is
positive and continuous, the structures `J` and the Hamiltonian vector fields of `K_s`, `K_t` are
`C¹` in the domain and target points jointly at `(z, u z)`, and the frame `Φ` is invertible and
`C¹` as a map into the tangent bundle. -/
theorem continuousAt_floerFrameConformalJetCoeff [T2Space M]
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] {ρ : ℝ × ℝ → ℝ}
    {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {z : ℝ × ℝ}
    (hρ : 0 < ρ z) (hρc : ContinuousAt ρ z)
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2)) (z, u z))
    (hXs : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField (Ks p.1) p.2⟩ : TangentBundle I M))
      (z, u z))
    (hXt : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField (Kt p.1) p.2⟩ : TangentBundle I M))
      (z, u z))
    (hΦi : (Φ z).IsInvertible)
    (hΦ : ∀ v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) z) :
    ContinuousAt (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ) z :=
  continuousAt_firstOrderJetCoeff continuousAt_const
    ((hρc.sqrt.inv₀ (Real.sqrt_pos.2 hρ).ne').smul
      (ω.continuousAt_floerFrameCoeff cov hJ hXs hXt hΦi hΦ))

/-- **The linearized operator in a frame, read along a conformal band chart.** Let `u` solve the
Floer equation at the point `w = φ(ζ)` of a conformal band chart, where the weight `ρ` is positive,
and let `Φ` be a frame along `u` which at `w` is invertible, carries `i` to `J` and is
differentiable as a map into the tangent bundle. Then the coefficient field on conformal jets at
`w`, composed with the jet coefficient of the transfer with the cutoff `1`, is the rotation
`r⁻¹ (a + b i)` of the chart composed with the coefficient field on jets of `∂_s + i ∂_t + C'`,
where `C'` is the zeroth-order coefficient at `ζ` of the linearized operator along `u ∘ φ` of the
data read through the chart, in the frame `Φ ∘ φ`. -/
theorem floerFrameConformalJetCoeff_comp_transferCoeff {U : Set (ℝ × ℝ)}
    (φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}
    {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)} {ζ : ℝ × ℝ}
    (hρ : 0 < ρ (φ.chart ζ)) (hΦi : (Φ (φ.chart ζ)).IsInvertible)
    (hΦ : ∀ v, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) (φ.chart ζ))
    (hJΦ : ∀ v, J (φ.chart ζ) (u (φ.chart ζ)) (Φ (φ.chart ζ) v) =
      Φ (φ.chart ζ) (Complex.I • v))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J (φ.chart ζ) x).toLinearMap.toContinuousLinearMap) (u (φ.chart ζ)))
    (hKs : ∀ᶠ y in 𝓝 (u (φ.chart ζ)), MDifferentiableAt I 𝓘(ℝ) (Ks (φ.chart ζ)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ.chart ζ)), MDifferentiableAt I 𝓘(ℝ) (Kt (φ.chart ζ)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (φ.chart ζ)))) (u (φ.chart ζ)))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (φ.chart ζ)))) (u (φ.chart ζ)))
    (hF : ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u
      (φ.chart ζ) = 0) :
    (ω.floerFrameConformalJetCoeff cov ρ
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u Φ (φ.chart ζ)).comp
          (φ.transferCoeff ρ (fun _ ↦ 1) ζ) =
      (φ.rotation (fun _ ↦ AlmostComplexStructure.ofComplexModule F) ζ).comp
        (firstOrderJetCoeff
          (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
          (ω.floerFrameCoeff cov
            (fun ζ' x ↦ (J (φ.chart ζ') x).toLinearMap.toContinuousLinearMap)
            (perturbationPullback φ.chart Ks Kt stdComplexLineReal)
            (perturbationPullback φ.chart Ks Kt stdComplexLineImag) (u ∘ φ.chart)
            (fun ζ' ↦ Φ (φ.chart ζ')) ζ)) := by
  rw [ω.floerFrameCoeff_perturbationPullback cov (φ.differentiable_chart ζ)
    (φ.isComplexLinearMap_fderiv_chart ζ) hΦi hΦ hJΦ hJ hKs hKt hXs hXt hF, stdComplexLineReal_eq]
  exact φ.firstOrderJetCoeff_comp_transferCoeff hρ
    (fun _ ↦ AlmostComplexStructure.ofComplexModule F) _

end TauCeti.SmoothTwoForm
