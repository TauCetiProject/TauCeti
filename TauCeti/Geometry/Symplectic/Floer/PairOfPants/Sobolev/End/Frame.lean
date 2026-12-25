/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Frame
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# The linearized operator of a pair of pants in a manifold on its ends

Let `u` be a solution of the Floer equation `(du - X_K)^{0,1} = 0` on the pair of pants
`S = ℂ ∖ {0, 1}` in a manifold `M` with a nondegenerate two-form `ω`, for a perturbation `K` equal
to `H_q(t) dt` far out on every end `q` and almost complex structures `J` which there depend only on
the angle `t`. In a complex frame along `u` (`TauCeti.SmoothTwoForm.IsComplexPairOfPantsFrame`) the
linearized operator `D_u` acts on conformal jets, for the cylindrical weight `w` of `S`, by the
coefficient field `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`. This file shows that this
field satisfies the hypotheses of the index theorem of Cauchy–Riemann operators on `S`
(`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_and_index_eq_two_mul_chern_add_grading`).

* **Limits at the ends.** Suppose that `u` converges in `C¹` along the end `q` to a trajectory of
  the end Hamiltonian, and that far out on the end the frame is a unitary frame near that trajectory
  (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). Then in the positive end chart the coefficient
  field approaches, uniformly in `t`, the end model `TauCeti.Floer.endModelCoeff` of
  `∂_s + i (∂_t - S_t)`, where `S_t` is the coefficient of the trajectory in the frame
  (`eventually_forall_norm_floerFrameConformalJetCoeff_comp_transferCoeff_sub_lt`, in the namespace
  `TauCeti.SmoothTwoForm.IsComplexPairOfPantsFrame`). The decay of `∂_s u` alone is assumed; that of
  `∂_t u - X` follows from the Floer equation.
* **Boundedness.** A coefficient field continuous on `S` with end models as limits is essentially
  bounded (`TauCeti.Floer.memLp_top_of_continuousOn_of_forall_norm_comp_transferCoeff_sub_lt`).
  The field of `D_u` is continuous on `S`
  (`TauCeti.SmoothTwoForm.IsComplexPairOfPantsFrame.continuousOn_floerFrameConformalJetCoeff`).

**Proof.** At a point of the end the coefficient field, read through the transfer along the positive
end chart, is the rotation of the chart followed by the coefficient field on jets of the linearized
operator of the half-cylinder `u ∘ φ'_q`
(`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff_comp_transferCoeff`). The limit of the latter is
computed in `TauCeti.Geometry.Symplectic.Floer.EndLinearization.Frame`, and the end model is the
same rotation of its limit.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the asymptotic operators in a unitary trivialization).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the linearized operator on surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.Manifold
open scoped Topology Manifold ENNReal

namespace TauCeti.Floer

/-! ### Boundedness from the limits at the ends -/

/-- **A coefficient field with end models as limits is bounded.** Let `N` be a field of operators on
conformal jets over the pair of pants `S`, continuous on `S`, which in the positive end chart of
every end `q` approaches the end model of continuous loops `J_q`, `S_q`, uniformly over
`t ∈ [0, 1]`. Then `N` is essentially bounded on `S`. -/
theorem memLp_top_of_continuousOn_of_forall_norm_comp_transferCoeff_sub_lt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {N : ℝ × ℝ → V × V × V →L[ℝ] V} (hN : ContinuousOn N thricePuncturedSphereReal)
    {J : Puncture → ℝ → AlmostComplexStructure V} {S : Puncture → ℝ → V →L[ℝ] V}
    (hJ : ∀ q, Continuous fun t ↦ (J q t).toLinearMap.toContinuousLinearMap)
    (hS : ∀ q, Continuous (S q))
    (hend : ∀ q, ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(N (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (J q) (S q) (s, t)‖ < ε) :
    MemLp N ∞ (volume.restrict thricePuncturedSphereReal) := by
  -- The end models depend only on `t`, so they are bounded over `t ∈ [0, 1]`.
  have hb (q : Puncture) : ∃ A, ∀ t ∈ Icc (0 : ℝ) 1, ‖endModelCoeff q (J q) (S q) (0, t)‖ ≤ A := by
    refine isCompact_Icc.exists_bound_of_continuousOn (Continuous.continuousOn ?_)
    simp only [endModelCoeff_def]
    exact ((continuous_endModelRotation q (hJ q)).clm_comp
      (continuous_stationaryJetCoeff (hJ q) (hS q))).comp (continuous_const.prodMk continuous_id)
  choose A hA using hb
  obtain ⟨A', hA'⟩ := (Set.finite_range A).bddAbove
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 fun q ↦ hend q 1 one_pos)
  refine memLp_top_of_continuousOn_of_norm_positiveEndChart_le hN (T := T) (M := 2 * (1 + A'))
    fun q ζ hζ₁ hζ₂ ↦ ?_
  have ht := Ico_subset_Icc_self hζ₂
  have h₁ := hT ζ.1 hζ₁.le q ζ.2 ht
  have h₂ := (hA q ζ.2 ht).trans (hA' (mem_range_self q))
  rw [endModelCoeff_eq_of_snd_eq q (J q) (S q) (ζ := (0, ζ.2)) (ζ' := ζ) rfl] at h₂
  -- The transfer loses at most a factor `2`.
  refine ((positiveEndBandChart q).norm_le_two_mul_norm_comp_transferCoeff_one
    (one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) _).trans ?_
  have h₃ := norm_sub_norm_le ((N (positiveEndChart q ζ)).comp
    ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ))
    (endModelCoeff q (J q) (S q) ζ)
  rw [Prod.mk.eta] at h₁
  linarith

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A **complex frame along a pair of pants.** For a map `u` of the pair of pants `S` into `M` and
almost complex structures `J z` on `M` parametrized by the points `z` of `S`, a family `Φ z` of
linear isomorphisms from a complex vector space `F` onto the tangent spaces `T_{u z} M` which is
`C¹` on `S` as a family of maps into the tangent bundle and carries `i` to `J`. -/
structure IsComplexPairOfPantsFrame (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x))
    (u : ℝ × ℝ → M) (Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)) : Prop where
  /-- The frame is `C¹` on the pair of pants. -/
  contMDiffAt : ∀ v, ∀ z ∈ thricePuncturedSphereReal, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
    (fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) z
  /-- The frame consists of isomorphisms. -/
  isInvertible : ∀ z ∈ thricePuncturedSphereReal, (Φ z).IsInvertible
  /-- The frame carries `i` to `J`. -/
  apply_I_smul : ∀ z ∈ thricePuncturedSphereReal, ∀ v, J z (u z) (Φ z v) = Φ z (Complex.I • v)

namespace IsComplexPairOfPantsFrame

variable {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}

omit [FiniteDimensional ℝ E] in
/-- A map of the pair of pants which carries a complex frame is `C¹`. -/
theorem contMDiffAt_map (hΦ : IsComplexPairOfPantsFrame J u Φ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u z :=
  (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffAt.comp z
    (hΦ.contMDiffAt 0 z hz)

variable [FiniteDimensional ℂ F] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}

/-- The Hamiltonian vector fields of a component of a perturbation which is `C²` near a point of
the graph of `u` are `C¹` there. -/
private theorem contMDiffAt_hamiltonianVectorField_perturbation (hω : ω.IsNondegenerate)
    {z : ℝ × ℝ} {v : ℂ} (hK : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z)) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1 (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField
        (fun x ↦ K (Complex.equivRealProdCLM.symm p.1) x v) p.2⟩ : TangentBundle I M))
      (z, u z) := by
  let G : ℝ × ℝ → M → ℝ := fun w x ↦ K (Complex.equivRealProdCLM.symm w) x v
  have hG : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (1 + 1) (uncurry G) (z, u z) := by
    rw [one_add_one_eq_two]
    exact hK
  exact hω.contMDiffAt_hamiltonianVectorField_uncurry (by simp) hG

/-- **The coefficient field of the linearized operator is continuous on the pair of pants**, when
the structures `J` are `C¹` and the perturbation `K` is `C²` near the graph of `u`. -/
theorem continuousOn_floerFrameConformalJetCoeff [T2Space M] (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (hΦ : IsComplexPairOfPantsFrame J u Φ)
    (hJ : ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z)) :
    ContinuousOn (ω.floerFrameConformalJetCoeff cov cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u Φ)
      thricePuncturedSphereReal := fun z hz ↦
  (ω.continuousAt_floerFrameConformalJetCoeff cov (isWeight_cylindricalWeight.pos z hz)
    (isWeight_cylindricalWeight.continuousOn.continuousAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)) (hJ z hz)
    (contMDiffAt_hamiltonianVectorField_perturbation hω (hK 1 z hz))
    (contMDiffAt_hamiltonianVectorField_perturbation hω (hK Complex.I z hz))
    (hΦ.isInvertible z hz) fun v ↦ hΦ.contMDiffAt v z hz).continuousWithinAt

/-! ### The limits at the ends -/

section End

variable [T2Space M] {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {q : Puncture}
  {Jq : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}

omit [T2Space M] in
/-- **The coefficient field of the linearized operator at a point of an end.** At a point
`φ'_q(ζ)` of the end `q` beyond the height `T₀`, where `K = H_q(t) dt`, `J = J_q(t)` and the frame
is `Θ_t(u)`, the coefficient field of the linearized operator on conformal jets, read through the
transfer along the positive end chart, is the rotation of the chart followed by the coefficient
field on jets of the linearized operator along the half-cylinder `u ∘ φ'_q` in the frame
`Θ_t(u ∘ φ'_q)`. -/
theorem floerFrameConformalJetCoeff_positiveEndChart_comp_transferCoeff (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hΦ : IsComplexPairOfPantsFrame J u Φ)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x)
    (hΦe : ∀ s t, T₀ ≤ s → ∀ v, Φ (positiveEndChart q (s, t)) v =
      Θ t (u (positiveEndChart q (s, t))) v)
    {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1) (hz : positiveEndChart q ζ ∈ thricePuncturedSphereReal)
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (positiveEndChart q ζ, u (positiveEndChart q ζ)))
    (hK : ∀ v : ℂ, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v)
      (positiveEndChart q ζ, u (positiveEndChart q ζ)))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q ζ)).toLinearMap) :
    (ω.floerFrameConformalJetCoeff cov cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u Φ
        (positiveEndChart q ζ)).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
      (endModelRotation q (fun _ ↦ AlmostComplexStructure.ofComplexModule F) ζ).comp
        (firstOrderJetCoeff
          (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
          (ω.floerFrameCoeff cov (fun w x ↦ (Jq w.2 x).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q)
            (fun w ↦ Θ w.2 (u (positiveEndChart q w))) ζ)) := by
  have hslice : ContMDiffAt I (𝓘(ℝ, ℝ × ℝ).prod I) 2
      (fun x : M ↦ (positiveEndChart q ζ, x)) (u (positiveEndChart q ζ)) :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hKd (v : ℂ) : ∀ᶠ y in 𝓝 (u (positiveEndChart q ζ)), MDifferentiableAt I 𝓘(ℝ)
      (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) y := by
    have : IsManifold I 2 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hK v).comp _ hslice)).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hXd (v : ℂ) := (contMDiffAt_hamiltonianVectorField_perturbation hω (hK v)).comp _
    (hslice.of_le one_le_two)
  have h := ω.floerFrameConformalJetCoeff_comp_transferCoeff cov (positiveEndBandChart q)
    (ρ := cylindricalWeight) (J := J) (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u := u) (Φ := Φ) (ζ := ζ)
  rw [positiveEndBandChart_chart] at h
  rw [h (Real.sqrt_pos.1 (sqrt_cylindricalWeight_positiveEndChart_pos q ζ))
    (hΦ.isInvertible _ hz) (fun v ↦ (hΦ.contMDiffAt v _ hz).mdifferentiableAt one_ne_zero)
    (hΦ.apply_I_smul _ hz) ((hJ.comp _ (hslice.of_le one_le_two)).mdifferentiableAt one_ne_zero)
    (hKd 1) (hKd Complex.I) ((hXd 1).mdifferentiableAt one_ne_zero)
    ((hXd Complex.I).mdifferentiableAt one_ne_zero)
    ((ω.floerOperator_eq_zero_iff J _ _
      ((hΦ.contMDiffAt_map hz).mdifferentiableAt one_ne_zero)).2 hfl),
    endModelRotation_eq_rotation]
  -- Far out on the end the pulled-back data are the data of the half-cylinder.
  congr 2
  refine ω.floerFrameCoeff_congr cov _ _ _ _ (funext fun x ↦ ?_)
    (funext (perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ.le))
    (funext (perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ.le)) ?_
  · rw [← hJe ζ.1 ζ.2 x hζ.le]
  · filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hζ] with w hw
    exact ContinuousLinearMap.ext (hΦe w.1 w.2 hw.le)

end End

section Limit

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space M] [BoundarylessManifold I M] {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {q : Puncture}
  {Jq : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {x : M} {Ψ : ℝ → F →L[ℝ] E}

/-- **The linearized operator of a pair of pants converges to its end model in a unitary frame.**
Let `ω` be nondegenerate and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the pair of
pants `S`, with a complex frame `Φ` along `u`. Suppose that beyond the height `T₀` on the end `q`
the perturbation is `K = H_q(t) dt` for a one-periodic `C³` Hamiltonian `H_q`, the almost complex
structure is `J = J_q(t)`, and the frame is `Φ = Θ_t(u)`, where `Θ` is a unitary frame near a
trajectory `x(t) = φ_{0,t}(x)` of the end Hamiltonian `H'_q`, with the family `Ψ_t`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). If `∂_s (u ∘ φ'_q)` tends to `0` over the trajectory,
in the tangent bundle and locally uniformly in `t ∈ [0, 1]`, then the coefficient field of the
linearized operator on conformal jets, read in the positive end chart `φ'_q`, converges uniformly in
`t ∈ [0, 1]` to the end model of the operator `∂_s + i (∂_t - S_t)` with `S_t = -Ψ_t⁻¹ Ψ'_t`. -/
theorem eventually_forall_norm_floerFrameConformalJetCoeff_comp_transferCoeff_sub_lt
    (hω : ω.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hΦ : IsComplexPairOfPantsFrame J u Φ)
    (hJ : ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x)
    (hJq : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hΦe : ∀ s t, T₀ ≤ s → ∀ v, Φ (positiveEndChart q (s, t)) v =
      Θ t (u (positiveEndChart q (s, t))) v)
    (hΘ : ω.IsUnitaryOrbitFrame (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) x Θ Ψ)
    (hx : ∀ t, ((0, t), x) ∈
      timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
    (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
        curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 t x, 0⟩))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u Φ
          (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (trivializedCoeff Ψ fun _ ↦ 0) (s, t)‖ < ε := by
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ :
        TangentBundle I M)) :=
    hω.contMDiff_hamiltonianVectorField_uncurry (n := 2) (by simp)
      (by rw [two_add_one_eq_three]; exact contMDiff_uncurry_positiveEndHamiltonian hHs)
  have hS {ζ : ℝ × ℝ} (hζ : max T₀ 0 < ζ.1) :
      positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ)
  have hud {ζ : ℝ × ℝ} (hζ : max T₀ 0 < ζ.1) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ :=
    ((hΦ.contMDiffAt_map (hS hζ)).mdifferentiableAt one_ne_zero).comp ζ
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ).mdifferentiableAt
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ ζ : ℝ × ℝ in atTop ×ˢ 𝓝[Icc 0 1] t, max T₀ 0 < ζ.1 :=
    fun t _ ↦ (eventually_gt_atTop _).prod_inl _
  -- The end solves the Floer equation of the half-cylinder, so `∂_t (u ∘ φ'_q)` converges too.
  have hut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := ω.tendsto_curveVelocity_snd_of_floer
    (J := Jq) (G := positiveEndHamiltonian H q) (u := u ∘ positiveEndChart q)
    hJq.contMDiffAt.continuousAt hX.contMDiffAt.continuousAt
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ((hu t ht).mono fun ζ hζ ↦ hud hζ)
    ((hu t ht).mono fun ζ hζ ↦ by
      have h := hfl _ (hS hζ)
      have hT := ((le_max_left T₀ 0).trans_lt hζ).le
      rw [hJe ζ.1 ζ.2 _ hT] at h
      exact isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH
        (fun t ↦ (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable three_ne_zero) hT
        ((hΦ.contMDiffAt_map (hS hζ)).mdifferentiableAt one_ne_zero) h) (hus t ht)
  have hlim := ω.tendstoUniformlyOn_floerFrameCoeff_of_tendsto_timeDependentFlowOf cov htor
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) (s₀ := 0) (l := atTop)
    (G := positiveEndHamiltonian H q) (u := u ∘ positiveEndChart q)
    isCompact_Icc (fun t _ ↦ hJq.contMDiffAt) hX (fun t _ ↦ hx t) (hΘ.contDiff.of_le (by norm_num))
    hΘ.isInvertible (fun v t _ ↦ hΘ.contMDiffAt v t) hΘ.apply_flow (fun t _ ↦ hΘ.apply_I_smul t)
    ((eventually_gt_atTop _).mono fun s hs t _ ↦ hud hs) hus hut
  set L := (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap with hL
  have hL0 : 0 < 1 + ‖L‖ := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim (ε / (1 + ‖L‖)) (div_pos hε hL0),
    eventually_gt_atTop (max T₀ 0)] with s hs hsT t ht
  rw [hΦ.floerFrameConformalJetCoeff_positiveEndChart_comp_transferCoeff hω cov hKH hH hJe hΦe
      ((le_max_left _ _).trans_lt hsT) (hS hsT) (hJ _ (hS hsT)) (fun v ↦ hK v _ (hS hsT))
      (hfl _ (hS hsT)), endModelCoeff_def, stationaryJetCoeff_eq_firstOrderJetCoeff,
    ← ContinuousLinearMap.comp_sub, ← hL, show -L.comp (trivializedCoeff Ψ (fun _ ↦ 0) t) =
      -(Complex.I • trivializedCoeff Ψ (fun _ ↦ 0) t) by ext v; simp [hL]]
  have hd := hs t ht
  rw [dist_comm, dist_eq_norm, lt_div_iff₀ hL0, mul_comm] at hd
  refine lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) hd
  exact mul_le_mul (norm_endModelRotation_le q _ _)
    (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _) (norm_nonneg _) hL0.le

end Limit

end IsComplexPairOfPantsFrame

end TauCeti.SmoothTwoForm
