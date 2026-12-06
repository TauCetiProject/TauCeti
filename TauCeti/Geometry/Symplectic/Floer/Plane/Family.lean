/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# The PSS plane operator along a family of Hamiltonians

Let `u` be a map of the plane into a finite-dimensional symplectic inner product space `(V, ω)`,
and let `(J_μ, H_μ)` be a family of data of the positive PSS plane: almost complex structures
`J_μ` on the plane, equal far out on the end to a fixed family `J_q(t)` of the angular coordinate,
and period-one Hamiltonians `H_μ`, jointly `C²` in the parameter `μ`, the time and the point, whose
perturbations `β(s - 1) H_μ(t) dt` (`TauCeti.Floer.PSSPlane.perturbation`) define the Floer
equations. Suppose that `u` solves the Floer equation of every member far out on the end. This
file proves, in the namespace `TauCeti.SymplecticForm`:

* **Continuity.** The realizations `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer
  operators of the members (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the
  cylindrical weight of the plane) depend continuously on the parameter in the operator norm
  (`continuousOn_floerConformalSobolevOperator_positive_hamiltonian_family`).
* **The index.** For a family over a preconnected set of real parameters whose members are
  finite-energy PSS planes along `u` with nondegenerate orbits, the operators of all members have
  the same index (`index_floerConformalSobolevOperator_eq_of_pssPlane_hamiltonian_family`); each
  of them is Fredholm by
  `TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive`.

The second statement is a homotopy axiom of the index of the PSS plane operator: the index is
unchanged along a homotopy of the Hamiltonian, and with it of the end Hamiltonian, for which `u`
stays a finite-energy solution on the end, with the end structures and the map fixed. The
structures over the disc may move along the family as well; two structures over the disc that are
not given as members of such a family have the same index by
`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_almostComplex`. Its
pair-of-pants counterpart is
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_family`
and its cylinder counterpart
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_and_index_eq_of_family`.

**Proof.** The coefficient fields of the operators on conformal jets converge in `L^∞` as the
parameter converges. On the compact disc `‖w‖ ≤ exp (2π T)` they are jointly continuous in the
parameter and the point, since the perturbations of the members are jointly smooth in the
parameter, the domain point and the target point. Far out on the end only the zeroth-order parts
differ, since the structures are the same: read in the end lift `φ`, the coefficient fields on
conformal jets of two members differ by at most `(1 + ‖J‖) / π` times the difference of the
zeroth-order parts of the linearized operators of the end data `H_μ(t) dt`
(`mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_cylindricalEndLift_le`).
Those differ by at most `‖dJ‖ ‖X_{H_μ} - X_{H_ν}‖ + ‖J‖ ‖dX_{H_μ} - dX_{H_ν}‖` at the point `u`
(`TauCeti.SymplecticForm.norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_le`), and on the
compact set of times `t ∈ [0, 1]` and points of a ball containing `u` on the end, the vector fields
and their derivatives converge uniformly as `μ → ν`
(`TauCeti.SymplecticForm.eventually_forall_norm_hamiltonianVectorField_sub_le`). The operators then
converge in norm (`TauCeti.continuousOn_jetOperator`), and along a path of Fredholm operators the
index is locally constant (`ContinuousOn.index_eq_of_isPreconnected`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the homotopy invariance of the index of `∂s + J ∂t + S`.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and their Fredholm theory.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Metric Topology Real
open TauCeti.Complex (realChart realChart_apply)
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Uniform closeness on the end.** Let `(J_a, H_a)`, `a ∈ s`, be a family of data of the
positive PSS plane whose structures beyond the height `T ≥ 2` of the end, read through the end
lift `φ`, are a fixed `C¹` family `J_q(t)`, with period-one Hamiltonians `H_a` jointly `C²` in `a`,
the time and the point. Suppose that `u` solves the Floer equation of every member there and stays
in the ball of radius `B`. Then for `a ∈ s` near `lam ∈ s` the coefficient fields on conformal jets
of the members `a` and `lam` are uniformly close beyond the height `T` of the end. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_sub_le_of_end
    (ω : SymplecticForm V) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {H : P → ℝ → V → ℝ} (hH : ∀ a, Periodic (H a) 1)
    (hHs : ContDiff ℝ 2 fun r : P × ℝ × V ↦ H r.1 r.2.1 r.2.2)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {T : ℝ} (hT : 2 ≤ T)
    (hJeq : ∀ a ∈ s, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 →
      J (a, realChart positive.cylindricalEndLift ζ) = Jq ζ.2)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ a ∈ s, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (a, realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {B : ℝ} (hB : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → ‖u (realChart positive.cylindricalEndLift ζ)‖ ≤ B)
    {lam : P} (hlam : lam ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[s] lam, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
          (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart positive.cylindricalEndLift ζ) -
        ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
          (fun z y ↦ (J (lam, z) y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation (H lam) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation (H lam) (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (realChart positive.cylindricalEndLift ζ)‖ ≤ ε := by
  -- The structures `J_q(t)` and their derivatives are bounded over the band.
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) B) :=
    isCompact_Icc.prod (isCompact_closedBall 0 B)
  obtain ⟨BJ, hBJ⟩ := hKc.exists_bound_of_continuousOn hJq.continuous.continuousOn
  obtain ⟨BdJ, hBdJ⟩ := hKc.exists_bound_of_continuousOn
    (continuous_fderiv_slice_right (f := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
      hJq).continuousOn
  set κ := (1 + |BJ|) * (|BdJ| + |BJ|) + 1
  have hκ : 0 < κ := by positivity
  set η := π * ε / κ
  have hη : 0 < η := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (ω.eventually_forall_norm_hamiltonianVectorField_sub_le hHs lam hKc hη)]
    with a ha haη ζ hζ hζt
  have hζ2 : 2 ≤ positive.endSign * ζ.1 := by
    rw [endSign_positive, one_mul]
    exact hT.trans hζ
  set y := u (realChart positive.cylindricalEndLift ζ)
  have hk : (ζ.2, y) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) B :=
    ⟨hζt, mem_closedBall_zero_iff.2 (hB ζ hζ)⟩
  have hHt (b : P) (t : ℝ) : ContDiff ℝ 2 (H b t) :=
    hHs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  -- The coefficient fields differ by at most `(1 + ‖J‖) / π` times the end coefficients.
  have hend := ω.mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_cylindricalEndLift_le
    (hH a) (hH lam) (hHt a) (hHt lam) hζ2 (J := fun z ↦ J (a, z)) (J' := fun z ↦ J (lam, z))
    (hJeq a ha ζ hζ) (hJeq lam hlam ζ hζ) ((hu.differentiable one_ne_zero) _) (hF a ha ζ hζ)
    (hF lam hlam ζ hζ)
  have hC := ω.norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_le
    (fun ζ' y ↦ (Jq ζ'.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
    (fun ζ' ↦ H a ζ'.2) (fun ζ' ↦ H lam ζ'.2) (u ∘ realChart positive.cylindricalEndLift) ζ
  obtain ⟨hdist₁, hdist₂⟩ := haη (ζ.2, y) hk
  have hJb : ‖(Jq ζ.2 y).toLinearMap.toContinuousLinearMap‖ ≤ |BJ| :=
    (hBJ _ hk).trans (le_abs_self _)
  have hdJb : ‖fderiv ℝ (fun y ↦ (Jq ζ.2 y).toLinearMap.toContinuousLinearMap) y‖ ≤ |BdJ| :=
    (hBdJ _ hk).trans (le_abs_self _)
  refine le_of_mul_le_mul_left ?_ Real.pi_pos
  calc π * ‖_‖ ≤ (1 + |BJ|) * (|BdJ| * η + |BJ| * η) :=
        hend.trans (mul_le_mul (by gcongr) (hC.trans (by gcongr <;> assumption))
          (norm_nonneg _) (by positivity))
    _ = (1 + |BJ|) * (|BdJ| + |BJ|) * η := by ring
    _ ≤ κ * η := mul_le_mul_of_nonneg_right (by simp only [κ]; linarith) hη.le
    _ = π * ε := by
        simp only [η]
        field_simp

/-- **Continuity of the PSS plane operators along a family of Hamiltonians.** Let `(J_a, H_a)`, for
`a` in a subset `s` of a normed space `P`, be a family of data of the positive PSS plane, with
period-one Hamiltonians `H_a` jointly `C²` in the parameter, the time and the point, and almost
complex structures `J_a` that are `C¹` jointly in the parameter, the domain point and the target
point along the graph of a `C¹` map `u`, at every parameter of `s`. Suppose that beyond the height
`T` of the end, read through the end lift `φ`, the structures are a fixed `C¹` family `J_q(t)`, the
map `u` solves the Floer equation of every member and is bounded, and that the coefficient fields
on conformal jets of the members are essentially bounded. Then the realizations
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer operators of the members depend
continuously on `a ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_positive_hamiltonian_family
    (ω : SymplecticForm V) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {H : P → ℝ → V → ℝ} (hH : ∀ a, Periodic (H a) 1)
    (hHs : ContDiff ℝ 2 fun r : P × ℝ × V ↦ H r.1 r.2.1 r.2.2)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {T : ℝ}
    (hJeq : ∀ a ∈ s, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 →
      J (a, realChart positive.cylindricalEndLift ζ) = Jq ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ a ∈ s, ∀ z, ContDiffAt ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((a, z), u z))
    (hu : ContDiff ℝ 1 u)
    (hF : ∀ a ∈ s, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (a, realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {B : ℝ} (hB : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → ‖u (realChart positive.cylindricalEndLift ζ)‖ ≤ B)
    (hM : ∀ a ∈ s, MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ)) :
    ContinuousOn (fun a ↦ ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      s := by
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator hM fun lam hlam ↦ ?_).clm_comp continuousOn_const
  set T' := max T 2
  have hTT' : T ≤ T' := le_max_left _ _
  -- The coefficient fields of the members converge to that of `lam` in `L^∞`: on the compact disc
  -- `‖w‖ ≤ exp (2π T')` they are jointly continuous in `(a, z)`, and beyond it, on the end, they
  -- are uniformly close.
  refine tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le (μ := volume)
    (M := fun a ↦ ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (H a) (Complex.equivRealProdCLM.symm z) x Complex.I) u)
    MeasurableSet.univ (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * T')))
    hlam (eventually_nhdsWithin_of_forall fun a ha ↦ (hM a ha).aestronglyMeasurable)
    (fun z _ ↦ ?_) fun ε hε ↦ ?_
  · exact continuousAt_floerConformalJetCoeff_family ω (u := fun _ ↦ u) (p := (lam, z))
      (J := fun q y ↦ (J q y).toLinearMap.toContinuousLinearMap)
      (Ks := fun q x ↦ positive.perturbation (H q.1) (Complex.equivRealProdCLM.symm q.2) x 1)
      (Kt := fun q x ↦
        positive.perturbation (H q.1) (Complex.equivRealProdCLM.symm q.2) x Complex.I)
      (hJ lam hlam z) ((contDiff_uncurry_perturbation_family (p := positive) hH hHs 1).contDiffAt)
      ((contDiff_uncurry_perturbation_family (p := positive) hH hHs Complex.I).contDiffAt)
      (hu.contDiffAt.comp _ contDiffAt_snd) continuous_cylindricalWeight.continuousAt
      (isWeight_cylindricalWeight.pos _ (mem_univ z))
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_sub_le_of_end ω hH hHs hJq
    (le_max_right T 2) (fun a ha ζ hζ ↦ hJeq a ha ζ (hTT'.trans hζ)) hu
    (fun a ha ζ hζ ↦ hF a ha ζ (hTT'.trans hζ)) (fun ζ hζ ↦ hB ζ (hTT'.trans hζ)) hlam hε]
    with a ha z _ hzK
  -- A point beyond the disc is `φ(ζ)` for some `ζ = (s, t)` with `s > T'` and `t ∈ [0, 1)`.
  obtain ⟨ζ, hζ1, hζ2, rfl⟩ :=
    positive.exists_realChart_cylindricalEndLift_eq (T := T') (not_le.1 hzK)
  rw [endSign_positive, one_mul] at hζ1
  exact ha ζ hζ1.le (Ico_subset_Icc_self hζ2)

/-- **The index of a PSS plane along a family of Hamiltonians.** Let `(J_μ, H_μ)`, for `μ` in a
preconnected set `P` of real parameters, be a family of data of the positive PSS plane with
period-one Hamiltonians `H_μ`, jointly `C²` in `μ`, the time and the point, each `C⁴` in the time
and the point with globally Lipschitz suspended vector field, and almost complex structures `J_μ`
that are `C¹` jointly in the parameter, the domain point and the target point, and `C³` in the
domain point and the target point, along the graph of a `C³` map `u`. Suppose that on the end
`‖w‖ > r` the structures of every member are a fixed `C²` family `J_q(t)` of period one,
compatible with `ω` on a compact set `K`, while they are compatible along `u` on the disc, and that
on the end the map `u` takes values in `K` and is a finite-energy solution of the Floer equation of
every member, whose one-periodic orbits in `K` are nondegenerate. Then the realizations
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer operators of all members, which are
Fredholm (`isFredholm_floerConformalSobolevOperator_of_finite_energy_positive`), have the same
index. -/
theorem index_floerConformalSobolevOperator_eq_of_pssPlane_hamiltonian_family
    (ω : SymplecticForm V) {P : Set ℝ} (hP : IsPreconnected P) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P)
    (hμ₁ : μ₁ ∈ P) {H : ℝ → ℝ → V → ℝ} (hH : ∀ μ, Periodic (H μ) 1)
    (hHs : ContDiff ℝ 2 fun r : ℝ × ℝ × V ↦ H r.1 r.2.1 r.2.2)
    (hHμ : ∀ μ ∈ P, ContDiff ℝ 4 (uncurry (H μ))) {L : ℝ → ℝ≥0}
    (hL : ∀ μ ∈ P, LipschitzWith (L μ) (ω.timeDependentHamiltonianSuspension (H μ)))
    {K : Set V} (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {r : ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ μ ∈ P, ∀ z, ContDiffAt ℝ 1
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJμ : ∀ μ ∈ P, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J (μ, q.1) q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJr : ∀ μ ∈ P, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hu : ContDiff ℝ 3 u)
    (hc : ∀ μ ∈ P, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r → ω.Compatible (J (μ, z) (u z)))
    (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ μ ∈ P, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation (H μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation (H μ) (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∀ μ ∈ P, ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation (H μ) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (H μ) (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ μ (hμ : μ ∈ P) (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H μ t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H μ) (hL μ hμ) 0 1)
        (x 0)) :
    (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (H μ₁) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (H μ₁) (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index =
      (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
        (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation (H μ₀) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (H μ₀) (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index := by
  -- Every member is a finite-energy PSS plane along `u`, so its operator is Fredholm with
  -- essentially bounded coefficient field.
  have hFred (μ : ℝ) (hμ : μ ∈ P) :=
    ω.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive (hH μ) (hHμ μ hμ)
      (hL μ hμ) hK hJq hJqper hJqK (J := fun z ↦ J (μ, z)) (hJμ μ hμ) (hJr μ hμ) hu (hc μ hμ) huK
      (hF μ hμ) (hE μ hμ) (hnd μ hμ)
  have hM (μ : ℝ) (hμ : μ ∈ P) := ω.memLp_floerConformalJetCoeff_of_finite_energy_positive
    (hH μ) ((hHμ μ hμ).of_le (by norm_num)) (hL μ hμ) hK hJq hJqper
    (fun t y hy ↦ (hJqK t y hy).tames) (J := fun z ↦ J (μ, z))
    (fun z ↦ (hJμ μ hμ z).of_le (by norm_num)) (hJr μ hμ) (hu.of_le (by norm_num))
    hu.contDiffOn huK (hF μ hμ) (hE μ hμ) (hnd μ hμ)
  -- Far out on the end, read through the end lift `φ`, the structures are `J_q(t)` and `u` is
  -- bounded.
  obtain ⟨a, -, hsub⟩ := exists_le_exp_lt_norm_subset 0 r
  have hend (ζ : ℝ × ℝ) (hζ : a + 1 ≤ ζ.1) :
      r < ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ :=
    hsub (exp_lt_norm_realChart_positive (by linarith))
  have hJeq (μ : ℝ) (hμ : μ ∈ P) (ζ : ℝ × ℝ) (hζ : a + 1 ≤ ζ.1) :
      J (μ, realChart positive.cylindricalEndLift ζ) = Jq ζ.2 := by
    rw [hJr μ hμ _ (hend ζ hζ), realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
      apply_im_endCoord_cylindricalEndLift hJqper, Complex.equivRealProdCLM_symm_apply_im]
  obtain ⟨Cu, hCu⟩ := hK.isBounded.exists_norm_le
  -- The operators depend continuously on `μ`, so their index is constant on `P`.
  have hT := ω.continuousOn_floerConformalSobolevOperator_positive_hamiltonian_family (s := P) hH
    hHs (hJq.of_le one_le_two) hJeq hJ (hu.of_le (by norm_num))
    (fun μ hμ ζ hζ ↦ hF μ hμ _ (hend ζ hζ)) (fun ζ hζ ↦ hCu _ (huK _ (hend ζ hζ))) hM
  exact hT.index_eq_of_isPreconnected hFred hP hμ₁ hμ₀

end TauCeti.SymplecticForm
