/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Orbit
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# The index of a PSS plane does not depend on the almost complex structures on its end

Let `H` be a period-one Hamiltonian on a finite-dimensional symplectic inner product space `(V, ω)`
whose suspended vector field is globally Lipschitz, so that its evolution is defined, and whose
one-periodic orbits in a compact set `K` are nondegenerate. Let `u` be a map of the positive PSS
plane into `V` whose end is an orbit `y` of `H` in `K`: in the end lift
`φ(s, t) = exp (2π (s + i t))`, `u ∘ φ = y` beyond a height `T₀`. The index of the realization
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer operator does not depend on the almost
complex structures over a disc
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_almostComplex`). This
file proves that it does not depend on those on the end either: two families of structures
compatible with `ω`, which beyond the height `T₀` are any two families `J_e(t)` and `J'_e(t)` of the
end coordinate `t`, give operators of the same index
(`index_floerConformalSobolevOperator_eq_of_pssPlane_endStructure`, in the namespace
`TauCeti.SymplecticForm`).

The two families are joined by the path `J_μ` of structures compatible with `ω` of
`TauCeti.Floer.pathAlmostComplex`. Every member is a family of the end coordinate beyond `T₀`, and
`u`, which is an orbit there, solves the Floer equation of every member on the end, with zero
energy. So, as the orbits in `K` are nondegenerate, every operator of the path is Fredholm. The
operators depend continuously on `μ`
(`continuous_floerConformalSobolevOperator_of_pssPlane_endStructure_family`, in the same namespace):
over a disc their coefficient fields are jointly continuous, and at a point `φ(ζ)` of the end the
coefficient fields of two members `J`, `J'` differ by at most
`(1 + ‖D_t‖ / π) ‖J(φ ζ, y t) - J'(φ ζ, y t)‖`, where `D_t = dX_{H_t}(y(t))`. The index is constant
along a continuous path of Fredholm operators.

Along the way, structures which are a family of the end coordinate beyond `T₀` have end structures
compatible with `ω` at every point where they are compatible themselves
(`compatible_endStructure_of_eq`). If they are compatible at the points of `K`, where the orbits are
nondegenerate, and along a plane which on the end solves the Floer equation of `H` with finite
energy and values in `K`, then their operator is Fredholm with an essentially bounded coefficient
field (`isFredholm_floerConformalSobolevOperator_and_memLp_of_finite_energy_endStructure`). Both
statements are in the namespace `TauCeti.SymplecticForm`.

The corresponding statement for the pair of pants is
`isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family`, in the namespace
`TauCeti.SymplecticForm`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the homotopy invariance of the index of `∂s + J ∂t + S`,
  which depends on the almost complex structures only through a contractible choice.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and their Fredholm theory.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Topology Real
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Two structures on an end that is an orbit.** Let `u ∘ φ` be the orbit `y` beyond the height
`T₀` of the end. At a point `φ(ζ)` with `ζ.1 > max T₀ 2`, the coefficient fields on conformal jets
of the linearized operators of two families of structures `J`, `J'` differ by at most
`(1 + ‖D_t‖ / π) ‖J(φ ζ, y t) - J'(φ ζ, y t)‖`, where `D_t = dX_{H_t}(y(t))`. -/
private theorem norm_floerConformalJetCoeff_sub_le_of_comp_realChart_eq (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (J J' : ℝ × ℝ → V → AlmostComplexStructure V) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {T₀ : ℝ}
    (hur : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = y ζ.2)
    {ζ : ℝ × ℝ} (hζ : max T₀ 2 < ζ.1) :
    ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart positive.cylindricalEndLift ζ) -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart positive.cylindricalEndLift ζ)‖ ≤
      (1 + π⁻¹ * ‖fderiv ℝ (ω.hamiltonianVectorField (H ζ.2)) (y ζ.2)‖) *
        ‖(J (realChart positive.cylindricalEndLift ζ) (y ζ.2)).toLinearMap.toContinuousLinearMap -
          (J' (realChart positive.cylindricalEndLift ζ)
            (y ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  have hζ₀ : T₀ < ζ.1 := (le_max_left _ _).trans_lt hζ
  have hζ₂ : 2 ≤ positive.endSign * ζ.1 := by simpa using ((le_max_right _ _).trans_lt hζ).le
  have hKH (w : ℂ) (x : V) (_ : w ≠ 0) (hw : 2 ≤ positive.endSign * (positive.endCoord w).re) :
      positive.perturbation H w x = H (positive.endCoord w).im x • positive.endAngularForm w :=
    positive.perturbation_eq_smul_endAngularForm hw x
  have hK (c : ℂ) : ContDiff ℝ 2 fun x ↦ positive.perturbation H
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) x c :=
    (contDiff_uncurry_perturbation (p := positive) hH hHs c).comp
      (contDiff_const.prodMk contDiff_id)
  have hw : 0 < ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ := by
    rw [norm_symm_realChart_cylindricalEndLift]
    positivity
  refine ω.norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit (He := H)
    ((contDiff_realChart positive.contDiff_cylindricalEndLift (n := 1)).differentiable
      one_ne_zero ζ)
    (isComplexLinearMap_fderiv_realChart (positive.hasDerivAt_cylindricalEndLift _))
    (det_fderiv_realChart_cylindricalEndLift positive ζ) (by positivity) (hK 1) (hK Complex.I)
    (positive.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal_of_le hKH hζ₂)
    (positive.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag_of_le hKH hH
      hζ₂) (hy _) ?_ (hu.differentiable one_ne_zero _) ?_ (by positivity)
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ₀] with ζ' hζ'
    exact hur ζ' (le_of_lt hζ')
  · refine (inv_sqrt_cylindricalWeight_cylindricalEndLift_le_two_mul_norm positive hζ₂).trans_eq ?_
    field_simp

/-- **The end structures along a loop.** Let `J_p` be almost complex structures on the plane,
jointly continuous in the parameter, the domain point and the target point, which beyond the height
`T₀` of the end lift are families `J_{e,p}(t)` of the end coordinate `t`. Then `J_{e,p}(t, y(t))` is
jointly continuous in `(p, t)`, for every continuous `y`: it is a structure of the plane at the
height `T₀`. -/
private theorem continuous_uncurry_endStructure_comp {P : Type*} [TopologicalSpace P]
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Je : P → ℝ → V → AlmostComplexStructure V} {T₀ : ℝ}
    (hJ : Continuous
      fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (p, realChart positive.cylindricalEndLift ζ) = Je p ζ.2)
    {y : ℝ → V} (hy : Continuous y) :
    Continuous (uncurry fun p t ↦ (Je p t (y t)).toLinearMap.toContinuousLinearMap) := by
  have h : (uncurry fun p t ↦ (Je p t (y t)).toLinearMap.toContinuousLinearMap) =
      fun q : P × ℝ ↦ (J (q.1, realChart positive.cylindricalEndLift (T₀, q.2))
        (y q.2)).toLinearMap.toContinuousLinearMap := funext fun q ↦ by
    rw [hJeq q.1 (T₀, q.2) le_rfl, uncurry_def]
  rw [h]
  exact hJ.comp ((continuous_fst.prodMk
    ((contDiff_realChart positive.contDiff_cylindricalEndLift (n := 0)).continuous.comp
      (continuous_const.prodMk continuous_snd))).prodMk (hy.comp continuous_snd))

/-- **Continuity of the operators of a PSS plane along a family of end structures.** Let
`J_p`, for `p` in a normed space `P`, be almost complex structures on the plane, jointly `C¹` in the
parameter, the domain point and the target point, which beyond the height `T₀` of the end lift `φ`
are families `J_{e,p}(t)` of the end coordinate `t`. Let `u` be `C¹` with `u ∘ φ = y` beyond `T₀`,
for an orbit `y` of the period-one `C²` Hamiltonian `H`. If the coefficient fields on conformal jets
of the members are essentially bounded, then the realizations
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer operators of the positive PSS plane for
`J_p` depend continuously on `p` in operator norm. When the structures do not move on the end, `u`
need not be an orbit there
(`TauCeti.SymplecticForm.continuous_floerConformalSobolevOperator_positive_family`). -/
theorem continuous_floerConformalSobolevOperator_of_pssPlane_endStructure_family {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Je : P → ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} {u : ℝ × ℝ → V}
    (hJ : ContDiff ℝ 1
      fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (p, realChart positive.cylindricalEndLift ζ) = Je p ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hur : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = y ζ.2)
    (hM : ∀ p, MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ)) :
    Continuous fun p ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u := by
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  have hK (c : ℂ) : ContDiff ℝ 2 (uncurry fun (q : P × (ℝ × ℝ)) x ↦
      positive.perturbation H (Complex.equivRealProdCLM.symm q.2) x c) :=
    (contDiff_uncurry_perturbation (p := positive) hH hHs c).comp
      (contDiff_fst.snd.prodMk contDiff_snd)
  have hJe := continuous_uncurry_endStructure_comp hJ.continuous hJeq hyc
  -- The linearized vector fields along the orbit are bounded over `t ∈ [0, 1]`.
  obtain ⟨B, hB₀, hB⟩ :=
    ω.exists_forall_norm_fderiv_hamiltonianVectorField_comp_le hHs hyc
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hpos : 0 < 1 + π⁻¹ * B := by positivity
  rw [← continuousOn_univ]
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator (fun p _ ↦ hM p) fun lam hlam ↦ ?_).clm_comp continuousOn_const
  -- Over a disc the coefficient fields are jointly continuous in the parameter and the point.
  refine tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le (μ := volume)
    (M := fun p ↦ ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
    MeasurableSet.univ
    (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * max T₀ 2))) hlam
    (.of_forall fun p ↦ (hM p).aestronglyMeasurable)
    (fun z _ ↦ continuousAt_floerConformalJetCoeff_family ω (u := fun _ ↦ u) (p := (lam, z))
      (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap)
      (Ks := fun q x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm q.2) x 1)
      (Kt := fun q x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm q.2) x Complex.I)
      hJ.contDiffAt (hK 1).contDiffAt (hK Complex.I).contDiffAt (hu.comp contDiff_snd).contDiffAt
      continuous_cylindricalWeight.continuousAt (isWeight_cylindricalWeight.pos _ (mem_univ z)))
    fun ε hε ↦ ?_
  -- On the end they are uniformly close, since the end structures along the orbit are.
  filter_upwards [isCompact_Icc.eventually_forall_dist_lt_of_continuousOn hJe.continuousOn hlam
    (div_pos hε hpos)] with p hp z _ hz
  obtain ⟨ζ, hζ, hζt, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq (not_le.1 hz)
  rw [endSign_positive, one_mul] at hζ
  have ht : ζ.2 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hζt
  have hζ₀ : T₀ ≤ ζ.1 := (le_max_left _ _).trans hζ.le
  have hdist := hp ζ.2 ht
  rw [dist_eq_norm] at hdist
  refine (norm_floerConformalJetCoeff_sub_le_of_comp_realChart_eq ω hH hHs hy
    (fun z ↦ J (p, z)) (fun z ↦ J (lam, z)) hu hur hζ).trans ?_
  rw [hJeq p ζ hζ₀, hJeq lam ζ hζ₀]
  calc _ ≤ (1 + π⁻¹ * B) * (ε / (1 + π⁻¹ * B)) := by
        gcongr
        exact hB ζ.2 ht
    _ = ε := mul_div_cancel₀ _ hpos.ne'

/-- Let `J` be almost complex structures which beyond the height `T₀` of the end lift are a family
`J_e(t)` of the end coordinate. If at the target point `x` they are compatible with `ω`, then so are
the end structures `J_e(t)` at `x`. -/
theorem compatible_endStructure_of_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ω : SymplecticForm W} {J : ℝ × ℝ → W → AlmostComplexStructure W}
    {Je : ℝ → W → AlmostComplexStructure W} {T₀ : ℝ} {x : W}
    (hJc : ∀ z, ω.Compatible (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (t : ℝ) : ω.Compatible (Je t x) := by
  rw [← hJeq (T₀, t) le_rfl]
  exact hJc _

/-- **The operator along a finite-energy plane, for structures given on the end by the end
coordinate.** Let `H` be a `C⁴` Hamiltonian of period one in time, with globally Lipschitz
suspended vector field, whose one-periodic orbits in a compact set `K` are nondegenerate. Let `J`
be `C³` structures which beyond the height `T₀` of the end lift are a family `J_e(t)` of the end
coordinate, and let `u` be a `C³` map of the plane which on the end `‖w‖ > exp (2π T₀)` solves the
Floer equation of the positive PSS plane of `H`, with finite energy there and values in `K`. Suppose
that `J` is compatible with `ω` at the points of `K` and along `u`. Then `D_u` is Fredholm, with an
essentially bounded coefficient field on conformal jets. This is
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive` and
`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_finite_energy_positive` with the
hypotheses on `J_e` derived from those on `J`. -/
theorem isFredholm_floerConformalSobolevOperator_and_memLp_of_finite_energy_endStructure
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJK : ∀ z, ∀ x ∈ K, ω.Compatible (J z x)) (hJu : ∀ z, ω.Compatible (J z (u z)))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hu : ContDiff ℝ 3 u)
    (huK : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm ∧
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ) := by
  have hJe₂ := contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le)
    (hJ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  have hJper := periodic_endStructure_of_eq hJeq
  have hJec (t : ℝ) (x : V) (hx : x ∈ K) : ω.Compatible (Je t x) :=
    compatible_endStructure_of_eq (hJK · x hx) hJeq t
  have hJr (z : ℝ × ℝ) (hz : Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖) :=
    positive.apply_eq_of_forall_realChart_cylindricalEndLift_eq (f := J) (g := Je)
      (fun ζ hζ ↦ hJeq ζ (by simpa using hζ.le)) hz
  exact ⟨ω.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive hH hHs hL hK hJe₂
      hJper hJec (fun _ ↦ hJ.contDiffAt) hJr hu (fun z _ ↦ hJu z) huK hF hE hnd,
    ω.memLp_floerConformalJetCoeff_of_finite_energy_positive hH (hHs.of_le (by norm_num)) hL hK
      hJe₂ hJper (fun t x hx ↦ (hJec t x hx).tames)
      (fun _ ↦ (hJ.of_le (by norm_num)).contDiffAt) hJr (hu.of_le (by norm_num)) hu.contDiffOn
      huK hF hE hnd⟩

/-- **The operator along a plane whose end is an orbit.** Let `u` be `C³` with `u ∘ φ = y` beyond
the height `T₀` of the end, for an orbit `y` in `K` of `H`, and let `J` be `C³` structures
compatible with `ω` which beyond `T₀` are a family of the end coordinate. Then `D_u` is Fredholm,
with an essentially bounded coefficient field on conformal jets: on the end `u` solves the Floer
equation of the plane, with zero energy. -/
private theorem isFredholm_and_memLp_of_comp_realChart_eq (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} {u : ℝ × ℝ → V}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ z x, ω.Compatible (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hu : ContDiff ℝ 3 u)
    (hur : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = y ζ.2) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm ∧
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ) := by
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hHs₁ : ContDiff ℝ 1 (uncurry H) := hHs.of_le (by norm_num)
  -- Beyond the height `T = max T₀ 1` the map is the orbit.
  set T := max T₀ 1
  have hur' (ζ : ℝ × ℝ) (hζ : T ≤ positive.endSign * ζ.1) :
      u (realChart positive.cylindricalEndLift ζ) = y ζ.2 :=
    hur ζ ((le_max_left T₀ 1).trans (by rwa [endSign_positive, one_mul] at hζ))
  have huK (z : ℝ × ℝ) (hz : Real.exp (2 * π * (T + 1)) < ‖Complex.equivRealProdCLM.symm z‖) :=
    positive.mem_of_comp_realChart_cylindricalEndLift_eq hyK
      (fun ζ hζ ↦ hur' ζ (by linarith)) hz
  have hF (z : ℝ × ℝ) (hz : Real.exp (2 * π * (T + 1)) < ‖Complex.equivRealProdCLM.symm z‖) :=
    isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift_eq hH hHs₁ hy hu₁
      (le_max_right T₀ 1) hur' hz (J z (u z))
  have hE := (setLIntegral_floerEnergyDensity_eq_zero_of_comp_realChart_cylindricalEndLift_eq hH
    hHs₁ hy hu₁ (le_max_right T₀ 1) hur' le_rfl).trans_ne ENNReal.zero_ne_top
  exact ω.isFredholm_floerConformalSobolevOperator_and_memLp_of_finite_energy_endStructure hH hHs
    hL hK hnd hJ (fun z x _ ↦ hJc z x) (fun z ↦ hJc z _)
    (fun ζ hζ ↦ hJeq ζ (by linarith [le_max_left T₀ 1])) hu huK hF hE

/-- **The index of a PSS plane does not depend on the end structures.** Let `H` be a `C⁴`
Hamiltonian of period one in time, with globally Lipschitz suspended vector field, whose
one-periodic orbits in a compact set `K` are nondegenerate, and let `y` be an orbit of `H` in `K`.
Let `u` be a `C³` map of the plane with `u ∘ φ = y` beyond the height `T₀` of the end lift
`φ(s, t) = exp (2π (s + i t))`. Let `J` and `J'` be `C³` families of almost complex structures on
the plane, compatible with `ω`, which beyond `T₀` are families `J_e(t)` and `J'_e(t)` of the end
coordinate `t`. Then the realizations `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer
operators of the positive PSS plane of `H` for `J` and for `J'`, which are Fredholm
(`isFredholm_floerConformalSobolevOperator_of_finite_energy_positive`), have the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_pssPlane_endStructure (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je Je' : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} {u : ℝ × ℝ → V}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJ' : ContDiff ℝ 3 fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ z x, ω.Compatible (J z x)) (hJ'c : ∀ z x, ω.Compatible (J' z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJ'eq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J' (realChart positive.cylindricalEndLift ζ) = Je' ζ.2)
    (hu : ContDiff ℝ 3 u)
    (hur : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = y ζ.2) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).index =
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index := by
  -- The path `J_μ` from `J` at `μ = 0` to `J'` at `μ = 1`, relative to a compatible structure.
  obtain ⟨J₀, h₀⟩ := ω.exists_compatible
  have hJt (z : ℝ × ℝ) (x : V) := (hJc z x).tames
  have hJ't (z : ℝ × ℝ) (x : V) := (hJ'c z x).tames
  have hpath := contDiff_pathAlmostComplex h₀ hJt hJ't hJ hJ'
  -- Beyond `T₀` each member depends only on `t`: it is its value at the height `T₀`.
  have hend (μ : ℝ) (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      pathAlmostComplex h₀ hJt hJ't (μ, realChart positive.cylindricalEndLift ζ) =
        pathAlmostComplex h₀ hJt hJ't (μ, realChart positive.cylindricalEndLift (T₀, ζ.2)) :=
    pathAlmostComplex_congr h₀ μ ((hJeq ζ hζ).trans (hJeq (T₀, ζ.2) le_rfl).symm)
      ((hJ'eq ζ hζ).trans (hJ'eq (T₀, ζ.2) le_rfl).symm)
  have hmem (μ : ℝ) := isFredholm_and_memLp_of_comp_realChart_eq ω hH hHs hL hK hnd hy hyK
    (J := fun z ↦ pathAlmostComplex h₀ hJt hJ't (μ, z))
    (Je := fun t ↦ pathAlmostComplex h₀ hJt hJ't
      (μ, realChart positive.cylindricalEndLift (T₀, t)))
    (hpath.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
    (fun z x ↦ compatible_pathAlmostComplex h₀ (p := (μ, z)) (hJc z x) (hJ'c z x)) (hend μ) hu hur
  -- The operators form a continuous path of Fredholm operators, along which the index is constant.
  have hcont := ω.continuous_floerConformalSobolevOperator_of_pssPlane_endStructure_family hH
    (hHs.of_le (by norm_num)) hy (J := pathAlmostComplex h₀ hJt hJ't)
    (Je := fun μ t ↦ pathAlmostComplex h₀ hJt hJ't
      (μ, realChart positive.cylindricalEndLift (T₀, t)))
    (hpath.of_le (by norm_num)) hend (hu.of_le (by norm_num)) hur fun μ ↦ (hmem μ).2
  simpa only [pathAlmostComplex_zero, pathAlmostComplex_one] using
    hcont.index_eq_of_preconnectedSpace (fun μ ↦ (hmem μ).1) 1 0

end TauCeti.SymplecticForm
