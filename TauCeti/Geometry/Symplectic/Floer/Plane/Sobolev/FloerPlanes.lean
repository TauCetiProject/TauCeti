/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.LocalEstimate
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The linearized operator along a Floer plane

Let `v` be a solution of the Floer equation `(du - X_K)^{0,1} = 0` on the plane `ℂ`, in the real
coordinates `ℝ × ℝ ≃ ℂ`, with values in a compact set `B` of a symplectic vector space `V`, with
finite energy and with prescribed action at the end (`TauCeti.SymplecticForm.floerPlanes`). The
perturbation `K` is `H(t) dt` far out on the end, and the `1`-periodic orbits of `H` in `B` are
nondegenerate. This file studies the linearized Floer operator `D_v` in the cylindrical metric of
the plane.

* **A Cauchy–Riemann operator.** Since `v` converges exponentially to an orbit, the coefficients of
  `D_v` are bounded (`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPlanes`), and
  so is the derivative of `v` in the end lift. There the complex structures `J(z, v z)` are
  `J_e(t, v)`. So these are bounded, with bounded gradient in the metric, and `D_v` is a
  Cauchy–Riemann operator for them.
* **The exponent.** The charts of the moduli spaces of planes and the gluing of planes take place in
  `W^{1,p}` with `p > 2`, where sections are continuous, while the finiteness of rigid planes and
  the transversality theory use `W^{1,2}`. When `D_v : W^{1,2} → L²` is Fredholm, as it is for the
  PSS planes
  (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive`), the
  Cauchy–Riemann operator `D_v : W^{1,p} → Lᵖ` is Fredholm of the same index for every
  `2 ≤ p < ∞`, and it is onto if and only if `D_v` is onto on `W^{1,2}`.

The negative PSS plane of `H` is the positive plane of the reversed Hamiltonian `-H(-t)`
(`TauCeti.SymplecticForm.mem_floerPlanes_perturbation_negative`), so it is covered as well.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPlanes`: the coefficients of the
  linearized operator along a Floer plane form a Cauchy–Riemann field.
* `isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPlanes`: if the
  linearized operator is Fredholm on `W^{1,2}`, it is Fredholm on `W^{1,p}` for `2 ≤ p < ∞`, with
  the same index.
* `surjective_floerConformalW1pOperator_iff_of_mem_floerPlanes`: it is then onto on `W^{1,p}` if and
  only if it is on `W^{1,2}`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix C, on the linearized operator on
  `W^{1,p}`.
-/

public section

open Filter Set Function Topology MeasureTheory
open ContinuousLinearMap (snd)
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {E a : ℝ}

/-! ### The operator is a Cauchy–Riemann operator -/

/-- The structures `J(z, v z)` along a Floer plane are bounded, with bounded gradient in the
cylindrical metric: read in the end lift they are `J_e(t, v)`, for a map `v` with bounded
derivative and values in a compact set. -/
private theorem exists_forall_norm_le_and_norm_fderiv_le_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a) :
    ∃ C, ∀ z ∈ (univ : Set (ℝ × ℝ)), ‖(J z (v z)).toLinearMap.toContinuousLinearMap‖ ≤ C ∧
      ‖fderiv ℝ (fun z ↦ (J z (v z)).toLinearMap.toContinuousLinearMap) z‖ ≤
        C * √(cylindricalWeight z) := by
  have hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap :=
    contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) (hJ.of_le (by simp))
  have hJeper : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
      fun t ↦ hJeq (T₀, t) le_rfl
  have hv₁ := contDiff_one_of_mem_floerPlanes hv
  have hJ₁ : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) :=
    hJ.of_le (mod_cast le_top)
  set φ := realChart positive.cylindricalEndLift
  set f : ℝ × ℝ → V →L[ℝ] V := fun z ↦ (J z (v z)).toLinearMap.toContinuousLinearMap
  set G : ℝ × V → V →L[ℝ] V := fun p ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap
  obtain ⟨C₀, hC₀⟩ :=
    exists_forall_norm_almostComplexStructure_le_of_periodic_end hB hJe.continuous hJeper
      (fun z ↦ hJ₁.continuous.continuousAt) hv₁.continuous
      (fun _ ↦ positive.apply_eq_of_forall_realChart_cylindricalEndLift_eq
        fun ζ hζ ↦ hJeq ζ (by simpa using hζ.le))
      fun z _ ↦ apply_mem_of_mem_floerPlanes hv z
  -- The derivative of `G` is bounded on the compact set `[0, 1] × B`, and `f ∘ φ = G(t, v ∘ φ)`.
  obtain ⟨CG, hCG⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn
    (hJe.continuous_fderiv two_ne_zero).continuousOn
  obtain ⟨b, C, hb⟩ := exists_forall_norm_fderiv_comp_realChart_le_of_mem_floerPlanes hKH hH hB hJet
    hJeq hL hnd hKs hKt hJ hv
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le (u := f)
    (hJ₁.comp (contDiff_id.prodMk hv₁)) (b := max b (T₀ + 1)) (C := CG * max 1 C) fun ζ hζ hζt ↦ by
      have hvB := apply_mem_of_mem_floerPlanes hv (φ ζ)
      have hvφ : HasFDerivAt (v ∘ φ) (fderiv ℝ (v ∘ φ) ζ) ζ :=
        ((hv₁.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).differentiable
          one_ne_zero ζ).hasFDerivAt
      have hG : HasFDerivAt (G ∘ fun ζ : ℝ × ℝ ↦ (ζ.2, (v ∘ φ) ζ))
          ((fderiv ℝ G (ζ.2, v (φ ζ))).comp ((snd ℝ ℝ ℝ).prod (fderiv ℝ (v ∘ φ) ζ))) ζ :=
        (hJe.differentiable two_ne_zero _).hasFDerivAt.comp ζ (hasFDerivAt_snd.prodMk hvφ)
      have hfG : f ∘ φ =ᶠ[𝓝 ζ] G ∘ fun ζ : ℝ × ℝ ↦ (ζ.2, (v ∘ φ) ζ) := by
        filter_upwards [continuous_fst.continuousAt.eventually
          (lt_mem_nhds (show T₀ < ζ.1 by linarith [(le_max_right _ _).trans hζ]))] with ζ' hζ'
        simp only [f, G, φ, comp_apply, hJeq ζ' hζ'.le]
      rw [(hG.congr_of_eventuallyEq hfG).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      have hCG₀ := hCG (ζ.2, v (φ ζ)) ⟨hζt, hvB⟩
      gcongr
      · exact (norm_nonneg _).trans hCG₀
      · exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
      · exact hb ζ ((le_max_left _ _).trans hζ) hζt
  refine ⟨max C₀ C₁, fun z _ ↦ ⟨(hC₀ z).trans (le_max_left _ _), ?_⟩⟩
  have hρ : 0 < √(cylindricalWeight z) :=
    Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z (mem_univ z))
  have h := hC₁ z
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, mul_comm] at h
  exact h.trans (by gcongr; exact le_max_right _ _)

/-- **The linearized operator along a Floer plane is a Cauchy–Riemann operator.** Under the
hypotheses of `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPlanes`, the
coefficients of the linearized Floer operator along a Floer plane `v` in `B`, on the conformal jets
of the cylindrical weight, form a Cauchy–Riemann field for that weight and the complex structures
`J(z, v z)`: these are bounded, with bounded gradient in the cylindrical metric. -/
theorem isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a) :
    ConformalSobolev.IsCauchyRiemannField univ cylindricalWeight
      (fun z ↦ (J z (v z)).toLinearMap.toContinuousLinearMap)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) where
  contDiffOn := ((hJ.of_le (mod_cast le_top)).comp
    (contDiff_id.prodMk (contDiff_one_of_mem_floerPlanes hv))).contDiffOn
  mul_self z _ := (J z (v z)).toContinuousLinearMap_mul_self
  exists_norm_le := exists_forall_norm_le_and_norm_fderiv_le_of_mem_floerPlanes hKH hH hB hJet hJeq
    hL hnd hKs hKt hJ hv
  memLp := MemLp.mono_ac_top (E := V × V × V →L[ℝ] V)
    (memLp_floerConformalJetCoeff_of_mem_floerPlanes hKH hH hB hJet hJeq hL hnd hKs hKt hJ hv)
    ConformalSobolev.areaMeasure_absolutelyContinuous
  apply_eq := .of_forall fun z b d ↦ by simp [floerConformalJetCoeff_apply]

/-! ### The operator on `W^{1,p}` -/

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Fredholm index of a Floer plane does not depend on the exponent.** For data as in
`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPlanes`, let `v` be a Floer plane
in `B` whose linearized operator `D_v : W^{1,2}(ℂ, V) → L²(ℂ, V)`, for the cylindrical weight of the
plane, is Fredholm. Then for every `2 ≤ p < ∞` the operator `D_v : W^{1,p}(ℂ, V) → Lᵖ(ℂ, V)`, for
the norms of the cylindrical metric, is Fredholm of the same index. -/
theorem isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a)
    (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (hF : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm) :
    (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm ∧
    (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).index =
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).index := by
  rw [floerConformalSobolevOperator_def] at hF ⊢
  rw [floerConformalW1pOperator_def]
  exact (isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPlanes hKH hH hB hJet hJeq hL hnd
    hKs hKt hJ hv).isFredholm_and_index_eq_of_H1 hasBoundedGeometry_cylindricalWeight
      isHeight_cylindricalHeight hp hpt hF

/-- **Regularity of a Floer plane does not depend on the exponent.** For data as in
`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPlanes`, let `v` be a Floer plane
in `B` whose linearized operator `D_v : W^{1,2}(ℂ, V) → L²(ℂ, V)` is Fredholm, and let `2 ≤ p < ∞`.
Then `D_v` is onto as an operator `W^{1,p}(ℂ, V) → Lᵖ(ℂ, V)`, for the norms of the cylindrical
metric, if and only if it is onto as an operator `W^{1,2}(ℂ, V) → L²(ℂ, V)`. -/
theorem surjective_floerConformalW1pOperator_iff_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a)
    (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (hF : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm) :
    Surjective (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) ↔
    Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) := by
  rw [floerConformalSobolevOperator_def] at hF ⊢
  rw [floerConformalW1pOperator_def]
  exact (isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPlanes hKH hH hB hJet hJeq hL hnd
    hKs hKt hJ hv).surjective_iff_of_H1 hasBoundedGeometry_cylindricalWeight
      isHeight_cylindricalHeight hp hpt hF

end TauCeti.SymplecticForm
