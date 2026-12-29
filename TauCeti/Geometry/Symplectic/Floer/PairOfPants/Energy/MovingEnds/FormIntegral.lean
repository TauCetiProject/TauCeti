/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Annulus
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds

/-!
# Closed two-forms over Floer solutions of bounded energy on spheres with moving input ends

Let `ω` be a nondegenerate two-form on a closed manifold `M`. For parameters `p` in a compact set
`A`, let `S_p` be the plane minus finitely many centers `c p i`, a sphere with moving input ends of
scales `a p i` and an output end at `∞`, and let `K_p` and `J_p` be Floer data on `S_p` which far
out on the ends are cylindrical with ends independent of `p`: `H_i(t) dt` and `J_i(t)` on the input
end `i`, and `Hout(t) dt` and `Jout(t)` on the output end, for Hamiltonians of period one with
isolated one-periodic orbits. This file shows that the energy of a solution `u : S_p → M` of the
Floer equation `(du - X_{K_p})^{0,1} = 0` controls the integral of every closed two-form `φ` along
`u`, uniformly in the parameter: for every `E` there is a constant `C` with `‖∫_{Σ_R} u^* φ‖ ≤ C`
for all `p ∈ A`, all `C³` solutions of energy at most `E` and all truncations `Σ_R` of `S_p`
(`IsNondegenerate.exists_forall_norm_setIntegral_puncturedSphereTruncation_le_of_floer`, in the
namespace `TauCeti.SmoothTwoForm`). It is the analogue, for punctures that move with the parameter,
of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.FormIntegral`.

The solutions are not assumed to converge along the ends, and the pullback `u^* φ` is not assumed
to be integrable over `S_p`. The truncations at one fixed height of the spheres `S_p`, `p ∈ A`,
form a compact family, over which the integral is bounded in terms of the energy
(`IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`). The annuli of the ends
beyond this height are arbitrarily long. In the charts of the ends, which move with `p`, they are
Floer cylinders of end data that do not depend on `p`, of energy at most `E`, and there the integral
is bounded independently of the length and of the center and the scale of the end
(`IsNondegenerate.exists_forall_norm_rectangleIntegral_realChart_add_mul_le_of_floer`).

The spheres that compare the two products `(x₁ x₂) x₃` and `x₁ (x₂ x₃)` in the proof that the
pair-of-pants product is associative form such a family.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_forall_norm_rectangleIntegral_realChart_add_mul_le_of_floer`: the integral
  of a closed two-form along an end read through an affine map is bounded in terms of the energy,
  uniformly in the affine map and in the length of the end.
* `IsNondegenerate.exists_forall_norm_setIntegral_puncturedSphereTruncation_le_of_floer`: the
  integral of a closed two-form over the truncations of a sphere with moving input ends is bounded
  in terms of the energy, uniformly over a compact family.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through a family of
  punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 8.1, on the energy of solutions of the inhomogeneous equation.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}

/-- **Closed two-forms along an end read through an affine map.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, `H_q` a `C³` Hamiltonian of period one with isolated one-periodic
orbits, and `J_q(t)` structures of period one, tamed by `ω` and `C²` in the charts of `M`. For every
closed `C¹` two-form `φ` and every `E₀` there is a constant `C` with the following property. Let
`A(w) = c + a w`, `a ≠ 0`, send the part `s > T` of the end of `q` into an open set `U`, and let `u`
be a `C³` solution on `U`, of energy at most `E₀`, of the Floer equation for data which, read
through `A`, are `H_q(t) dt` and `J_q(t)` beyond `T`. Then the integral of `φ` over `u ∘ A ∘ φ'_q`
on `[b, R] × [0, 1]` is at most `C` in norm for all `T < b ≤ R`. The constant does not depend on
`A`, `T` or the length `R - b`. -/
theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_realChart_add_mul_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {H : Puncture → ℝ → M → ℝ} (q : Puncture) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : Periodic Jq 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃c a : ℂ⦄, a ≠ 0 → ∀ ⦃K : ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃T : ℝ⦄,
      (∀ w x, T ≤ q.endSign * (q.endCoord w).re →
        (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
          H q (q.endCoord w).im x • q.endAngularForm w) →
      ∀ ⦃J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄,
      (∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
        Jq t x) →
      ∀ ⦃U : Set (ℝ × ℝ)⦄, IsOpen U →
      (∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U) →
      ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ ⦃b R : ℝ⦄, T < b → b ≤ R → ‖rectangleIntegral φ
        ((u ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) (b, 0) (R, 1)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ
    (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJ hJp hJt
    (fun _ ↦ eventually_forall_mem_periodicSolutions_positiveEndHamiltonian_eq hiso) E₀
  refine ⟨C, fun c a ha K T hKH J hJq U hU hUq u hu hfl hE b R hTb hbR ↦ ?_⟩
  -- The reading of the end is a Floer half-cylinder of the end data, of energy at most `E₀`.
  obtain ⟨hv, hvfl, hvE⟩ :=
    IsNondegenerate.contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart ha
      hKH hH (fun t ↦ (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
        (by norm_num)) hU hUq (by norm_num) hu hJq hfl
  exact hC (a := T) (b := R + 1) (hv.mono (prod_mono Ioo_subset_Ioi_self subset_rfl))
    (fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun z hz ↦ hvfl z hz.1.1)
    ((lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans (hvE.trans hE))
    b ⟨hTb, by linarith⟩ R ⟨hTb.trans_le hbR, by linarith⟩ hbR

section Family

variable {ι P : Type*} [Finite ι] {A : Set P} {c a : P → ι → ℂ}
  {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
  {Jin : ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The annuli of the input end `i` beyond the height `max T₀ 1`, uniformly over the family. -/
private theorem IsNondegenerate.exists_forall_norm_setIntegral_inputAnnulus_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (i : ι)
    (ha₀ : ∀ p ∈ A, ∀ i, a p i ≠ 0)
    (hsep : ∀ p ∈ A, Pairwise fun i j ↦ ‖a p i‖ / 2 + ‖a p j‖ / 2 ≤ ‖c p i - c p j‖)
    (hJt : ∀ p ∈ A, ∀ z ∈ movingEndsDomain (c p), ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hK : ∀ p ∈ A, ∀ z x v, T₀ ≤ z.re → K p (c p i + a p i * zero.cylindricalEndLift z) x
      (a p i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hH : Periodic (H i) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H i)))
    (hJin : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jin i z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJe : ∀ p ∈ A, ∀ s t x, T₀ ≤ s →
      J p (realChart (fun z ↦ c p i + a p i * zero.cylindricalEndLift z) (s, t)) x = Jin i t x)
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ p ∈ A, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (movingEndsDomain (c p)) →
      (∀ z ∈ movingEndsDomain (c p),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in movingEndsDomain (c p), ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ ⦃b R : ℝ⦄, max T₀ 1 < b → b ≤ R →
        ‖∫ z in movingEndChart (c p) (a p) (some i) '' (Ioc b R ×ˢ Ico 0 1),
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, fun p hp ↦ hp.elim⟩
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hdom (p : P) (hp : p ∈ A) (ζ : ℝ × ℝ) (hζ : max T₀ 1 < ζ.1) :
      realChart (fun z ↦ c p i + a p i * zero.cylindricalEndLift z) ζ ∈ movingEndsDomain (c p) :=
    equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne (hsep p hp) (ha₀ p hp i)
      (zero_lt_one.trans ((le_max_right _ _).trans_lt hζ))
  -- The end structures are those of `J_{p₀}` along one circle of the end.
  have hJa (t : ℝ) (x : M) := hJe p₀ hp₀ (max T₀ 1 + 1) t x (by linarith [le_max_left T₀ 1])
  obtain ⟨C, hC⟩ :=
    hω.exists_forall_norm_rectangleIntegral_realChart_add_mul_le_of_floer hφ hdφ (H := fun _ ↦ H i)
      zero hH hHs hJin
      (fun t ↦ funext fun x ↦ by
        rw [← hJa, ← hJa, realChart_add_mul_cylindricalEndLift_add_one])
      (fun t x ↦ hJa t x ▸ hJt p₀ hp₀ _ (hdom p₀ hp₀ _ (by simp)) x) hiso E₀
  refine ⟨C, fun p hp u hu hfl hE b R hb hbR ↦ ?_⟩
  rw [setIntegral_image_movingEndChart_eq_rectangleIntegral (hφ.of_le (by norm_num))
    (fun j _ ↦ ha₀ p hp j) (isOpen_movingEndsDomain _) (hu.of_le (by norm_num))
    (fun ζ hζ ↦ by rw [movingEndChart_some]; exact hdom p hp ζ hζ) hb hbR, movingEndChart_some,
    ← realChart_add_mul_comp_positiveEndChart_zero, ← comp_assoc]
  exact hC (ha₀ p hp i) (fun w x hw ↦ comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_zero
      (hK p hp) (by positivity) (le_max_left _ _) hw x)
    (fun s t x hs ↦ by
      rw [realChart_add_mul_positiveEndChart_zero]
      exact hJe p hp s t x ((le_max_left _ _).trans hs))
    (isOpen_movingEndsDomain _)
    (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hdom p hp ζ hζ)
    hu hfl hE hb hbR

/-- The annuli of the output end beyond the height `max T₀ 1`, uniformly over the family. -/
private theorem IsNondegenerate.exists_forall_norm_setIntegral_outputAnnulus_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hout : ∀ p ∈ A, ∀ i, ‖c p i‖ + ‖a p i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hJt : ∀ p ∈ A, ∀ z ∈ movingEndsDomain (c p), ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hK : ∀ p ∈ A, ∀ z x v, z.re ≤ -T₀ → K p (inf.cylindricalEndLift z) x
      (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : Periodic Hout 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout))
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJe : ∀ p ∈ A, ∀ s t x, T₀ ≤ s → J p (endChart inf (-s, t)) x = Jout t x)
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ p ∈ A, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (movingEndsDomain (c p)) →
      (∀ z ∈ movingEndsDomain (c p),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in movingEndsDomain (c p), ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ ⦃b R : ℝ⦄, max T₀ 1 < b → b ≤ R →
        ‖∫ z in movingEndChart (c p) (a p) none '' (Ioc b R ×ˢ Ico 0 1),
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, fun p hp ↦ hp.elim⟩
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hdom (p : P) (hp : p ∈ A) (ζ : ℝ × ℝ) (hζ : max T₀ 1 < ζ.1) :
      positiveEndChart inf ζ ∈ movingEndsDomain (c p) :=
    equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun i ↦ by linarith [hout p hp i, norm_nonneg (a p i)]) ((le_max_right _ _).trans_lt hζ)
  -- In the positive end chart of `∞` the end structures are `Jout(-t)`.
  have hJe' (p : P) (hp : p ∈ A) (s t : ℝ) (x : M) (hs : max T₀ 1 ≤ s) :
      J p (positiveEndChart inf (s, t)) x = Jout (-t) x := by
    rw [positiveEndChart_inf]
    exact hJe p hp s (-t) x ((le_max_left _ _).trans hs)
  have hJa (t : ℝ) (x : M) := hJe' p₀ hp₀ (max T₀ 1 + 1) t x (by linarith)
  obtain ⟨C, hC⟩ :=
    hω.exists_forall_norm_rectangleIntegral_realChart_add_mul_le_of_floer hφ hdφ (H := fun _ ↦ Hout)
      inf hH hHs (Jq := fun t ↦ Jout (-t))
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun z : ℝ × ℝ ↦ (z.1, -z.2)) (hJout α)
        (by fun_prop) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t ↦ funext fun x ↦ by
        simpa only [hJa] using congrArg (fun z ↦ J p₀ z x)
          (positiveEndChart_add_one inf (max T₀ 1 + 1) t))
      (fun t x ↦ hJa t x ▸ hJt p₀ hp₀ _ (hdom p₀ hp₀ _ (by simp)) x) hiso E₀
  refine ⟨C, fun p hp u hu hfl hE b R hb hbR ↦ ?_⟩
  rw [setIntegral_image_movingEndChart_eq_rectangleIntegral (hφ.of_le (by norm_num))
    (fun j hj ↦ by cases hj) (isOpen_movingEndsDomain _) (hu.of_le (by norm_num))
    (fun ζ hζ ↦ by rw [movingEndChart_none]; exact hdom p hp ζ hζ) hb hbR, movingEndChart_none]
  have h := hC one_ne_zero (fun w x hw ↦ comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_inf
      (hK p hp) (by positivity) (le_max_left _ _) hw x)
    (fun s t x hs ↦ by rw [realChart_zero_add_one_mul]; exact hJe' p hp s t x hs)
    (isOpen_movingEndsDomain _)
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hdom p hp ζ hζ) hu hfl hE hb hbR
  rwa [TauCeti.Complex.realChart_zero_add_one_mul_eq_id, comp_id] at h

variable [TopologicalSpace P]

/-- **Closed two-forms over families of Floer solutions of bounded energy with moving input ends.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`. For parameters `p` in a compact subset
`A` of a topological space, let `c p i` and `a p i ≠ 0` be the centers and the scales of finitely
many input ends, continuous in `p`, such that the discs `‖w - c p i‖ < ‖a p i‖ / 2` are pairwise
disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`. Let `K_p` be perturbation data on the plane minus
the centers whose Hamiltonian vector fields are continuous in the parameter, the point of the domain
and the point of `M`, and `J_p(z, x)` almost complex structures tamed by `ω` and continuous in
`(p, z, x)`, all in the charts of `M`. Suppose that beyond the height `T₀` of the ends, whatever the
parameter, the data are `H_i(t) dt` and `J_i(t)` in the end lift `z ↦ c p i + a p i φ₀(z)` of the
input end `i` and `Hout(t) dt` and `Jout(t)` in the end lift `φ_∞` of the output end, for `C³`
Hamiltonians of period one with isolated one-periodic orbits and structures which are `C²` in
`(t, x)` in the charts of `M`. Then for every closed `C¹` two-form `φ` on `M` and every `E₀` there
is a constant `C` such that `‖∫_{Σ_R} u^* φ‖ ≤ C` for every `p ∈ A`, every `C³` solution `u` of the
Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p` on the plane minus the centers `c p i` of energy
at most `E₀`, and every truncation `Σ_R`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_puncturedSphereTruncation_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hA : IsCompact A)
    (hc : ContinuousOn c A) (ha : ContinuousOn a A) (ha₀ : ∀ p ∈ A, ∀ i, a p i ≠ 0)
    (hsep : ∀ p ∈ A, Pairwise fun i j ↦ ‖a p i‖ / 2 + ‖a p j‖ / 2 ≤ ‖c p i - c p j‖)
    (hout : ∀ p ∈ A, ∀ i, ‖c p i‖ + ‖a p i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ({q : P × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈ movingEndsDomain (c q.1)} ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ({q : P × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈ movingEndsDomain (c q.1)} ×ˢ (extChartAt I α).target))
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ({q : P × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈ movingEndsDomain (c q.1)} ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ movingEndsDomain (c p), ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hKin : ∀ p ∈ A, ∀ i z x v, T₀ ≤ z.re → K p (c p i + a p i * zero.cylindricalEndLift z) x
      (a p i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ p ∈ A, ∀ z x v, z.re ≤ -T₀ → K p (inf.cylindricalEndLift z) x
      (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout))
    (hJin : ∀ i α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jin i z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJine : ∀ p ∈ A, ∀ i s t x, T₀ ≤ s →
      J p (realChart (fun z ↦ c p i + a p i * zero.cylindricalEndLift z) (s, t)) x = Jin i t x)
    (hJoute : ∀ p ∈ A, ∀ s t x, T₀ ≤ s → J p (endChart inf (-s, t)) x = Jout t x)
    (hiso : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
        y' 0 = p → y' = y)
    (hisoout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ p ∈ A, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (movingEndsDomain (c p)) →
      (∀ z ∈ movingEndsDomain (c p),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in movingEndsDomain (c p), ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c p) (a p) R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have := Fintype.ofFinite ι
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  set T := max T₀ 1 + 1
  have hT : 1 ≤ T := by linarith [le_max_right T₀ 1]
  -- The truncations at the height `T` form a compact family, so the integrals over their parts are
  -- bounded.
  have hsub : {q : P × (ℝ × ℝ) | q.1 ∈ A ∧
      q.2 ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c q.1) (a q.1) T} ⊆
      {q : P × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈ movingEndsDomain (c q.1)} :=
    fun q hq ↦ ⟨hq.1, preimage_puncturedSphereTruncation_subset (ha₀ _ hq.1) T hq.2⟩
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ₀
    (isCompact_setOf_mem_preimage_puncturedSphereTruncation hA hc ha T)
    (fun α ↦ (hXs α).mono (prod_mono hsub subset_rfl))
    (fun α ↦ (hXt α).mono (prod_mono hsub subset_rfl))
    (fun α ↦ (hJc α).mono (prod_mono hsub subset_rfl))
    (fun q hq ↦ hJt _ hq.1 _ (hsub hq).2) E₀
  -- The annuli beyond the height `T` are bounded for each end.
  choose Cin hCin using fun i ↦ hω.exists_forall_norm_setIntegral_inputAnnulus_le_of_floer hφ hdφ i
    ha₀ hsep hJt (fun p hp ↦ hKin p hp i) (hH i) (hHs i) (hJin i) (fun p hp ↦ hJine p hp i)
    (hiso i) E₀
  obtain ⟨Cout, hCout⟩ := hω.exists_forall_norm_setIntegral_outputAnnulus_le_of_floer (a := a) hφ
    hdφ hout hJt hKout hHout hHouts hJout hJoute hisoout E₀
  refine ⟨max C (C + ∑ e : Option ι, e.elim Cout Cin), fun p hp u hu hfl hE ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (movingEndsDomain (c p)) := hu.of_le (by norm_num)
  refine norm_setIntegral_preimage_puncturedSphereTruncation_le (ha₀ p hp) (hsep p hp) (hout p hp)
    hT (integrableOn_preimage_puncturedSphereTruncation_apply_mfderiv (ha₀ p hp) hφ₀ hu₁)
    (fun R hR ↦ ?_) fun e R hR ↦ ?_
  · have hRS := preimage_puncturedSphereTruncation_subset (c := c p) (ha₀ p hp) R
    exact hC (p := p) (isCompact_preimage_puncturedSphereTruncation _ _ R).measurableSet
      (fun z hz ↦ ⟨hp, puncturedSphereTruncation_mono (c := c p) (a := a p) hR hz⟩)
      (fun z hz ↦ (hu₁.contMDiffAt ((isOpen_movingEndsDomain _).mem_nhds
        (hRS hz))).mdifferentiableAt one_ne_zero)
      (fun z hz ↦ hfl z (hRS hz)) ((lintegral_mono_set hRS).trans hE)
  · cases e with
    | none => exact hCout p hp hu hfl hE (lt_add_one _) hR
    | some i => exact hCin i p hp hu hfl hE (lt_add_one _) hR

end Family

end TauCeti.SmoothTwoForm
