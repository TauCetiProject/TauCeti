/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Linearization
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.MeasureTheory.Function.Holder

/-!
# The index and the kernel along a sphere with moving input ends pre-glued at its output end

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞` charted by the positive end chart `φ'_∞` of the
pair of pants; the associativity family of the pair-of-pants product lives on such spheres. Let
`u` solve the Floer equation far out on the output end, where the data are those of the output end
of a pair of pants, and converge there to an orbit `x`, and let `v` be a Floer cylinder breaking
off there. Gluing the broken configuration starts from the map `w_R = preglueEnd ∞ x u v R`
pre-glued at the output end (`TauCeti.Floer.preglueEnd`), and the expected tangent space of the
glued solutions near `w_R` is the kernel of the realization
`D_{w_R} : W^{1,2}_0 → L²` of the linearized Floer operator along `w_R`, on the sphere minus the
centers for the weight `TauCeti.Floer.movingEndsWeight c`. When `D_u` and the linearized operator
`D_v` of the end datum along `v` have bounded right inverses, so do the operators `D_{w_R}` for
long necks, with norms bounded independently of `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`, in
the namespace `TauCeti.SymplecticForm`). This file proves, in the same namespace:

* **The index is additive.** If `D_u` and `D_v` are Fredholm, then for every large `R` so is
  `D_{w_R}`, and `ind D_{w_R} = ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds`).
* **The dimension of the kernel is additive.** If `D_u` and `D_v` have bounded right inverses and
  finite-dimensional kernels, then for every large `R` the kernel of `D_{w_R}` is
  finite-dimensional and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`
  (`eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_movingEnds`), since all three
  operators are onto and their indices add.
* **The kernel is glued from the kernels of the pieces.** Pregluing `ξ₁ ∈ ker D_u` and
  `ξ₂ ∈ ker D_v` gives `ξ₁ + transfer (β_R ξ₂(· - 2R, ·))`
  (`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
  `TauCeti.Floer.movingEndFarTransfer` of the output end, with the zero stabilizers), the cylinder
  section translated along the neck, cut off and transferred to the output end. Its projection
  `p ↦ p - Q (D_{w_R} p)` to the kernel along the range of a right inverse `Q` of `D_{w_R}` is a
  linear bijection from `ker D_u × ker D_v` onto `ker D_{w_R}`, for every bound `C₁`, every large
  `R` and every right inverse of norm at most `C₁`
  (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_movingEnds`).
* **A rigid sphere and an index-one cylinder.** If `D_u` is onto with zero kernel and `D_v` is onto
  with a one-dimensional kernel, that kernel is spanned by the infinitesimal translation `∂s v`
  (`TauCeti.SymplecticForm.exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one`),
  and the kernel of `D_{w_R}` is the line spanned by the glued translation of `v`, its pregluing
  projected to the kernel, for every large `R`, by
  `exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_movingEnds`.

The index, the gluing of the kernels and the line come from the linear gluing theorems at an end
of a sphere with moving input ends
(`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq` and
`TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds`),
at the output end, applied to the coefficient fields of `D_u`, of `D_v` read in the end chart and
of `D_{w_R}`, which satisfy their hypotheses by
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`. Read in the
end chart, `D_v` is followed by the invertible multiplication by a rotation
(`TauCeti.Floer.endModelRotation`), which changes neither its index nor its kernel
(`TauCeti.Floer.isFredholm_and_index_jetOperator_endModelRotation_comp`,
`TauCeti.SymplecticForm.ker_jetOperator_endModelRotation_comp_floerJetCoeff`). These are the
counterparts for the output end of a sphere with moving input ends of the results for a recentred
output end of the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Kernel`.

The target is a symplectic vector space. The input ends are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the index and the kernel of the linearized operator along a pre-glued curve.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- **The index along a sphere with moving input ends pre-glued at its output end is additive.**
Let the centers `c i` and nonzero scales `a i` of a sphere with moving input ends be such that the
discs `|w - c i| < |a i| / 2` are pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`. Let
`(J, K_s, K_t)`, `u`, `x` and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`: data on the
sphere minus the centers which are those of the output end of a pair of pants beyond the height
`T₀ ≥ 2` of the output end, a map `u` solving the Floer equation there and converging
exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off there. If
the linearized operators `D_u : W^{1,2}_0 → L²` on the sphere minus the centers, for the weight
`movingEndsWeight c`, and `D_v : W^{1,2}(ℝ × S¹) → L²` are Fredholm, then for every large gluing
parameter `R` the linearized operator `D_{w_R}` along `w_R = preglueEnd ∞ x u v R` is Fredholm,
and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    (hDu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd inf x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd inf x u v R)).index =
          (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index +
            (ω.floerSobolevOperator 2
              (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (fun p ↦ positiveEndHamiltonian H inf p.2) v).index := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω hH hHs
      hJq hJqp (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) hJ hT₀ hJeq hKs hKt hK hx hxp hu
      hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation of the end chart is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ :=
    isFredholm_and_index_jetOperator_endModelRotation_comp inf hRot hRot' hFv hDv
  -- The index additivity of the linear gluing at the output end.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq
    ha hsep hout none hM (hRot.clm_comp ∞ hFv) (by simpa only [movingEndChart_none,
      transferCoeff_movingEndBandChart_none] using hMG) hNG hDu hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hFw, hind⟩ := hglue R hR _ hM' hM'B (by simpa only [movingEndCoord_none] using hcore)
    (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hend)
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hFw, hind⟩

/-- **The dimension of the kernel along a sphere with moving input ends pre-glued at its output
end.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`,
suppose moreover that the kernels of `D_u` and `D_v` are finite-dimensional, as they are along
regular Floer solutions between nondegenerate orbits. Then for every large gluing parameter `R`
the kernel of the linearized operator `D_{w_R}` along `w_R = preglueEnd ∞ x u v R` is
finite-dimensional, and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd inf x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd inf x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator
              {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
              (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu := surjective_of_comp_eq_id hQu
  have hsv := surjective_of_comp_eq_id hQv
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds
      ω hH hHs hJq hJqp ha hsep hout hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux'
      hdux' hvx' hdvx' hM hQu hQv
  have hFind :=
    eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds
      ω hH hHs hJq hJqp ha hsep hout hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux'
      hdux' hvx' hdvx' hM (IsFredholm.of_surjective hsu) (IsFredholm.of_surjective hsv)
  filter_upwards [hFind, hQ] with R ⟨hFw, hind⟩ ⟨Q, hQR, _⟩
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hFw.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ (surjective_of_comp_eq_id hQR), index_of_surjective _ hsu,
    index_of_surjective _ hsv] at hind
  exact_mod_cast hind

/-- **The kernel along a sphere with moving input ends pre-glued at its output end is glued from
the kernels of the pieces.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`,
suppose moreover that the kernels of `D_u` and `D_v` are finite-dimensional, as they are along
regular Floer solutions between nondegenerate orbits. Then for every bound `C₁`, every large
gluing parameter `R` and every right inverse `Q` of the linearized operator `D_{w_R}` along
`w_R = preglueEnd ∞ x u v R` with `‖Q‖ ≤ C₁`, the map sending `(ξ₁, ξ₂) ∈ ker D_u × ker D_v` to
`p - Q (D_{w_R} p)`, where `p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` is their pregluing at the output
end (`TauCeti.ConformalBandChart.endPreglue` along `TauCeti.Floer.movingEndFarTransfer`), is a
bijection onto `ker D_{w_R}`. Right inverses of norm bounded independently of `R` exist
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`). -/
theorem eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c))
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd inf x u v R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
            (ω.floerSobolevOperator 2
              (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker ↦
          (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd inf x u v R))
            |>.projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
              (movingEndFarTransfer ha hsep hout none) R (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω hH hHs
      hJq hJqp (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) hJ hT₀ hJeq hKs hKt hK hx hxp hu
      hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJq hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJq hv hvB
  rw [floerConformalSobolevOperator_def] at hQu
  rw [floerSobolevOperator_def] at hQv
  -- The gluing isomorphism of the kernels at the output end, for the coefficient fields of `D_u`,
  -- of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hbij⟩ :=
    exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds ha hsep hout
      none hM (hRot.clm_comp ∞ hFv) (by simpa only [movingEndChart_none,
        transferCoeff_movingEndBandChart_none] using hMG) hNG hQu
      (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
        (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ) hQv) B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact hbij R hR _ hM' hM'B (by simpa only [movingEndCoord_none] using hcore)
    (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hend)

/-- **The kernel along a rigid sphere with moving input ends glued to an index-one cylinder at its
output end.** Under the hypotheses of
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_movingEnds`, with `v`
of class `C³`, suppose that `D_u` has zero kernel, so that `u` is rigid and regular, and that
`D_v` has a one-dimensional kernel, as for a regular Floer cylinder of index one, that `v` is not
stationary, `∂s v ≠ 0` somewhere, and that the jet of `∂s v` is square integrable on the cylinder.
Then the class `ξ` of the jet of `∂s v` is a nonzero element of `W^{1,2}`, and for every bound
`C₁`, every large gluing parameter `R` and every right inverse `Q` of `D_{w_R}` with `‖Q‖ ≤ C₁`,
the kernel of `D_{w_R}` along `w_R = preglueEnd ∞ x u v R` is the line spanned by the glued
translation `p - Q (D_{w_R} p)`, `p = transfer (β_R ξ(· - 2R, ·))` the pregluing of `(0, ξ)`
along `TauCeti.Floer.movingEndFarTransfer`. -/
theorem exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = ⊥)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) 2 StripSobolev.stripMeasure)
    (hne : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker = 1) :
    ∃ ξ : CylinderSobolev.W1p V 2, ξ ≠ 0 ∧
      (ξ : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
        hj.toLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) ∧
      ∀ C₁ : ℝ, ∀ᶠ R in atTop,
        ∀ (Q : Lp V 2
            (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
            ConformalSobolev.H1 V
              {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c))
          (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd inf x u v R))),
          ‖Q‖ ≤ C₁ →
          (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd inf x u v R)).ker =
            ℝ ∙ ((ω.floerConformalSobolevOperator
                {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                  (preglueEnd inf x u v R))
                |>.projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
                (movingEndFarTransfer ha hsep hout none) R ((0, ()), (ξ, ()))).1 :
                ConformalSobolev.H1 V
              {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  obtain ⟨-, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv1 hvB
  -- The kernel of `D_v` is the line spanned by the class `ξ` of the jet of `∂s v`.
  obtain ⟨ξ, hξ0, hξ, hspan⟩ := exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one
    ω (q := 2) (by norm_num) (H := positiveEndHamiltonian H inf)
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hJq hv (fun s t ↦ hvp s t) hvF hFv hj hne hdim
  refine ⟨ξ, hξ0, hξ, fun C₁ ↦ ?_⟩
  have : FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker := by
    rw [hDu]
    infer_instance
  have : FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact Nat.one_pos)
  filter_upwards [
    eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_movingEnds
    ω hH hHs hJq hJqp ha hsep hout hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv1 hvp hvF hvB hκ hux' hdux'
    hvx' hdvx' hM hQu hQv C₁] with R hR Q hQ hQn
  -- Every element of the kernel is glued from `(0, a ξ)`, since `D_u` has zero kernel.
  exact ConformalBandChart.ker_eq_span_singleton_of_surjective_projKerOfRightInverse_endPreglue
    (hR Q hQ hQn).2 hDu hspan

end TauCeti.SymplecticForm
