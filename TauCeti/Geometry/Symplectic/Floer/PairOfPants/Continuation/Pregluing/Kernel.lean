/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel

/-!
# The kernel along a pair of pants glued to a continuation cylinder

Pair-of-pants products for two choices of end Hamiltonians are compared by gluing continuation
cylinders to the ends of the pair of pants `S = ℂ ∖ {0, 1}`. Let `u` be a pair of pants whose end
`q` carries the Hamiltonian `G_q`, and `v` a continuation cylinder from `G'_q` to `H'_q`, both
converging to the same orbit `x` of `G'_q`, and let `w_R = preglueEnd q x u v R`
(`TauCeti.Floer.preglueEnd`) be the pre-glued pair of pants, for the pair-of-pants perturbation
with its continuation neck on `q` at `2R`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation`). The expected tangent space of the glued
solutions near `w_R` is the kernel of the linearized operator
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the cylindrical weight. When `D_u` and `D_v` have
bounded right inverses, so do the operators `D_{w_R}` for long necks, with norms bounded
independently of `R`, and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`
(`exists_eventually_exists_rightInverse_continuationNecks_preglueEnd`,
`eventually_finiteDimensional_and_finrank_ker_continuationNecks_preglueEnd`, in the namespace
`TauCeti.SymplecticForm`). This file identifies the kernel itself, in the same namespace.

Pregluing `ξ₁ ∈ ker D_u` and `ξ₂ ∈ ker D_v` gives `ξ₁ + transfer (β_R ξ₂(· - 2R, ·))`
(`TauCeti.ConformalBandChart.endPreglue` along `TauCeti.Floer.farEndTransfer`, with the zero
stabilizers), the continuation section translated along the neck, cut off and transferred to the
end `q`. Its projection `p ↦ p - Q (D_{w_R} p)` to the kernel along the range of a right inverse
`Q` of `D_{w_R}` is a linear bijection from `ker D_u × ker D_v` onto `ker D_{w_R}`, for every bound
`C₁`, every large `R` and every right inverse of norm at most `C₁`
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuationNecks_preglueEnd`).
This is the gluing isomorphism of the kernels for glued coefficient fields
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued`), whose hypotheses the
coefficient fields of `D_u`, of `D_v` read in the end chart and of `D_{w_R}` satisfy by
`exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued`.
In particular, for a rigid regular pair of pants and a rigid regular continuation cylinder, with
`D_u` and `D_v` onto and `ker D_u = 0 = ker D_v`, the operator `D_{w_R}` is onto with zero kernel
for every large `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of the pair of pants and the
  compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the kernel of the linearized operator along a pre-glued curve.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The kernel along a pair of pants glued to a continuation cylinder is glued from the kernels
of the pieces.** Under the hypotheses of
`eventually_finiteDimensional_and_finrank_ker_continuationNecks_preglueEnd`, for every bound `C₁`,
every large gluing parameter `R` and every right inverse `Q` of the linearized operator `D_{w_R}` of
the pair-of-pants perturbation with its neck on `q` at `2R`, along the pre-glued pair of pants
`w_R = preglueEnd q x u v R`, with `‖Q‖ ≤ C₁`, the map sending `(ξ₁, ξ₂) ∈ ker D_u × ker D_v` to
`p - Q (D_{w_R} p)`, where `p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` is their pregluing at the end
`q` (`TauCeti.ConformalBandChart.endPreglue`), is a bijection onto `ker D_{w_R}`. Right inverses of
norm bounded independently of `R` exist
(`exists_eventually_exists_rightInverse_continuationNecks_preglueEnd`). -/
theorem eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuationNecks_preglueEnd
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (L : Puncture → ℝ) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u (positiveEndChart q ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v).comp
        Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
              (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker ×
            (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0)
              (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
                v).ker ↦
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
              (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued
      ω hG hH hGs hHs L q hJq hJqp hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
      hdvx' hM
  exact eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued ω q hJq
    (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)))
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y Complex.I) (w := preglueEnd q x u v)
    hglued hQu hQv C₁

end TauCeti.SymplecticForm
