/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Nondegenerate

/-!
# The energy of Floer pairs of pants with continuation necks and nondegenerate ends

The pair-of-pants products of two choices of end Hamiltonians are compared by the family of pairs
of pants with continuation necks on their ends: the perturbation
`K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` on `S = ℂ ∖ {0, 1}` interpolates,
on each end `q`, from the inner Hamiltonian `G_q` to the outer Hamiltonian `H_q` across a neck at
the signed longitudinal coordinate `L_q`, and is `H_q(t) dt` beyond the height `2 + ∑ q, |L_q|`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le`). The counts of
the family are indexed by cap classes of the asymptotic orbits, and they count Floer solutions whose
asymptotic orbits are nondegenerate orbits of the outer Hamiltonians.

The energy identity, action bound and energy cutoff of the family at cap classes
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation.CapClass`) assume that the end
loops of the map converge in `C¹`, through charts of the target, to smooth loops. This file
removes that assumption for Floer solutions in a closed symplectic manifold `(M, ω)` whose ends
are cylindrical and nondegenerate in symplectic charts beyond a height `s₀ ≥ 2 + ∑ q, |L_q|`: such
ends converge in `C¹`, exponentially fast, to smooth orbits
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Nondegenerate`). For cap classes
`κ₀`, `κ₁`, `κ` of the asymptotic loops `γ₀`, `γ₁`, `γ` of such a solution `u`, with almost
complex structures tamed by `ω`, `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, the results below
are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* **the energy identity**
  `E(u) = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) - ∫_S R_{K_L}(u)`,
  for integrable energy
  (`integral_floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_action_of_cylindrical`),
  where `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action` and
  `a((κ₀ ⊔_u κ₁) -ᵥ κ)` the area of the class of `u` relative to the three cap classes;
* **the action bound** `-∑ q, (B_q + D_q) ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) +
  a((κ₀ ⊔_u κ₁) -ᵥ κ)`
  (`neg_sum_le_action_add_action_sub_action_of_pairOfPantsContinuationPerturbation_of_cylindrical`);
* **the energy cutoff**: the energy of `u` over every region `Ω ⊆ S` is at most
  `A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + ∑ q, (B_q + D_q)`
(`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le_action_add_of_cylindrical`).

The last two need no hypothesis on the energy of `u`, and their constant `∑ q, (B_q + D_q)` bounds
the integrated curvature of `K_L` for all neck positions
(`abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le`, in the namespace
`TauCeti.SmoothTwoForm`).
So for fixed cap classes of the asymptotic orbits the action bound bounds below the areas of the
classes of all solutions of the family between them, whatever the neck positions, which supports
the coefficients of the homotopy that the family defines; and the energy cutoff bounds the energy
of the solutions whose class has bounded area, as the compactness of the family needs.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup
open scoped Topology NNReal _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω₀ : SymplecticForm V}
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ}
  {B D L : Puncture → ℝ} {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The energy identity of a Floer pair of pants with continuation necks and nondegenerate ends
at cap classes of its asymptotic orbits.** Let `ω` be a closed nondegenerate two-form on a compact
manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical
classes. Let `K_L` be the pair-of-pants perturbation with continuation necks at the positions `L_q`
from period-one `C¹` inner Hamiltonians `G_q` to outer Hamiltonians `H_q`. Let `u` be a smooth
solution of `(du - X_{K_L})^{0,1} = 0` on `S` whose energy density and symplectic area density are
integrable over `S`, whose loops along the input ends `0`, `1` and the output end converge to loops
`γ₀`, `γ₁` and `γ`, and whose ends are cylindrical and nondegenerate in symplectic charts beyond a
height `s₀ ≥ 2 + ∑ q, |L_q|`, as in
`integral_floerEnergyDensity_eq_action_add_action_sub_action_of_cylindrical`. Then for cap classes
`κ₀`, `κ₁`, `κ` of these loops the energy of `u` is the capped actions of the inputs, for the outer
Hamiltonians, minus that of the output, plus the area of the class of `u` relative to the three cap
classes, minus the integrated curvature of `K_L`. -/
theorem integral_floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_action_of_cylindrical
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
              Complex.I)
          u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {s₀ : ℝ} (hs₀ : 2 + ∑ q, |L q| ≤ s₀) {Y : Puncture → Set M} (hY : ∀ q, IsCompact (Y q))
    (huY : ∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ Y q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q s t, s₀ < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ Y q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hYφ : ∀ q, Y q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ Y q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    {H' : Puncture → ℝ → V → ℝ} (hHH' : ∀ q t, ∀ y ∈ Y q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ Y q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hYW : ∀ q, univ ×ˢ (φ q '' Y q) ⊆ W q)
    {Λ : Puncture → ℝ≥0}
    (hΛ : ∀ q, LipschitzWith (Λ q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' Y q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hΛ q) 0 1) (x 0))
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
              Complex.I)
          z (u z) :=
  -- The datum is `C¹` on `S × M` and equal to `H_q(t) dt` beyond the height `2 + ∑ q, |L_q|`.
  hω.integral_floerEnergyDensity_eq_action_add_action_sub_action_of_cylindrical (H := H)
    (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L)
    (fun _ _ x hw ↦ pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw x) hH hHs
    hu hfloer hE hA
    (ω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation hG hH hGs hHs L
      hu.continuousOn)
    hs₀ hY huY hJq hJt φ hYφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hYW hΛ hnd hγ₀ hγ₁ hγ ha₀ ha₁
    ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ

/-- **The energy cutoff of a Floer pair of pants with continuation necks and nondegenerate ends at
cap classes of its asymptotic orbits.** Under the hypotheses of
`integral_floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_action_of_cylindrical`,
without integrability of the energy density, let the almost complex structures `J z` be tamed by
`ω`, and let `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`. Then the energy of `u` over every region
`Ω ⊆ S` is at most the capped actions of the inputs, for the outer Hamiltonians, minus that of the
output, plus the area of the class of `u` relative to the three cap classes, plus
`∑ q, (B_q + D_q)`, whatever the neck positions. -/
theorem
  setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le_action_add_of_cylindrical
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
              Complex.I)
          u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {s₀ : ℝ} (hs₀ : 2 + ∑ q, |L q| ≤ s₀) {Y : Puncture → Set M} (hY : ∀ q, IsCompact (Y q))
    (huY : ∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ Y q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q s t, s₀ < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ Y q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hYφ : ∀ q, Y q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ Y q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    {H' : Puncture → ℝ → V → ℝ} (hHH' : ∀ q t, ∀ y ∈ Y q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ Y q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hYW : ∀ q, univ ×ˢ (φ q '' Y q) ⊆ W q)
    {Λ : Puncture → ℝ≥0}
    (hΛ : ∀ q, LipschitzWith (Λ q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' Y q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hΛ q) 0 1) (x 0))
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) + ∑ q, (B q + D q) :=
  -- The integrated curvature of `K_L` along `u` is at least `-∑ q, (B_q + D_q)`.
  hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical (H := H)
    (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L)
    (fun _ _ x hw ↦ pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw x) hH hHs
    hu hfloer hA
    (ω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation hG hH hGs hHs L
      hu.continuousOn)
    hs₀ hY huY hJq hJt φ hYφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hYW hΛ hnd hγ₀ hγ₁ hγ ha₀ ha₁
    ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ
    (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le hG hH
      hGs hHs hGB hHB hD L u _)).1 hJ hΩ

/-- **The action bound of a Floer pair of pants with continuation necks and nondegenerate ends at
cap classes of its asymptotic orbits.** Under the hypotheses of
`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le_action_add_of_cylindrical`,
the capped actions of the inputs, for the outer Hamiltonians, minus that of the output, plus the
area of the class of `u` relative to the three cap classes, is at least `-∑ q, (B_q + D_q)`,
whatever the neck positions. For fixed cap classes of the asymptotic orbits this bounds below the
area of the class of every solution of the family between them. -/
theorem
  neg_sum_le_action_add_action_sub_action_of_pairOfPantsContinuationPerturbation_of_cylindrical
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
              Complex.I)
          u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {s₀ : ℝ} (hs₀ : 2 + ∑ q, |L q| ≤ s₀) {Y : Puncture → Set M} (hY : ∀ q, IsCompact (Y q))
    (huY : ∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ Y q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q s t, s₀ < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ Y q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hYφ : ∀ q, Y q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ Y q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    {H' : Puncture → ℝ → V → ℝ} (hHH' : ∀ q t, ∀ y ∈ Y q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ Y q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hYW : ∀ q, univ ×ˢ (φ q '' Y q) ⊆ W q)
    {Λ : Puncture → ℝ≥0}
    (hΛ : ∀ q, LipschitzWith (Λ q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' Y q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hΛ q) 0 1) (x 0))
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z)) :
    -∑ q, (B q + D q) ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) :=
  -- The integrated curvature of `K_L` along `u` is at least `-∑ q, (B_q + D_q)`.
  hω.neg_le_action_add_action_sub_action_of_isComplexLinearMap_of_cylindrical (H := H)
    (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L)
    (fun _ _ x hw ↦ pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw x) hH hHs
    hu hfloer hA
    (ω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation hG hH hGs hHs L
      hu.continuousOn)
    hs₀ hY huY hJq hJt φ hYφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hYW hΛ hnd hγ₀ hγ₁ hγ ha₀ ha₁
    ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ
    (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le hG hH
      hGs hHs hGB hHB hD L u _)).1 hJ

end TauCeti.SmoothTwoForm.IsNondegenerate
