/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Data.Set.Finite.Range
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.FormIntegral

/-!
# Finitely many classes of Floer pairs of pants below every area level

Let `K_p` and `J_p` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, for parameters `p` in a
compact set `A`, whose ends do not depend on `p`, such as the paths of data with fixed ends that
compare two choices of auxiliary data for the pair-of-pants product. Let `u_i` be solutions of the
Floer equations `(du - X_{K_{p_i}})^{0,1} = 0` on `S` in a closed manifold `M`, for parameters
`p_i ∈ A`, all with the same asymptotic loops `γ₀`, `γ₁` at the input ends and `γ` at the output
end. Gluing cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁` along `u_i` gives a cap class `κ₀ ⊔_{u_i} κ₁`
of `γ`, and for a cap class `κ` of `γ` the difference `B_i = (κ₀ ⊔_{u_i} κ₁) -ᵥ κ` is the class of
`u_i` relative to the three caps, an element of the spherical period group. The coefficients of the
pair-of-pants product count solutions by this class.

This file proves the support property of these coefficients, uniformly over the family. It is
needed for the coefficients of the product, where `A` is a point, and for those of the homotopy
between the products of two choices of data, which count the solutions over all parameters
together.

* Solutions of bounded energy represent only finitely many glued cap classes
  (`TauCeti.SmoothTwoForm.IsNondegenerate.finite_range_pantsGlue_of_floer`).
* When the symplectic form is closed and the curvature integrals of the solutions are bounded below,
  only finitely many classes of area less than `L` are represented, for every `L`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.finite_setOf_pantsGlue_vsub_area_lt_of_floer`).
  So a coefficient function that vanishes on the classes without a solution has finite support
  below every area level.

The period group is not assumed to be discrete. If the areas of the spherical classes are dense in
`ℝ`, infinitely many classes have area in a bounded interval, and bounds on the area and the Chern
number of a class need not restrict it to a finite set. The proof uses the integrals of all closed
two-forms `φ` on `M`, not only that of `ω`. The integrals of `u_i^* φ` over the truncations of `S`
are bounded in terms of the energy, uniformly in the parameter
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`),
and they converge to the difference of the `φ`-areas of the glued cap and of the caps of the inputs.
Hence the glued caps have bounded areas for all closed two-forms, and only finitely many cap classes
have such areas (`TauCeti.Floer.SphericalCapClass.finite_setOf_mk_of_forall_abs_area_le`). This last
step needs no equation for `u_i`, only the bounds for the integrals
(`TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le`, in
`TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants.Finite`), so it also applies to maps
obtained from Floer solutions by a change of the domain.

The solutions are assumed to converge along their ends in `C¹`, in charts which may depend on the
solution; for nondegenerate asymptotic orbits this is a consequence of finite energy. The smooth
caps of the loops of `u_i` at height `0`, which enter the area of a glued cap, exist as soon as the
asymptotic loops are contractible (`TauCeti.Floer.exists_isSmoothBasedCap_pairOfPantsInputLoop`).

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.finite_range_pantsGlue_of_floer`: solutions of bounded
  energy, over all parameters of a compact family of data with fixed ends, represent finitely many
  glued cap classes.
* `TauCeti.SmoothTwoForm.IsNondegenerate.finite_range_pantsGlue_of_floer_of_hasLoopLimit`: the same,
  for ends whose loops converge in `C¹`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.finite_setOf_pantsGlue_vsub_area_lt_of_floer`:
  finitely many classes of area below a given level are represented by solutions over all
  parameters of the family.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy) and Section 12.4 (the
  pair-of-pants product).
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V ι P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace P] {A : Set P} {ω : SmoothTwoForm I M} {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {p : ι → P} {u : ι → ℝ × ℝ → M}
  {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **Floer pairs of pants of bounded energy represent finitely many cap classes, uniformly over a
compact family, for ends converging in `C¹`.** This is
`TauCeti.SmoothTwoForm.IsNondegenerate.finite_range_pantsGlue_of_floer` with the convergence of the
ends of the `u_i` given as limits of their loops in `C¹` (`TauCeti.Floer.HasLoopLimit`), the
input ends in the end charts and the output end with the height reversed. -/
theorem finite_range_pantsGlue_of_floer_of_hasLoopLimit (hω : ω.IsNondegenerate)
    (hA : IsCompact A)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJq : ∀ q α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq q z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hKH : ∀ p ∈ A, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hpA : ∀ i, p i ∈ A)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p i) z (u i z))
        (ω.perturbedMFDeriv (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    {E₀ : ℝ} (hE : ∀ i, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z) ≤
        ENNReal.ofReal E₀)
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hin : ∀ i (q : Puncture), q ≠ .inf → ∃ g, HasLoopLimit I (u i ∘ endChart q) g)
    (hout : ∀ i, ∃ g, HasLoopLimit I (fun z ↦ u i (endChart .inf (-z.1, z.2))) g)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) :
    (range fun i ↦ SphericalCapClass.pantsGlue
      (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
      (SphericalCapClass.transport
        (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
      (SphericalCapClass.transport
        (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁)).Finite := by
  -- Every closed two-form has bounded integrals over the solutions.
  choose C hC using fun φ : closedForms I M 2 ↦
    hω.exists_forall_norm_setIntegral_truncation_le_of_floer (φ.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms I _).mp φ.property) hA hXs hXt hJc hJq hJt hKH hH hHs hJe hiso E₀
  exact SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le hu hγ₀ hγ₁ hγ hin
    hout hc₀ hc₁ h C
    (fun φ i ↦ .of_forall (hC φ (p i) (hpA i) ((hu i).of_le (by simp)) (hfloer i) (hE i))) κ₀ κ₁

/-- **Floer pairs of pants of bounded energy represent finitely many cap classes, uniformly over a
compact family.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K_p` and
`J_p` be Floer data on the pair of pants `S`, for parameters `p` in a compact set `A`. The
Hamiltonian vector fields of `K_p` and the structures `J_p(z, x)` are continuous in `(p, z, x)`,
in the charts of `M`, and `J_p(z, x)` is tamed by `ω`. Beyond the height `T₀` of every end `q` the
data are `H_q(t) dt` and `J_q(t)`, whatever the parameter, for `C³` Hamiltonians `H_q` of period one
with isolated one-periodic orbits and structures `J_q(t, x)` which are `C²` in `(t, x)`. Let `u_i`
be smooth solutions of the Floer equation `(du - X_{K_{p_i}})^{0,1} = 0` for `J_{p_i}` on `S`, with
`p_i ∈ A` and energy at most `E₀`, whose ends converge to contractible loops `γ₀`, `γ₁` and `γ`, in
`C¹` through charts of `M`. Then for all cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁` only finitely
many cap classes of `γ` are of the form `κ₀ ⊔_{u_i} κ₁`.

The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in
particular the periods of `a` may be dense, and `ω` need not be closed. -/
theorem finite_range_pantsGlue_of_floer (hω : ω.IsNondegenerate) (hA : IsCompact A)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJq : ∀ q α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq q z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hKH : ∀ p ∈ A, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hpA : ∀ i, p i ∈ A)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p i) z (u i z))
        (ω.perturbedMFDeriv (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    {E₀ : ℝ} (hE : ∀ i, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z) ≤
        ENNReal.ofReal E₀)
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ i, ∀ q : Puncture,
      ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart q (q.endSign * s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart q (q.endSign * s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart q (q.endSign * z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) :
    (range fun i ↦ SphericalCapClass.pantsGlue
      (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
      (SphericalCapClass.transport
        (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
      (SphericalCapClass.transport
        (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁)).Finite :=
  hω.finite_range_pantsGlue_of_floer_of_hasLoopLimit hA hXs hXt hJc hJq hJt hKH hH hHs hJe hiso hpA
    hu hfloer hE hγ₀ hγ₁ hγ
    -- The ends converge with their derivatives through charts, so their loops converge in `C¹`.
    (fun i q hq ↦ by
      obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend i q
      simp only [Puncture.endSign_eq_one hq, one_mul, Prod.mk.eta] at hs hv
      exact ⟨_, .of_partialDiffeomorph
        (contMDiffOn_comp_endChart_of_ne_inf ((hu i).of_le (by simp)) hq) hξ hp ht hs hv⟩)
    (fun i ↦ by
      obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend i .inf
      simp only [Puncture.endSign_inf, neg_one_mul] at hs hv
      exact ⟨_, .of_partialDiffeomorph
        (contMDiffOn_comp_endChart_inf_comp_neg ((hu i).of_le (by simp))) hξ hp ht hs hv⟩)
    hc₀ hc₁ h κ₀ κ₁

/-- **Finitely many classes of Floer pairs of pants below every area level, uniformly over a
compact family.** Let `ω` be a closed nondegenerate two-form on a closed manifold `M`, and `a` a
homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes at the base points of
`γ₀`, `γ₁` and `γ`. Let `K_p` and `J_p`, for `p` in a compact set `A`, be Floer data on the pair of
pants `S` as in `finite_range_pantsGlue_of_floer`, with `K_p` of class `C¹` on `S × M` for each
`p ∈ A`, and `u_i` smooth solutions of the Floer equations of `K_{p_i}` and `J_{p_i}`, `p_i ∈ A`,
whose ends converge to the contractible loops `γ₀`, `γ₁` and `γ` in `C¹` through charts of `M`,
with integrable area densities and with curvature terms of integral at least `-C`. Let
`κ₀`, `κ₁` and `κ` be cap classes of the three loops. Then for every `L` only finitely many classes
of area less than `L` in the spherical period group are represented by a solution, that is, of the
form `(κ₀ ⊔_{u_i} κ₁) -ᵥ κ`.

The set is finite over all parameters in `A` together. No bound on the energy is assumed, and the
areas of the spherical classes may be dense in `ℝ`. For coefficients `n(B)` that count the
solutions in the class `B`, or the pairs of a parameter and a solution, this says that only
finitely many `B` of area less than `L` have `n(B) ≠ 0`. -/
theorem finite_setOf_pantsGlue_vsub_area_lt_of_floer
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hA : IsCompact A)
    (hK : ∀ p ∈ A, ∀ (w : ThricePuncturedSphere) x,
      ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
        (fun r : ℂ × M ↦ K p r.1 r.2) ((w : ℂ), x))
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJq : ∀ q α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq q z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hKH : ∀ p ∈ A, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hpA : ∀ i, p i ∈ A)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p i) z (u i z))
        (ω.perturbedMFDeriv (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    (harea : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      thricePuncturedSphereReal)
    {C : ℝ} (hC : ∀ i, -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x Complex.I) z (u i z))
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ i, ∀ q : Puncture,
      ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart q (q.endSign * s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart q (q.endSign * s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart q (q.endSign * z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) (L : ℝ) :
    {B : SphericalPeriodGroup a c | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁) -ᵥ κ = B) ∧
      PeriodGroup.area _ _ B < L}.Finite := by
  have hHc (q : Puncture) : Continuous (uncurry (H q)) := (hHs q).continuous
  -- It suffices that the solutions of area less than `L` glue to finitely many classes.
  -- This holds as their energy is at most a constant.
  refine Set.Finite.setOf_exists_eq_and (F := (· -ᵥ κ)) ?_
  refine hω.finite_range_pantsGlue_of_floer (V := V) (p := fun i : {i : ι // _} ↦ p i.val)
    (u := fun i ↦ u i.val) hA hXs hXt hJc hJq hJt hKH hH hHs hJe hiso (fun i ↦ hpA i.val)
    (fun i ↦ hu i.val) (fun i ↦ hfloer i.val)
    (E₀ := SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
      SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
      SphericalCapClass.action hσ hdσ ha (H .inf) h κ + L + C) (fun i ↦ ?_) (fun i ↦ hγ₀ i.val)
    (fun i ↦ hγ₁ i.val) (fun i ↦ hγ i.val) (fun i ↦ hend i.val) hc₀ hc₁ h κ₀ κ₁
  obtain ⟨i, hi⟩ := i
  have hR := hω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm (fun z hz x v ↦
    (contMDiffOn_thricePuncturedSphereReal_prod_univ_of_forall_contMDiffAt (hK _ (hpA i))
      v).contMDiffAt ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, ⟨⟩⟩))
    (hKH _ (hpA i)) hH (fun q ↦ (hHs q).of_le (by norm_num)) (hu i).continuousOn
  exact (hω.lintegral_floerEnergyDensity_le_action_add_action_sub_action_add (hK _ (hpA i))
    (hKH _ (hpA i)) hH hHc (hu i) (harea i) hR (hγ₀ i) (hγ₁ i) (hγ i) (hend i) ha₀ ha₁ ha hc₀ hc₁ h
    κ₀ κ₁ κ (hC i) (fun z hz ↦ hJt (p i) (hpA i) z hz (u i z)) (hfloer i)).trans
      (ENNReal.ofReal_le_ofReal (by gcongr))

end Finite

end TauCeti.SmoothTwoForm.IsNondegenerate
