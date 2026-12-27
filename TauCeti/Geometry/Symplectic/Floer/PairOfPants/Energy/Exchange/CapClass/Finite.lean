/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.FormIntegral
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Finitely many classes of the input-exchange family below every area level

Graded commutativity of the pair-of-pants product is proved with the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, of perturbation data on the pair of
pants `S = ℂ ∖ {0, 1}`, whose output end is the end at `∞` recentred at `c`. The coefficients of the
commutativity homotopy count pairs `(c, u)` of a parameter and a solution `u` of the Floer equation
of `K_c` by the class `A = (κ₀ ⊔_u κ₁) -ᵥ κ` of `u` relative to cap classes `κ₀`, `κ₁`, `κ` of its
asymptotic loops, an element of the spherical period group. Here `κ₀ ⊔_u κ₁` is glued along the
seamed pair of pants of `u ∘ Φ_c`, for the diffeomorphism `Φ_c = TauCeti.Floer.exchangeMap c` that
recentres the output end.

This file proves the support property of these coefficients, for solutions `u_i` with parameters
`c_i` in a compact set `C ⊆ [0, 1]`, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* Solutions of bounded energy represent only finitely many glued cap classes
  (`finite_range_pantsGlue_comp_exchangeMap_of_floer`).
* When the symplectic form is closed, only finitely many classes of area less than `L` are
  represented, for every `L` (`finite_setOf_pantsGlue_comp_exchangeMap_vsub_area_lt_of_floer`). So
  a coefficient function that vanishes on the classes without a solution has finite support below
  every area level.

The finiteness is over the whole family and not only for each parameter: as `c` varies over `C`,
which is uncountable in general, the solutions of bounded area still represent finitely many
classes. The period group is not assumed to be discrete; the areas of the spherical classes may be
dense in `ℝ`.

As for a single pair of pants, the proof uses the integrals of all closed two-forms on `M`. The
energy cutoff of the family
(`integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add`) bounds the
energy of a solution of area less than `L` uniformly in the parameter. The energy of `u` bounds the
integrals of every closed two-form over the truncations of `u ∘ Φ_c`, also uniformly in the
parameter (`IsNondegenerate.exists_forall_norm_setIntegral_comp_exchangeMap_le_of_floer`), and maps
with bounded integrals of all closed two-forms represent finitely many cap classes
(`TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le`).

The solutions are assumed to converge along their ends in `C¹`, in charts which may depend on the
solution; for nondegenerate asymptotic orbits this is a consequence of finite energy.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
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

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {C : Set ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {c : ι → ℝ} {u : ι → ℝ × ℝ → M} {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **Members of the input-exchange family of bounded energy represent finitely many cap classes.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be `C³` Hamiltonians of
period one with isolated one-periodic orbits, and `K_c` the members of their input-exchange family.
Let `C ⊆ [0, 1]` be a compact set of parameters, and `J_c(z, x)`, for `c ∈ C`, structures tamed by
`ω` and `C²` in `(c, z)` over `C × S` and in the charts of `M`, which beyond the height `T₀` are
structures `J_q(t)` independent of `c` on the input ends and on the output end recentred at `c`. Let
`u_i` be smooth solutions of the Floer equation `(du - X_{K_{c_i}})^{0,1} = 0` for `J_{c_i}` on `S`,
with `c_i ∈ C` and energy at most `E₀`, whose input ends and whose output ends recentred at `c_i`
converge to contractible loops `γ₀`, `γ₁` and `γ`, in `C¹` through charts of `M`. Then for all cap
classes `κ₀` of `γ₀` and `κ₁` of `γ₁` only finitely many cap classes of `γ` are of the form
`κ₀ ⊔_{u_i} κ₁`, glued along `u_i ∘ Φ_{c_i}`.

The homomorphisms `a` and `ch` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in
particular the periods of `a` may be dense, and `ω` need not be closed. -/
theorem finite_range_pantsGlue_comp_exchangeMap_of_floer (hω : ω.IsNondegenerate)
    (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J c z x))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s → J c (positiveEndChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s →
      J c (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x)
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hc : ∀ i, c i ∈ C)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c i) z (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c i) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c i) (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u i) z).toLinearMap)
    {E₀ : ℝ} (hE : ∀ i, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H (c i) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H (c i) (Complex.equivRealProdCLM.symm z) x Complex.I)
      (u i) z) ≤ ENNReal.ofReal E₀)
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (fun z ↦ u i (endChart .inf z + (c i, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ i, ∀ q : Puncture, q ≠ .inf →
      ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart q (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart q (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend' : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .inf (-s, t) + (c i, 0)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .inf (-s, t) + (c i, 0))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart .inf (-z.1, z.2) + (c i, 0)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) :
    (range fun i ↦ SphericalCapClass.pantsGlue
      (pairOfPantsHom (continuousOn_comp_exchangeMap
            ((abs_of_nonneg (hC₀₁ (hc i)).1).trans_le (hC₀₁ (hc i)).2) (hu i).continuousOn)
        (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ i t))
        (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ i t))
        (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ i t)))
      (SphericalCapClass.transport (pairOfPantsSeam (continuousOn_comp_exchangeMap
            ((abs_of_nonneg (hC₀₁ (hc i)).1).trans_le (hC₀₁ (hc i)).2) (hu i).continuousOn)
        (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ i t))
        (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ i t))) κ₀)
      (SphericalCapClass.transport (pairOfPantsSeam (continuousOn_comp_exchangeMap
            ((abs_of_nonneg (hC₀₁ (hc i)).1).trans_le (hC₀₁ (hc i)).2) (hu i).continuousOn)
        (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ i t))
        (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ i t))) κ₁)).Finite := by
  have habs (i : ι) : |c i| ≤ 1 := (abs_of_nonneg (hC₀₁ (hc i)).1).trans_le (hC₀₁ (hc i)).2
  -- Every closed two-form has bounded integrals over the recentred solutions.
  choose B hB using fun φ : closedForms I M 2 ↦
    hω.exists_forall_norm_setIntegral_comp_exchangeMap_le_of_floer
      (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) hC hC₀₁ hH hHs hJ
      hJt hJe hJe' hiso E₀
  have hu' (i : ι) := contMDiffOn_comp_exchangeMap (habs i) (hu i)
  refine SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le hu' _ _ _
    (fun i q hq ↦ ?_) (fun i ↦ ?_) hc₀ hc₁ h B
    (fun φ i ↦ .of_forall (hB φ (c i) (hc i) ((hu i).of_le (by simp)) (hfloer i) (hE i))) κ₀ κ₁
  -- The recentred solutions converge in `C¹` along the ends of `S`.
  · obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend i q hq
    exact ⟨_, .of_partialDiffeomorph
      (contMDiffOn_comp_endChart_of_ne_inf ((hu' i).of_le (by simp)) hq)
      hξ hp ht (eventually_forall_comp_exchangeMap_endChart_mem hq hs)
      fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le hq Φ (hv ε hε)⟩
  · obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend' i
    exact ⟨_, .of_partialDiffeomorph
      (contMDiffOn_comp_endChart_inf_comp_neg ((hu' i).of_le (by simp)))
      hξ hp ht (eventually_forall_comp_exchangeMap_endChart_inf_mem hs)
      fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_inf_le Φ (hv ε hε)⟩

/-- **Finitely many classes of the input-exchange family below every area level.** Let `ω` be a
closed nondegenerate two-form on a closed manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)` which
is the integral of `ω` on spherical classes at the base points of `γ₀`, `γ₁` and `γ`. Let `H_q`,
`C ⊆ [0, 1]` and `J_c` be as in `finite_range_pantsGlue_comp_exchangeMap_of_floer`, and `u_i` smooth
solutions of the Floer equations of `K_{c_i}` and `J_{c_i}`, `c_i ∈ C`, with integrable area
densities, whose input ends and whose output ends recentred at `c_i` converge to the contractible
loops `γ₀`, `γ₁` and `γ` in `C¹` through charts of `M`. Let `κ₀`, `κ₁` and `κ` be cap classes of the
three loops. Then for every `L` only finitely many classes `A` of area less than `L` in the
spherical period group are represented by a solution, that is, of the form
`A = (κ₀ ⊔_{u_i} κ₁) -ᵥ κ`, glued along `u_i ∘ Φ_{c_i}`.

The set is finite over all parameters in `C` together. No bound on the energy is assumed, and the
areas of the spherical classes may be dense in `ℝ`. For coefficients `n(A)` that count the pairs
`(c, u)` in the class `A` this says that only finitely many `A` of area less than `L` have
`n(A) ≠ 0`. -/
theorem finite_setOf_pantsGlue_comp_exchangeMap_vsub_area_lt_of_floer
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J c z x))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s → J c (positiveEndChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s →
      J c (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x)
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hc : ∀ i, c i ∈ C)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c i) z (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c i) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c i) (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u i) z).toLinearMap)
    (hA : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      thricePuncturedSphereReal)
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (fun z ↦ u i (endChart .inf z + (c i, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ i, ∀ q : Puncture, q ≠ .inf →
      ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart q (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart q (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend' : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .inf (-s, t) + (c i, 0)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .inf (-s, t) + (c i, 0))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart .inf (-z.1, z.2) + (c i, 0)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) (L : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (continuousOn_comp_exchangeMap
              ((abs_of_nonneg (hC₀₁ (hc i)).1).trans_le (hC₀₁ (hc i)).2) (hu i).continuousOn)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ i t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ i t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ i t)))
        (SphericalCapClass.transport (pairOfPantsSeam (continuousOn_comp_exchangeMap
              ((abs_of_nonneg (hC₀₁ (hc i)).1).trans_le (hC₀₁ (hc i)).2) (hu i).continuousOn)
          (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ i t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ i t))) κ₀)
        (SphericalCapClass.transport (pairOfPantsSeam (continuousOn_comp_exchangeMap
              ((abs_of_nonneg (hC₀₁ (hc i)).1).trans_le (hC₀₁ (hc i)).2) (hu i).continuousOn)
          (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ i t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ i t))) κ₁) -ᵥ κ = A) ∧
      PeriodGroup.area _ _ A < L}.Finite := by
  have hHs₁ (q : Puncture) := (hHs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  -- The Hamiltonians are bounded, being periodic in time on a compact manifold.
  choose B hB using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero
    (hHs q).continuous
  -- It suffices that every set of solutions of area less than `L` glues to finitely many classes.
  have key {f : ι → SphericalCapClass a ch γ}
      (hf : ∀ N : Set ι, (∀ i ∈ N, PeriodGroup.area _ _ (f i -ᵥ κ) < L) →
        (range fun i : N ↦ f i).Finite) :
      {A | (∃ i, f i -ᵥ κ = A) ∧ PeriodGroup.area _ _ A < L}.Finite := by
    refine ((hf {i | PeriodGroup.area _ _ (f i -ᵥ κ) < L} fun _ hi ↦ hi).image (· -ᵥ κ)).subset ?_
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
  -- This holds as their energy is at most a constant.
  refine key fun N hN ↦ ?_
  refine hω.finite_range_pantsGlue_comp_exchangeMap_of_floer (V := V) (c := fun i : N ↦ c i)
    (u := fun i : N ↦ u i) hC hC₀₁ hH hHs hJ hJt hJe hJe' hiso (fun i ↦ hc i) (fun i ↦ hu i)
    (fun i ↦ hfloer i) (E₀ := SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
      SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
      SphericalCapClass.action hσ hdσ ha (H .inf) h κ + L + ∑ q, B q) (fun i ↦ ?_)
    (fun i ↦ hγ₀ i) (fun i ↦ hγ₁ i) (fun i ↦ hγ i) (fun i ↦ hend i) (fun i ↦ hend' i) hc₀ hc₁ h
    κ₀ κ₁
  obtain ⟨i, hiN⟩ := i
  have hi := hN i hiN
  have hci := hC₀₁ (hc i)
  have hJi (z) (hz : z ∈ thricePuncturedSphereReal) := hJt (c i) (hc i) z hz (u i z)
  obtain ⟨Φ₀, ξ₀, hξ₀, hp₀, ht₀, hs₀, hv₀⟩ := hend i .zero (by decide)
  obtain ⟨Φ₁, ξ₁, hξ₁, hp₁, ht₁, hs₁, hv₁⟩ := hend i .one (by decide)
  obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend' i
  have hui := contMDiffOn_comp_exchangeMap ((abs_of_nonneg hci.1).trans_le hci.2) (hu i)
  have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop hui (q := .zero) (by decide)
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ i t))
    (exists_isSmoothBasedCap_iff.1 hc₀).1
  have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hui (q := .one) (by decide)
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ i t))
    (exists_isSmoothBasedCap_iff.1 hc₁).1
  have hint := hω.integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto hH hHs₁ hci.1
    hci.2 ((hu i).of_le (by simp)) (hA i) (hγ₀ i) (hγ₁ i) (hγ i) hJi (hfloer i)
  have hle :=
    hω.integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add hH hHs₁
      hci.1 hci.2 hB (hu i) (hA i) (hγ₀ i) (hγ₁ i) (hγ i) hξ₀ hp₀ ht₀ hs₀ hv₀ hξ₁ hp₁ ht₁ hs₁ hv₁
      hξ hp ht hs hv ha₀ ha₁ ha hc₀ hc₁ (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ h
      κ₀ κ₁ κ hJi (hfloer i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff'
    isOpen_thricePuncturedSphereReal.measurableSet).2 (.of_forall fun z hz ↦
      floerEnergyDensity_nonneg hω (hJi z hz) (hfloer i z hz)))]
  exact ENNReal.ofReal_le_ofReal (hle.trans (by gcongr))

end TauCeti.SmoothTwoForm.IsNondegenerate
