/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Data.Set.Finite.Range
import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.FormIntegral
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Finitely many classes of the associativity family below every area level

The two products `(x₁ x₂) x₃` and `x₁ (x₂ x₃)` are compared through the family
`K_{L,τ} = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` of Floer data on spheres with
three moving input ends, for a neck length `L > 4` and `τ ∈ ℝ`. The coefficients of the
associativity homotopy count pairs `(τ, u)` of a parameter and a solution `u` of the Floer equation
of `K_{L,τ}` by the class `A = (κ₁ ⊔ κ₂ ⊔ κ₃) -ᵥ κ` of `u` relative to cap classes `κ₁`, `κ₂`, `κ₃`
of the input loops and `κ` of the output loop, an element of the spherical period group. Here
`κ₁ ⊔ κ₂ ⊔ κ₃` is glued along `u` (`TauCeti.Floer.SphericalCapClass.associativityGlue`).

This file proves the support property of these coefficients, for solutions `u_i` with parameters
`(L_i, τ_i)` in a compact set `P`, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* Solutions of bounded energy represent only finitely many glued cap classes
  (`finite_range_associativityGlue_of_floer`).
* When the symplectic form is closed, only finitely many classes of area less than `Λ` are
  represented, for every `Λ` (`finite_setOf_associativityGlue_vsub_area_lt_of_floer`). So a
  coefficient function that vanishes on the classes without a solution has finite support below
  every area level.

For a fixed neck length `L` the data `K_{L,τ}` do not depend on `τ` for `τ ≤ -1` and for `τ ≥ 2`,
where they are the plumbed data of the two products, so `P = {L} × [-1, 2]` covers the whole family.
The finiteness is over all parameters in `P` together and not only for each of them. The period
group is not assumed to be discrete; the areas of the spherical classes may be dense in `ℝ`.

The energy bound of the family at cap classes
(`abs_integral_floerEnergyDensity_associativityPerturbation_sub_action_le`) bounds the energy of a
solution of area less than `Λ` uniformly in the parameters. The energy of `u` bounds the integrals
of every closed two-form over the truncations of the sphere, also uniformly
(`exists_forall_norm_setIntegral_associativityPerturbation_le_of_floer`), and maps with bounded
integrals of all closed two-forms represent finitely many cap classes
(`TauCeti.Floer.SphericalCapClass.finite_range_associativityGlue_of_forall_norm_setIntegral_le`).

The loops of the solutions along the ends are assumed to converge in `C¹`; for nondegenerate
asymptotic orbits this is a consequence of finite energy.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy) and Section 12.4 (the
  pair-of-pants product).
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ} {P : Set (ℝ × ℝ)}
  {J : ℝ × ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L τ : ι → ℝ} {u : ι → ℝ × ℝ → M} {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂}
  {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- **Members of the associativity family of bounded energy represent finitely many cap classes.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H j` and `Hout` be `C³`
Hamiltonians of period one with isolated one-periodic orbits, and `G` and `G'` be `C¹` Hamiltonians
of period one, with associativity family `K_{L,τ}`. Let `P` be a compact set of parameters `(L, τ)`
with `L > 4`, and `J_{L,τ}(z, x)`, for `(L, τ) ∈ P`, structures tamed by `ω` and continuous in
`(L, τ, z, x)` in the charts of `M`, which beyond the height `T₀` of the ends are structures
`Jin j t` and `Jout t`, `C²` in the charts of `M` and independent of `(L, τ)`. Let `u_i` be smooth
solutions of the Floer equation `(du - X_{K_{L_i,τ_i}})^{0,1} = 0` for `J_{L_i,τ_i}`, with
`(L_i, τ_i) ∈ P` and energy at most `E₀`, whose input ends converge to contractible loops `γ₁`,
`γ₂`, `γ₃` and whose output ends converge to a contractible loop `γ`, in `C¹`. Then for all cap
classes `κ₁`, `κ₂`, `κ₃` of `γ₁`, `γ₂`, `γ₃` only finitely many cap classes of `γ` are glued from
them along the `u_i`.

The homomorphisms `a` and `ch` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in
particular the periods of `a` may be dense, and `ω` need not be closed. -/
theorem finite_range_associativityGlue_of_floer (hω : ω.IsNondegenerate)
    (hH : ∀ j, Periodic (H j) 1) (hHs : ∀ j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H j)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout))
    (hG : Periodic G 1) (hGs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry G')) (hP : IsCompact P)
    (hPL : ∀ p ∈ P, 4 < p.1)
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ({q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ P ∧ q.2 ∈
        movingEndsDomain (associativityCenter (Real.exp (-(2 * π * q.1.1)) / 4) q.1.2)} ×ˢ
          (extChartAt I α).target))
    (hJt : ∀ p ∈ P,
      ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2),
        ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJin : ∀ j α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jin j z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJine : ∀ p ∈ P, ∀ j s t x, T₀ ≤ s →
      J p (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2 j +
        associativityScale (Real.exp (-(2 * π * p.1)) / 4) p.2 j * zero.cylindricalEndLift z)
          (s, t)) x = Jin j t x)
    (hJoute : ∀ p ∈ P, ∀ s t x, T₀ ≤ s → J p (endChart inf (-s, t)) x = Jout t x)
    (hiso : ∀ j, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H j t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H j t)) 1,
        x' 0 = p → x' = x)
    (hisoout : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
        x' 0 = p → x' = x)
    (hp : ∀ i, (L i, τ i) ∈ P)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i))))
    (hfloer : ∀ i,
      ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L i, τ i) z (u i z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L i) (τ i)
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L i) (τ i)
              (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    {E₀ : ℝ}
    (hE : ∀ i, ∫⁻ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i)),
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' (L i) (τ i)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' (L i) (τ i)
          (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z) ≤ ENNReal.ofReal E₀)
    (hγ₁ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 0 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 1 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 2 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hin : ∀ i j, ∃ g, HasLoopLimit I (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) j +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) j * zero.cylindricalEndLift w)) g)
    (hout : ∀ i, ∃ g, HasLoopLimit I (fun z ↦ u i (endChart inf (-z.1, z.2))) g)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (hc : ∃ v, IsSmoothBasedCap I γ v)
    (κ₁ : SphericalCapClass a ch γ₁) (κ₂ : SphericalCapClass a ch γ₂)
    (κ₃ : SphericalCapClass a ch γ₃) :
    (range fun i ↦ SphericalCapClass.associativityGlue (hPL _ (hp i)) (hu i).continuousOn (hγ₁ i)
      (hγ₂ i) (hγ₃ i) (hγ i) κ₁ κ₂ κ₃).Finite := by
  -- Every closed two-form has bounded integrals over the solutions, uniformly in the member.
  choose C hC using fun φ : closedForms I M 2 ↦
    hω.exists_forall_norm_setIntegral_associativityPerturbation_le_of_floer
      (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) hH hHs hHout
      hHouts hG hGs hG' hG's hP hPL hJc hJt hJin hJout hJine hJoute hiso hisoout E₀
  exact SphericalCapClass.finite_range_associativityGlue_of_forall_norm_setIntegral_le
    (fun i ↦ hPL _ (hp i)) hu hγ₁ hγ₂ hγ₃ hγ hin hout hc₁ hc₂ hc₃ hc C
    (fun φ i ↦ (Eventually.of_forall
      (hC φ (L i) (τ i) (hp i) ((hu i).of_le (by simp)) (hfloer i) (hE i))).frequently) κ₁ κ₂ κ₃

/-- **Finitely many classes of the associativity family below every area level.** Let `ω` be a
closed nondegenerate two-form on a closed manifold `M`, and let the Hamiltonians, the compact set
`P` of parameters and the structures `J_{L,τ}` be as in `finite_range_associativityGlue_of_floer`.
Let `u_i` be smooth solutions of the Floer equation `(du - X_{K_{L_i,τ_i}})^{0,1} = 0` for
`J_{L_i,τ_i}`, with `(L_i, τ_i) ∈ P` and integrable area densities, whose loops along the ends
converge in `C¹` to contractible loops `γ₁`, `γ₂`, `γ₃` at the inputs and `γ` at the output. Let `a`
be a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes, and let `κ₁`,
`κ₂`, `κ₃` and `κ` be cap classes of the four loops. Then for every `Λ` only finitely many classes
`A` of area less than `Λ` in the spherical period group are represented by a solution, that is, of
the form `A = (κ₁ ⊔ κ₂ ⊔ κ₃) -ᵥ κ`, glued along `u_i`.

The set is finite over all parameters in `P` together. No bound on the energy is assumed, and the
areas of the spherical classes may be dense in `ℝ`. For coefficients `n(A)` that count the pairs
`(τ, u)` in the class `A` this says that only finitely many `A` of area less than `Λ` have
`n(A) ≠ 0`. -/
theorem finite_setOf_associativityGlue_vsub_area_lt_of_floer {hσ : IsSmoothForm I 1 ω.val}
    {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hH : ∀ j, Periodic (H j) 1) (hHs : ∀ j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H j)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout))
    (hG : Periodic G 1) (hGs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry G')) (hP : IsCompact P)
    (hPL : ∀ p ∈ P, 4 < p.1)
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ({q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ P ∧ q.2 ∈
        movingEndsDomain (associativityCenter (Real.exp (-(2 * π * q.1.1)) / 4) q.1.2)} ×ˢ
          (extChartAt I α).target))
    (hJt : ∀ p ∈ P,
      ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2),
        ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJin : ∀ j α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jin j z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJine : ∀ p ∈ P, ∀ j s t x, T₀ ≤ s →
      J p (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * p.1)) / 4) p.2 j +
        associativityScale (Real.exp (-(2 * π * p.1)) / 4) p.2 j * zero.cylindricalEndLift z)
          (s, t)) x = Jin j t x)
    (hJoute : ∀ p ∈ P, ∀ s t x, T₀ ≤ s → J p (endChart inf (-s, t)) x = Jout t x)
    (hiso : ∀ j, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H j t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H j t)) 1,
        x' 0 = p → x' = x)
    (hisoout : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
        x' 0 = p → x' = x)
    (hp : ∀ i, (L i, τ i) ∈ P)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i))))
    (hfloer : ∀ i,
      ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L i, τ i) z (u i z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L i) (τ i)
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L i) (τ i)
              (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    (hA : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i))))
    (hγ₁ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 0 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 1 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) 2 +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hin : ∀ i j, ∃ g, HasLoopLimit I (u i ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L i)) / 4) (τ i) j +
        associativityScale (Real.exp (-(2 * π * L i)) / 4) (τ i) j * zero.cylindricalEndLift w)) g)
    (hout : ∀ i, ∃ g, HasLoopLimit I (fun z ↦ u i (endChart inf (-z.1, z.2))) g)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (hc : ∃ v, IsSmoothBasedCap I γ v)
    (κ₁ : SphericalCapClass a ch γ₁) (κ₂ : SphericalCapClass a ch γ₂)
    (κ₃ : SphericalCapClass a ch γ₃) (κ : SphericalCapClass a ch γ) (Λ : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ i, SphericalCapClass.associativityGlue (hPL _ (hp i))
      (hu i).continuousOn (hγ₁ i) (hγ₂ i) (hγ₃ i) (hγ i) κ₁ κ₂ κ₃ -ᵥ κ = A) ∧
        PeriodGroup.area _ _ A < Λ}.Finite := by
  have hHs₁ (j : Fin 3) := (hHs j).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hHouts₁ := hHouts.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  -- The Hamiltonians are bounded, being periodic in time on a compact manifold.
  choose B hB using fun j ↦ (hH j).exists_bound_of_continuous_uncurry one_ne_zero (hHs j).continuous
  obtain ⟨Bout, hBout⟩ := hHout.exists_bound_of_continuous_uncurry one_ne_zero hHouts.continuous
  obtain ⟨BG, hBG⟩ := hG.exists_bound_of_continuous_uncurry one_ne_zero hGs.continuous
  obtain ⟨BG', hBG'⟩ := hG'.exists_bound_of_continuous_uncurry one_ne_zero hG's.continuous
  -- It suffices that the solutions of area less than `Λ` glue to finitely many classes, which holds
  -- as their energy is at most a constant, whatever the member.
  refine Set.Finite.setOf_exists_eq_and (F := (· -ᵥ κ)) ?_
  refine hω.finite_range_associativityGlue_of_floer (L := fun i : {i : ι // _} ↦ L i.val)
    (τ := fun i ↦ τ i.val) (u := fun i ↦ u i.val) hH hHs hHout hHouts hG hGs hG' hG's hP hPL hJc
    hJt hJin hJout hJine hJoute hiso hisoout (fun i ↦ hp i.val) (fun i ↦ hu i.val)
    (fun i ↦ hfloer i.val)
    (E₀ := SphericalCapClass.action hσ hdσ (ha y₁) (H 0) hc₁ κ₁ +
      SphericalCapClass.action hσ hdσ (ha y₂) (H 1) hc₂ κ₂ +
      SphericalCapClass.action hσ hdσ (ha y₃) (H 2) hc₃ κ₃ -
      SphericalCapClass.action hσ hdσ (ha y) Hout hc κ + Λ +
      (∑ j, B j + Bout + 2 * (BG + BG')))
    (fun i ↦ ?_) (fun i ↦ hγ₁ i.val) (fun i ↦ hγ₂ i.val) (fun i ↦ hγ₃ i.val) (fun i ↦ hγ i.val)
    (fun i ↦ hin i.val) (fun i ↦ hout i.val) hc₁ hc₂ hc₃ hc κ₁ κ₂ κ₃
  obtain ⟨i, hi⟩ := i
  have hL := hPL _ (hp i)
  obtain ⟨g₁, hg₁⟩ := hin i 0
  obtain ⟨g₂, hg₂⟩ := hin i 1
  obtain ⟨g₃, hg₃⟩ := hin i 2
  obtain ⟨g, hg⟩ := hout i
  have hint := hω.integrableOn_floerEnergyDensity_associativityPerturbation_of_isComplexLinearMap hH
    hHs₁ hHout hHouts₁ hG hGs hG' hG's hL (τ i) hB hBout hBG hBG' ((hu i).of_le (by simp))
    (by simpa only [eval₂_mfderiv_stdComplexLine] using hA i) (fun z hz ↦ hJt _ (hp i) z hz _)
    (hfloer i)
  have hle := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_action_le
    hH hHs₁ hHout hHouts₁ hG hGs hG' hG's hL hB hBout hBG hBG' (hu i) hint (hA i) (hγ₁ i) (hγ₂ i)
    (hγ₃ i) (hγ i) hg₁ hg₂ hg₃ hg ha hc₁ hc₂ hc₃ hc κ₁ κ₂ κ₃ κ)).2
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff'
    (isOpen_movingEndsDomain _).measurableSet).2 (.of_forall fun z hz ↦
      floerEnergyDensity_nonneg hω (hJt _ (hp i) z hz _) (hfloer i z hz)))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end TauCeti.SmoothTwoForm.IsNondegenerate
