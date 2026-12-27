/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation.CapClass
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants.Finite
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation.FormIntegral
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Finitely many classes of the pair-of-pants continuation family below every area level

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts pairs `(L, u)` of neck positions `L ∈ ℝ³` and a solution `u` on the
pair of pants `S = ℂ ∖ {0, 1}` of the Floer equation of the perturbation
`K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`,
with continuation necks at the positions `L_q` from the inner data `G`, `J₁` to the outer data `H`,
`J₂`. The solutions are counted by the class `A = (κ₀ ⊔_u κ₁) -ᵥ κ` of `u` relative to cap classes
`κ₀`, `κ₁`, `κ` of its asymptotic loops, an element of the spherical period group.

This file proves the support property of these coefficients, for solutions `u_i` with arbitrary neck
positions `L_i`, in the namespace `TauCeti.SmoothTwoForm.Compatible`.

* Solutions of bounded energy represent only finitely many glued cap classes
  (`finite_range_pantsGlue_of_floer_pantsContinuation`).
* When the symplectic form is closed, only finitely many classes of area less than `Λ` are
  represented, for every `Λ` (`finite_setOf_pantsGlue_vsub_area_lt_of_floer_pantsContinuation`). So
  a coefficient function that vanishes on the classes without a solution has finite support below
  every area level.

The finiteness is over all neck positions together, and these are not confined to a compact set. So
it holds for the family over a half-line of neck positions `L → ∞`, whose broken end is the
composition of the continuation maps with the product of the inner data. The period group is not
assumed to be discrete; the areas of the spherical classes may be dense in `ℝ`.

As for a single pair of pants, the proof uses the integrals of all closed two-forms on `M`. The
energy cutoff of the family
(`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le_action_add`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`) bounds the energy of a solution of area less than
`Λ` uniformly in the neck positions. The energy of `u` bounds the integrals of every closed two-form
over the truncations of `u`, also uniformly in the neck positions
(`exists_forall_norm_setIntegral_truncation_le_of_floer_pantsContinuation`), and maps with bounded
integrals of all closed two-forms represent finitely many cap classes
(`TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le`).

The solutions are assumed to converge along their ends in `C¹`, in charts which may depend on the
solution; for nondegenerate asymptotic orbits this is a consequence of finite energy.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy) and Section 12.4 (the
  pair-of-pants product).
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup Bundle
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {G H : Puncture → ℝ → M → ℝ}
  {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {hJ₁ : ∀ q t, ω.Tames (J₁ q t)} {hJ₂ : ∀ q t, ω.Tames (J₂ q t)}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L : ι → Puncture → ℝ} {u : ι → ℝ × ℝ → M} {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}
  {γ : Path y y}

/-- **Members of the pair-of-pants continuation family of bounded energy represent finitely many cap
classes.** Let `ω` be a two-form on a closed manifold `M` compatible with a smooth almost complex
structure `J₀`, let `G_q` and `H_q` be `C³` Hamiltonians of period one with isolated one-periodic
orbits, and `J₁ q t`, `J₂ q t` structures tamed by `ω`, of period one and jointly `C²` on `ℝ × M`.
Let `u_i` be smooth solutions on `S` of the Floer equation `(du - X_{K_{L_i}})^{0,1} = 0` of the
continuation family at neck positions `L_i`, for the structures `J_{L_i}` of the family, of energy
at most `E₀`, whose ends converge to contractible loops `γ₀`, `γ₁` and `γ`, in `C¹` through charts
of `M`. Then for all cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁` only finitely many cap classes of `γ`
are of the form `κ₀ ⊔_{u_i} κ₁`.

The neck positions are arbitrary real numbers. The homomorphisms `a` and `c` on `H₂(M; ℤ)` that
define the cap classes are arbitrary; in particular the periods of `a` may be dense, and `ω` need
not be closed. -/
theorem finite_range_pantsGlue_of_floer_pantsContinuation (h₀ : ω.Compatible J₀)
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hisoG : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G q t)) 1,
        x' 0 = p → x' = x)
    (hisoH : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L i)
          ⟨Complex.equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L i)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L i)
            (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    {E₀ : ℝ} (hE : ∀ i, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L i)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L i)
        (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z) ≤ ENNReal.ofReal E₀)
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
        (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁)).Finite := by
  -- Every closed two-form has bounded integrals over the solutions.
  choose C hC using fun φ : closedForms I M 2 ↦
    h₀.exists_forall_norm_setIntegral_truncation_le_of_floer_pantsContinuation (hJ₁ := hJ₁)
      (hJ₂ := hJ₂) (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) hJ₁p
      hJ₂p hJ₁s hJ₂s hG hH hGs hHs hisoG hisoH E₀
  exact SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le hu hγ₀ hγ₁ hγ hend
    hc₀ hc₁ h C (fun φ i ↦ hC φ ((hu i).of_le (by simp)) (hfloer i) (hE i)) κ₀ κ₁

omit [ChartedSpace HM M] [T2Space M] in
/-- Continuous Hamiltonians `G_q` and `H_q` of period one on a compact space are bounded by common
constants `B_q`, and their differences by constants `D_q`. -/
private theorem exists_forall_norm_le_and_forall_abs_sub_le (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGc : ∀ q, Continuous (uncurry (G q)))
    (hHc : ∀ q, Continuous (uncurry (H q))) :
    ∃ B D : Puncture → ℝ, (∀ q t x, ‖G q t x‖ ≤ B q) ∧ (∀ q t x, ‖H q t x‖ ≤ B q) ∧
      ∀ q t x, |H q t x - G q t x| ≤ D q := by
  choose B₁ hB₁ using fun q ↦ (hG q).exists_bound_of_continuous_uncurry one_ne_zero (hGc q)
  choose B₂ hB₂ using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero (hHc q)
  exact ⟨fun q ↦ max (B₁ q) (B₂ q), fun q ↦ B₂ q + B₁ q,
    fun q t x ↦ (hB₁ q t x).trans (le_max_left _ _),
    fun q t x ↦ (hB₂ q t x).trans (le_max_right _ _),
    fun q t x ↦ (abs_sub _ _).trans (add_le_add (hB₂ q t x) (hB₁ q t x))⟩

/-- **Finitely many classes of the pair-of-pants continuation family below every area level.** Let
`ω` be a closed two-form on a closed manifold `M` compatible with a smooth almost complex structure
`J₀`, and `a` a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes at the
base points of `γ₀`, `γ₁` and `γ`. Let `G_q`, `H_q`, `J₁ q t` and `J₂ q t` be as in
`finite_range_pantsGlue_of_floer_pantsContinuation`, and `u_i` smooth solutions on `S` of the Floer
equations of `K_{L_i}` and `J_{L_i}` with integrable area densities, whose ends converge to the
contractible loops `γ₀`, `γ₁` and `γ` in `C¹` through charts of `M`. Let `κ₀`, `κ₁` and `κ` be cap
classes of the three loops. Then for every `Λ` only finitely many classes `A` of area less than `Λ`
in the spherical period group are represented by a solution, that is, of the form
`A = (κ₀ ⊔_{u_i} κ₁) -ᵥ κ`.

The set is finite over all neck positions together, which are arbitrary real numbers. No bound on
the energy is assumed, and the areas of the spherical classes may be dense in `ℝ`. For coefficients
`n(A)` that count the pairs `(L, u)` in the class `A` this says that only finitely many `A` of area
less than `Λ` have `n(A) ≠ 0`. -/
theorem finite_setOf_pantsGlue_vsub_area_lt_of_floer_pantsContinuation
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (h₀ : ω.Compatible J₀)
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hisoG : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G q t)) 1,
        x' 0 = p → x' = x)
    (hisoH : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L i)
          ⟨Complex.equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L i)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L i)
            (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    (hA : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      thricePuncturedSphereReal)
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
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) (Λ : ℝ) :
    {A : SphericalPeriodGroup a c | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁) -ᵥ κ = A) ∧
      PeriodGroup.area _ _ A < Λ}.Finite := by
  have hω := h₀.isNondegenerate
  have hGs₁ (q : Puncture) := (hGs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hHs₁ (q : Puncture) := (hHs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  obtain ⟨B, D, hB₁, hB₂, hD⟩ := exists_forall_norm_le_and_forall_abs_sub_le hG hH
    (fun q ↦ (hGs q).continuous) fun q ↦ (hHs q).continuous
  set f : ι → SphericalCapClass a c γ := fun i ↦ SphericalCapClass.pantsGlue
    (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
    (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn _ (hγ₀ i) (hγ i)) κ₀)
    (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn _ (hγ₁ i) (hγ i)) κ₁)
  -- The solutions of area less than `Λ` have energy at most a constant.
  refine ((h₀.finite_range_pantsGlue_of_floer_pantsContinuation (V := V)
    (u := fun i : {i // PeriodGroup.area _ _ (f i -ᵥ κ) < Λ} ↦ u i) hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs
    hHs hisoG hisoH (fun i ↦ hu i) (fun i ↦ hfloer i)
    (E₀ := SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
      SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
      SphericalCapClass.action hσ hdσ ha (H .inf) h κ + Λ + ∑ q, (B q + D q)) (fun ⟨i, hi⟩ ↦ ?_)
    (fun i ↦ hγ₀ i) (fun i ↦ hγ₁ i) (fun i ↦ hγ i) (fun i ↦ hend i) hc₀ hc₁ h κ₀ κ₁).image
    (· -ᵥ κ)).subset (by rintro _ ⟨⟨i, rfl⟩, hi⟩; exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩)
  obtain ⟨J, hJ, -, hJt, -⟩ := h₀.exists_eq_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂
    hJ₁p hJ₂p hJ₁s hJ₂s (L i)
  have hJi (z) (hz : z ∈ thricePuncturedSphereReal) := hω.tames_iff.1 (hJt z hz) (u i z)
  have hfl (z) (hz : z ∈ thricePuncturedSphereReal) := hJ z hz ▸ hfloer i z hz
  obtain ⟨Φ₀, ξ₀, hξ₀, hp₀, ht₀, hs₀, hv₀⟩ := hend i .zero
  obtain ⟨Φ₁, ξ₁, hξ₁, hp₁, ht₁, hs₁, hv₁⟩ := hend i .one
  obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend i .inf
  simp only [Puncture.endSign_zero, Puncture.endSign_one, Puncture.endSign_inf, one_mul,
    neg_one_mul, Prod.mk.eta] at hs₀ hv₀ hs₁ hv₁ hs hv
  have hcap₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop (hu i) (q := .zero) (by decide)
    (hγ₀ i) (exists_isSmoothBasedCap_iff.1 hc₀).1
  have hcap₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop (hu i) (q := .one) (by decide)
    (hγ₁ i) (exists_isSmoothBasedCap_iff.1 hc₁).1
  have hint := hω.integrableOn_floerEnergyDensity_of_isComplexLinearMap
    (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs₁ hHs₁ (L i))
    (fun _ _ x hw ↦ pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw x) hH
    ((hu i).of_le (by simp)) (by simpa only [eval₂_mfderiv_stdComplexLine ω] using hA i)
    (ω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation hG hH hGs₁ hHs₁ (L i)
      (hu i).continuousOn)
    (tendsto_intervalIntegral_endChart_puncture_rec (hu i).continuousOn
      (fun q ↦ (hHs q).continuous) (hγ₀ i) (hγ₁ i) (hγ i)) hJi hfl
  have hle := hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le_action_add
    hG hH hGs₁ hHs₁ hB₁ hB₂ hD (hu i) (hA i) (hγ₀ i)
    (hγ₁ i) (hγ i) hξ₀ hp₀ ht₀ hs₀ hv₀ hξ₁ hp₁ ht₁ hs₁ hv₁ hξ hp ht hs hv ha₀ ha₁ ha hc₀ hc₁
    (IsSmoothBasedCap.exists_collaredTrans hcap₀ hcap₁) hcap₀ hcap₁ h κ₀ κ₁ κ hJi hfl subset_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff'
    isOpen_thricePuncturedSphereReal.measurableSet).2 (.of_forall fun z hz ↦
      floerEnergyDensity_nonneg hω (hJi z hz) (hfl z hz)))]
  exact ENNReal.ofReal_le_ofReal (hle.trans (by gcongr))

end TauCeti.SmoothTwoForm.Compatible
