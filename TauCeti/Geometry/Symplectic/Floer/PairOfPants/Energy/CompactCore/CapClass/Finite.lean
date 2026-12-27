/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Finite
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Finitely many classes of pairs of pants with core perturbations below every area level

Let `M` be a closed manifold with a closed nondegenerate two-form `ω`, and let `H_q` be `C³`
Hamiltonians on `M` of period one with isolated one-periodic orbits, one for each end `q` of the
pair of pants `S = ℂ ∖ {0, 1}`. Transversality for the pair-of-pants product perturbs the canonical
datum `K = TauCeti.Floer.pairOfPantsPerturbation H` on `S` by Hamiltonian one-forms
`δ_p = δ_{s,p} ds + δ_{t,p} dt` supported in a compact set `D` of the core on which `K` vanishes.
The product counts the solutions of `(du - X_{K + δ_p})^{0,1} = 0` for one regular choice `p` of the
perturbation, by the class `(κ₀ ⊔_u κ₁) -ᵥ κ` of `u` relative to cap classes `κ₀`, `κ₁`, `κ` of its
asymptotic loops. Two choices are compared by counting the pairs `(p, u)` along a path of
perturbations and of almost complex structures with fixed ends, and two paths by a family with two
parameters.

This file proves the support property of all these counts. The solutions `u : S → M` are assumed to
converge along the ends to their asymptotic loops, in `C¹` through charts of `M`, and to have
integrable area density `u^* ω`. For parameters `p` in a compact set `A`, only finitely many classes
of area less than `L` are represented by such solutions for `K + δ_p`, over all `p ∈ A` together,
for every `L`
(`TauCeti.SmoothTwoForm.IsNondegenerate.finite_setOf_pantsGlue_vsub_area_lt_of_floer_pairOfPantsPerturbation_add`).
So, if all the solutions counted satisfy these two assumptions, the generating series of the counts
are Novikov series, also when the areas of the spherical classes are dense in `ℝ`.

This is the theorem on compact families of Floer data with fixed ends,
`TauCeti.SmoothTwoForm.IsNondegenerate.finite_setOf_pantsGlue_vsub_area_lt_of_floer`. Its
hypotheses on the perturbation hold for the data `K + δ_p`: beyond the height `2` of every end they
are the cylindrical data `H_q(t) dt`, whatever `p`; their Hamiltonian vector fields are continuous
in the parameter; and the integrals of their curvature along maps into `M` are bounded uniformly
over the family
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_add_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy), Section 8.1 (Hamiltonian
  perturbations and their curvature) and Section 12.4 (the pair-of-pants product).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V ι P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {δs δt : P → ℝ × ℝ → M → ℝ} {A : Set P} {D U : Set (ℝ × ℝ)} {T₀ : ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {p : ι → P} {u : ι → ℝ × ℝ → M}
  {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **Finitely many classes of pairs of pants with core perturbations below every area level,
uniformly over a compact family.** Let `ω` be a closed nondegenerate two-form on a closed manifold
`M`, and `a` a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes at the
base points of `γ₀`, `γ₁` and `γ`. Let `K` be the pair-of-pants perturbation of `C³` Hamiltonians
`H_q` of period one with isolated one-periodic orbits, and `δ_p = δ_{s,p} ds + δ_{t,p} dt` a jointly
`C¹` family of perturbations, supported for `p` in a compact set `A` in a common compact set `D` of
the core: `D` lies in an open set `U` on which the signed longitudinal coordinate of every end is at
most `1`. Let `J_p(z, x)`, for `p ∈ A`, be structures tamed by `ω` and continuous in `(p, z, x)` in
the charts of `M`, which beyond the height `T₀` of every end `q` are structures `J_q(t)` independent
of `p`, with `J_q(t, x)` of class `C²` in `(t, x)`.

Let `u_i` be smooth solutions on `S` of the Floer equation `(du - X_{K + δ_{p_i}})^{0,1} = 0` for
`J_{p_i}`, with `p_i ∈ A` and integrable area densities, whose ends converge to the contractible
loops `γ₀`, `γ₁` and `γ` in `C¹` through charts of `M`, and let `κ₀`, `κ₁` and `κ` be cap classes of
the three loops. Then for every `L` only finitely many classes of area less than `L` in the
spherical period group are of the form `(κ₀ ⊔_{u_i} κ₁) -ᵥ κ`.

The set is finite over all parameters in `A` together. No bound on the energy is assumed, and the
areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_pantsGlue_vsub_area_lt_of_floer_pairOfPantsPerturbation_add
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJq : ∀ q α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq q z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hpA : ∀ i, p i ∈ A)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p i) z (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 +
            δs (p i) z x)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt (p i) z x) (u i) z).toLinearMap)
    (harea : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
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
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) (L : ℝ) :
    {B : SphericalPeriodGroup a c | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁) -ᵥ κ = B) ∧
      PeriodGroup.area _ _ B < L}.Finite := by
  have hHs₁ (q : Puncture) := (hHs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  -- The Hamiltonians are bounded, so the curvature integrals are bounded uniformly in `p`.
  choose B hB using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero
    (hHs q).continuous
  obtain ⟨C, -, hbound⟩ :=
    hω.exists_abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_add_le hH hHs₁ hB hδs hδt
      hA hD isCompact_univ hU hDU hcore hs ht
  have hι (r : P) : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 1
      (fun q : (ℝ × ℝ) × M ↦ ((r, q.1), q.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  -- The perturbed data `K + δ_p` as one-forms on `ℂ`, and their components.
  set K : P → ℂ → M → ℂ →L[ℝ] ℝ := fun r w x ↦ pairOfPantsPerturbation H w x +
    perturbationOfComponents (δs r) (δt r) w x with hKdef
  have hK1 (r : P) (z : ℝ × ℝ) (x : M) : K r (Complex.equivRealProdCLM.symm z) x 1 =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs r z x := by
    simp [hKdef]
  have hKI (r : P) (z : ℝ × ℝ) (x : M) : K r (Complex.equivRealProdCLM.symm z) x Complex.I =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt r z x := by
    simp [hKdef]
  have hsub (α : M) : (A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target ⊆
      (univ ∩ univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target :=
    prod_mono (fun _ hr ↦ ⟨mem_univ _, mem_univ _, hr.2⟩) subset_rfl
  refine hω.finite_setOf_pantsGlue_vsub_area_lt_of_floer (V := V) (K := K) (H := H)
    (T₀ := max T₀ 2) (C := (∑ q, B q) + C) hA
    (fun r _ w x ↦ contMDiffAt_pairOfPantsPerturbation_add (δs := δs r) (δt := δt r) hH hHs₁
      (hδs.comp (hι r)) (hδt.comp (hι r)) w x)
    (fun α ↦ ?_) (fun α ↦ ?_) hJc hJq hJt
    (fun r hr q w x hw ↦ pairOfPantsPerturbation_add_eq_smul_endAngularForm
      (fun z hz ↦ hcore z (hDU hz) q) (hs r hr) (ht r hr) ((le_max_right _ _).trans hw) x)
    hH hHs (fun r hr q s t x hsT ↦ hJe r hr q s t x ((le_max_left _ _).trans hsT)) hiso hpA hu
    (fun i ↦ ?_) harea (fun i ↦ ?_) hγ₀ hγ₁ hγ hend ha₀ ha₁ ha hc₀ hc₁ h κ₀ κ₁ κ L
  · simp only [hK1]
    exact (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 0) hH
      (by simpa using hHs₁) (by simpa using hδs) univ 1 α).continuousOn.mono (hsub α)
  · simp only [hKI]
    exact (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 0) hH
      (by simpa using hHs₁) (by simpa using hδt) univ Complex.I α).continuousOn.mono (hsub α)
  · simpa only [hK1, hKI] using hfloer i
  · simpa only [hK1, hKI] using neg_le_of_abs_le (hbound _ (hpA i) (u i) fun _ _ ↦ mem_univ _)

end TauCeti.SmoothTwoForm.IsNondegenerate
