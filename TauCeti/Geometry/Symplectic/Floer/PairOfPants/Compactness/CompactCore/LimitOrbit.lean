/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed

/-!
# The limit of pairs of pants with core perturbations breaks off an orbit at each end

Transversality for the pair-of-pants product perturbs the canonical datum
`K = TauCeti.Floer.pairOfPantsPerturbation H` on `S = ℂ ∖ {0, 1}` by Hamiltonian one-forms
`δ_p = δ_{s,p} ds + δ_{t,p} dt`, depending on a parameter `p` of a finite-dimensional space `P`,
supported in a compact set `D` of the core, where every signed longitudinal end coordinate is at
most `1`. In a closed manifold `M`, a sequence of smooth solutions of
`(du - X_{K + δ_{pₖ}})^{0,1} = 0` for parameters in a compact window `A`, of bounded topological
energy, has a subsequence whose parameters converge to some `p₀ ∈ A` and which converges in `C¹` off
a finite set `Z` of bubbling points to a solution `v` for `K + δ_{p₀}` of finite energy on `S \ Z`
(`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

This file proves that such solutions break off a `1`-periodic orbit of `H_q` at each end `q`.

* **One solution.** A core perturbation vanishes beyond the height `2` of an end `q` whose
  longitudinal coordinate is at most `1` on its support, so there `K + δ` is still `H_q(t) dt`
  (`TauCeti.Floer.pairOfPantsPerturbation_add_eq_smul_endAngularForm`).
  A finite-energy solution for `K + δ` on `S` minus a finite set, for structures cylindrical on the
  end `q` and uniformly tame there, therefore breaks off an orbit of `H_q` along a sequence of
  heights, by the theorem for a datum equal to `H_q(t) dt` on the end
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`). In the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate` this is
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation_add`.
* **The limit of a sequence.** The limit `v` has finite energy on `S \ Z`, and the structures
  `J_{p₀}`, uniformly tame on compact subsets of `S` and cylindrical on each end, have uniformly
  tame end structures (`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart`). So `v` breaks off
  an orbit at each of the three ends; in the same namespace this is
  `exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_pairOfPantsPerturbation_add`,
  whose conclusion is that of the energy theorem together with the orbits at the three ends.

The orbits are reached along a sequence of heights `s_n → ∞`. When the data are one degree more
regular and every `1`-periodic orbit of every end Hamiltonian is nondegenerate, the solutions
converge along each whole end, so these orbits are the asymptotic orbits of the limit
configuration, independent of the sequence of heights.

* **One solution along the whole end.** In a closed manifold, if the Hamiltonians `H_r` and the
  core perturbation are `C⁴`, the structures are `C³` in the charts of `M` over `S \ Z`, and the
  `1`-periodic orbits of `H_q` are nondegenerate, then the end loops `t ↦ u(φ_q(±s, t))`
  converge to a single orbit as `s → ∞`. The Hamiltonian vector fields of `K + δ` are then `C³`
  in the charts
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`), so the
  `C¹` solution is `C³` off `Z` by elliptic regularity, and the theorem for a datum equal to
  `H_q(t) dt` on the end applies
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`). In the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate` this is
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_pairOfPantsPerturbation_add`.
* **The limit of a sequence along the whole end.** For `C⁴` Hamiltonians and core perturbations,
  structures `C³` jointly in the parameter and the domain point, and nondegenerate end
  Hamiltonians, the limit `v` converges along each of the three whole ends; in the same namespace
  this is `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_pairOfPantsPerturbation_add`.

The Floer cylinders breaking off between the solutions and their limit along the ends, and the
bubbles at the points of `Z`, are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation_add`:
  a finite-energy solution for a core-perturbed pair-of-pants datum on `S` minus a finite set
  breaks off an orbit at an end `q` on which the structures are cylindrical and uniformly tame.
* `exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_pairOfPantsPerturbation_add`:
  the limit of pairs of pants with core perturbations in a closed manifold breaks off an orbit at
  each end.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_pairOfPantsPerturbation_add`:
  in a closed manifold, such a solution converges along the whole end `q` to a single orbit when
  the data are `C⁴` and the orbits of `H_q` are nondegenerate.
* `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_pairOfPantsPerturbation_add`: under
  the same conditions the limit converges to an orbit along each whole end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 8.1
  (Hamiltonian perturbations of the inhomogeneous equation).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Puncture → ℝ → M → ℝ}
  {e : M → F}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] in
/-- The core-perturbed datum `K + δ_s ds + δ_t dt` as a one-form on `ℂ`: its components are
`K_s + δ_s` and `K_t + δ_t` in the real coordinates of `S`, and beyond the height `2` on an end `q`
whose core contains the support of `δ` it is `H_q(t) dt`. -/
private theorem exists_eq_pairOfPantsPerturbation_add {δs δt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)}
    {q : Puncture} (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) :
    ∃ K : ℂ → M → ℂ →L[ℝ] ℝ,
      ((fun z x ↦ K (equivRealProdCLM.symm z) x 1) =
        fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x) ∧
      ((fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) =
        fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x) ∧
      ∀ w x, 2 ≤ q.endSign * (q.endCoord w).re →
        K w x = H q (q.endCoord w).im x • q.endAngularForm w :=
  ⟨fun w x ↦ pairOfPantsPerturbation H w x +
      (δs (equivRealProdCLM w) x • reCLM + δt (equivRealProdCLM w) x • imCLM),
    by funext z x; simp, by funext z x; simp,
    fun _ x hw ↦ pairOfPantsPerturbation_add_eq_smul_endAngularForm hcore hs ht hw x⟩

section Solution

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **A finite-energy pair of pants with a core perturbation breaks off an orbit at the end `q`.**
Let `ω` be a nondegenerate two-form on a manifold `M`, let `K` be the pair-of-pants perturbation of
Hamiltonians `H_r`, and let `δ = δ_s ds + δ_t dt` vanish off a set `D` on which the signed
longitudinal coordinate of the end `q` is at most `1`. Let `Z` be a finite set and let `u` be `C¹`
on `S \ Z`, with image in a compact set `B`, solving `(du - X_{K + δ})^{0,1} = 0` on `S \ Z` for
structures `J(z, u)`, with finite energy over `S \ Z`. Let `e : M → F` be a `C¹` map into a
finite-dimensional normed space, injective on `B` and with injective differential at the points of
`B`. If `H_q` is `1`-periodic and `C¹`, and beyond `T₀` on the end `q` the structures are end
structures `J_q(t, x)`, uniformly tame with respect to `e` on `B`, then there are a `1`-periodic
orbit `y` of the Hamiltonian vector field of `H_q` in `B` and `s_n → ∞` such that the loops
`t ↦ u(φ_q(±s_n, t))`, with the sign of the end, converge to `y`, pointwise in `M` and uniformly
after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (q : Puncture) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q))) {δs δt : ℝ × ℝ → M → ℝ}
    {D : Set (ℝ × ℝ)} (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B) (he_inj : InjOn e B)
    (hde : ∀ x ∈ B, Injective (mvfderiv I e x)) {Z : Finset (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (thricePuncturedSphereReal \ ↑Z))
    (huB : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, u z ∈ B)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t, ∀ x ∈ B, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x)
          u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x)
      u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  -- The perturbed datum as a one-form, whose `ds` and `dt` components are those of `K + δ`.
  obtain ⟨K, hK1, hKI, hKH⟩ := exists_eq_pairOfPantsPerturbation_add hcore hs ht
  rw [← hK1, ← hKI] at hfloer hE
  -- Beyond the height `max T₀ 2` the datum is `H_q(t) dt` and the structures are `J_q`.
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q
    (T₀ := max T₀ 2) (fun w x hw ↦ hKH w x ((le_max_right T₀ 2).trans hw)) hH hHs he hB he_inj
    hde hu huB
    (fun s t x hs' ↦ hJe s t x ((le_max_left T₀ 2).trans hs')) hc hJc hfloer hE

end Solution

variable [IsManifold I ⊤ M] [I.Boundaryless] [CompactSpace M] {ω : SmoothTwoForm I M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {B : Puncture → ℝ}

/-- **The limit of pairs of pants with core perturbations breaks off an orbit at each end.** Under
the hypotheses of
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add`,
for a closed manifold `M`, the pair-of-pants perturbation `K` of period-one `C³` Hamiltonians `H_q`
with `|H_q| ≤ B_q`, core perturbations `δ_p` supported for `p` in a compact window `A` in a common
compact set `D` of the core, structures `J_p` cylindrical beyond `T₀` on each end, and an injective
immersion `e : M → F` into a finite-dimensional normed space, such as the Whitney embedding, there
are a constant `c ≥ 0` and a threshold `δ > 0` with the following property. Let `uₖ` be smooth
solutions of `(du - X_{K + δ_{pₖ}})^{0,1} = 0` on `S = ℂ ∖ {0, 1}` for `J_{pₖ}(z, u)`, with
`pₖ ∈ A`, whose end loops converge pointwise to loops `xₖ q`, with integrable symplectic area
density and topological energy at most `E`. Then there are a subsequence `φ`, a limit `p₀ ∈ A` of
the parameters `p_{φ n}`, a finite set `Z ⊆ S`, a map `v` and masses `m` with the properties of that
theorem: concentration of energy at least `δ` at the points of `Z`, `C¹` convergence on `S \ Z` to a
solution `v` for `K + δ_{p₀}`, `J_{p₀}` of integrable energy, masses `m z ≥ δ` at the points of `Z`,
and the energy of `v` plus the masses at most `E + B₀ + B₁ + B_∞ + c`. Moreover `v` breaks off a
periodic orbit at each end: for every end `q` there are a `1`-periodic orbit `y` of the Hamiltonian
vector field of `H_q` and `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))` converge to `y`,
pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y) + ∑ z ∈ Z, m z ≤ E + ((∑ q, B q) + c) ∧
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨c, hc, δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add
      hω hH hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ hJt hJc hJe he he_inj
  refine ⟨c, hc, δ, hδ, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := h0 hpA hu hfl hx harea htop
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun q ↦ ?_⟩
  -- The end structures of `J_{p₀}` are uniformly tame, and the limit has finite energy on `S \ Z`.
  obtain ⟨κ, hκ, hJq⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart (J := J p₀)
    (fun D' hD' hD'S ↦ by
      obtain ⟨κ, hκ, h⟩ := hJc D' hD' hD'S
      exact ⟨κ, hκ, h p₀ hp₀⟩) (hJe p₀ hp₀ q)
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation_add
      q (hH q) ((hHs q).of_le (by norm_num)) (fun z hz ↦ hcore z (hDU hz) q) (hs p₀ hp₀)
      (ht p₀ hp₀) he isCompact_univ he_inj.injOn (fun x _ ↦ hde x) hv (fun _ _ ↦ mem_univ _)
      (hJe p₀ hp₀ q) hκ (fun t x _ v ↦ hJq t x v) hvfl hint_v.lintegral_lt_top.ne
  exact ⟨y, hy, h⟩

/-! ### Convergence along the whole ends -/

/-- **A finite-energy pair of pants with a core perturbation converges along the whole end `q`.**
Let `ω` be a nondegenerate two-form on a closed boundaryless manifold `M`, let `K` be the
pair-of-pants perturbation of period-one `C⁴` Hamiltonians `H_r`, and let
`δ = δ_s ds + δ_t dt` be `C⁴` jointly in the real coordinates `z` of `S = ℂ ∖ {0, 1}` and the target
point, vanishing off a set `D` on which the signed longitudinal coordinate of the end `q` is at
most `1`. Let every `1`-periodic orbit of `H_q` be nondegenerate. Let `Z` be a finite set, let the
structures `J(z, x)` be `C³` in the charts of `M` over `S \ Z`, and beyond `T₀` on the end `q` let
them be end structures `J_q(t, x)`, `C²` in the charts and uniformly tame with respect to an
injective `C¹` immersion `e : M → F` into a finite-dimensional normed space. Let `u` be `C¹` on
`S \ Z`, solving `(du - X_{K + δ})^{0,1} = 0` for `J(z, u)` there, with finite energy over `S \ Z`.
Then the loops `t ↦ u(φ_q(±s, t))`, with the sign of the end, converge as `s → ∞` to a single
`1`-periodic orbit `y` of the Hamiltonian vector field of `H_q`, pointwise in `M` and uniformly
after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (q : Puncture) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H r)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 4 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 4 (uncurry δt))
    {D : Set (ℝ × ℝ)} (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    {Z : Finset (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (thricePuncturedSphereReal \ ↑Z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x)
          u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x)
      u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  -- Each component of `K + δ` is `C⁴` on `S × M`, so its Hamiltonian vector field is `C³` in the
  -- charts of `M`.
  have hX (δ : ℝ × ℝ → M → ℝ) (hδ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 4 (uncurry δ)) (w : ℂ)
      (α : M) : ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
        fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x w + δ z x)
        ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3) (U := thricePuncturedSphereReal)
      (K := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x w + δ z x)
      (fun z hz x ↦ ((contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w).add
        hδ.contMDiffAt).of_le (by norm_num)) α).mono (prod_mono sdiff_subset subset_rfl)
  -- The perturbed datum as a one-form, whose `ds` and `dt` components are those of `K + δ`.
  obtain ⟨K, hK1, hKI, hKH⟩ := exists_eq_pairOfPantsPerturbation_add hcore hs ht
  have hXs := hX δs hδs 1
  have hXt := hX δt hδt Complex.I
  rw [← hK1] at hXs
  rw [← hKI] at hXt
  rw [← hK1, ← hKI] at hfloer hE
  -- Beyond the height `max T₀ 2` the datum is `H_q(t) dt` and the structures are `J_q`.
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset q
    (T₀ := max T₀ 2) (fun w x hw ↦ hKH w x ((le_max_right T₀ 2).trans hw)) (hH q)
    ((hHs q).of_le (by norm_num))
    (fun s t x hs' ↦ hJe s t x ((le_max_left T₀ 2).trans hs')) hJq he he_inj hde hc hJc hnd hJ
    hXs hXt hu hfloer hE

/-- **The limit of pairs of pants with core perturbations converges to an orbit along each whole
end.** Under the hypotheses of
`exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_pairOfPantsPerturbation_add`, with
the Hamiltonians `H_q` and the core perturbations `δ_p` of class `C⁴`, the structures `J_p` of
class `C³` in the charts of `M` jointly in `(p, z)`, and every `1`-periodic orbit of every end
Hamiltonian `H_q` nondegenerate, there are a constant `c ≥ 0` and a threshold `δ > 0` with the
following property. Let `uₖ` be smooth solutions of `(du - X_{K + δ_{pₖ}})^{0,1} = 0` on
`S = ℂ ∖ {0, 1}` for `J_{pₖ}(z, u)`, with `pₖ ∈ A`, whose end loops converge pointwise to loops
`xₖ q`, with integrable symplectic area density and topological energy at most `E`. Then there are
a subsequence `φ`, a limit `p₀ ∈ A` of the parameters `p_{φ n}`, a finite set `Z ⊆ S`, a map `v`
and masses `m` with the properties of
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add`,
and `v` converges along each whole end to a single orbit: for every end `q` there is a
`1`-periodic orbit `y` of the Hamiltonian vector field of `H_q` such that the loops
`t ↦ v(φ_q(±s, t))` converge to `y` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.

So the limit configuration has well-defined asymptotic orbits at its three ends, as the broken
configurations of Gromov–Floer compactness for the universal moduli space of the transversality
argument require. -/
theorem exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y) + ∑ z ∈ Z, m z ≤ E + ((∑ q, B q) + c) ∧
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨c, hc, δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add
      hω hH (fun q ↦ (hHs q).of_le (by norm_num)) hB (hδs.of_le (by norm_num))
      (hδt.of_le (by norm_num)) hA hD hU hDU hcore hs ht hW hAW
      (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJc hJe he he_inj
  refine ⟨c, hc, δ, hδ, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := h0 hpA hu hfl hx harea htop
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun q ↦ ?_⟩
  -- The slice `p = p₀` of the structures is `C³` in the charts of `M` over `S`, and so are its end
  -- structures, which are uniformly tame.
  have hJ₀ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J p₀))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun w hw ↦ ⟨hAW ⟨hp₀, hw.1⟩, hw.2⟩
  have hJq := contDiffOn_almostComplexInChartAt_of_endChart (n := 2)
    (fun α ↦ (hJ₀ α).of_le (by norm_num)) (hJe p₀ hp₀ q)
  obtain ⟨κ, hκ, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart (J := J p₀)
    (fun D' hD' hD'S ↦ by
      obtain ⟨κ, hκ, h⟩ := hJc D' hD' hD'S
      exact ⟨κ, hκ, h p₀ hp₀⟩) (hJe p₀ hp₀ q)
  -- The slices `p = p₀` of the core perturbations are `C⁴` on `S × M`.
  have hslice : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 4
      (fun z : (ℝ × ℝ) × M ↦ ((p₀, z.1), z.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  have hδs₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 4 (uncurry (δs p₀)) := hδs.comp hslice
  have hδt₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 4 (uncurry (δt p₀)) := hδt.comp hslice
  exact
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_pairOfPantsPerturbation_add q
      hH hHs (hnd q) hδs₀ hδt₀ (fun z hz ↦ hcore z (hDU hz) q)
      (hs p₀ hp₀) (ht p₀ hp₀) (fun α ↦ (hJ₀ α).mono (prod_mono sdiff_subset subset_rfl))
      (hJe p₀ hp₀ q) hJq he he_inj hde hκ hJqc hv hvfl hint_v.lintegral_lt_top.ne

end TauCeti.SmoothTwoForm.IsNondegenerate
