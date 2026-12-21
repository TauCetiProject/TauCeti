/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic

/-!
# The energy of a Floer pair of pants with nondegenerate ends at cap classes of its orbits

Let `u` be a finite-energy solution of a Floer equation `(du - X_K)^{0,1} = 0` on the pair of pants
`S = ℂ ∖ {0, 1}` with values in a closed symplectic manifold `(M, ω)`, for a perturbation datum
`K` equal to `H_q(t) dt` far out on each end `q`, whose almost complex structures are cylindrical
on the ends. The energy identity at cap classes
(`integral_floerEnergyDensity_eq_action_add_action_sub_action`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, like the theorems below) holds for maps whose end loops
converge in `C¹`, through charts of `M`, to smooth loops. The ends of such a Floer solution do so
when its asymptotic orbits are nondegenerate
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold`), and this file
uses this to remove these `C¹` hypotheses from the energy identity, the energy cutoff and the
action bound for Floer solutions.

**The ends in charts.** Suppose that, beyond some height, the end `q` of `u` lies in a compact set
`B_q` in the source of a symplectic chart `φ_q` which reads `H_q` as a smooth `1`-periodic
Hamiltonian `F_q` whose `1`-periodic orbits in `φ_q(B_q)` are nondegenerate, and the cylindrical
structures as a `C²` family. By the exponential decay of the ends
(`exists_pos_forall_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical`),
`φ_q ∘ u ∘ φ_q'`, for the end chart `φ_q'` (`TauCeti.Floer.endChart`), converges in `C¹`,
exponentially fast, to the stationary cylinder over a `1`-periodic orbit `ξ_q` of `F_q`. This
orbit is smooth, since `F_q` is
(`TauCeti.SymplecticForm.contDiff_of_hasDerivAt_hamiltonianVectorField`); it stays in the target
of `φ_q`, as a limit of points of the compact set `φ_q(B_q)`; and its derivative is the
Hamiltonian vector field along it, the derivative of the stationary cylinder. These are the end
hypotheses of the energy identity at cap classes: on the input ends they are
`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf`, and on the output
end, read with the height reversed, which does not change the distance of the derivative to that
of a stationary cylinder (`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`), they are
`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_inf`.

**The energy at cap classes.** Let `γ₀`, `γ₁`, `γ` be the loops in `M` to which the end loops of
`u` converge, and `κ₀`, `κ₁`, `κ` cap classes of them. Then
- the energy is
  `E(u) = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) - ∫_S R_K(u)`
  (`integral_floerEnergyDensity_eq_action_add_action_sub_action_of_cylindrical`), where `A_H` is
  the capped action `TauCeti.Floer.SphericalCapClass.action` and `A = (κ₀ ⊔_u κ₁) -ᵥ κ` the class
  of `u`;
- for almost complex structures tamed by `ω` and integrated curvature at least `-C`, with no
  hypothesis on the energy of `u`, its energy over every region of `S` is at most
  `A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) + C`
  (`setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical`), and this
  combination is at least `-C`
  (`neg_le_action_add_action_sub_action_of_isComplexLinearMap_of_cylindrical`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Spectral invariants with bulk, quasi-morphisms and
  Lagrangian Floer theory*, arXiv:1105.5123, Lemma 11.10, on the energy of pairs of pants.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup
open scoped Topology NNReal _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : Puncture → ℝ → V → ℝ}

section Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {u : ℝ × ℝ → M}
  {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}

/-- The ends of a Floer pair of pants that are cylindrical and nondegenerate in symplectic charts
satisfy the end hypotheses of the energy identity at cap classes: there are smooth `1`-periodic
loops `ξ_q` in the targets of the charts to which the ends converge in `C¹`. On the input ends the
height is `s` (`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf`); on
the output end it is `-s` and the derivative is taken in the reflected coordinates
(`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_inf`). -/
private theorem exists_endHypotheses_of_cylindrical
    (hω : ω.IsNondegenerate)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ q s t, s₀ < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0)) :
    ∃ ξ : Puncture → ℝ → V,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ .zero) ∧ Periodic (ξ .zero) 1 ∧
        (∀ t, ξ .zero t ∈ (φ .zero).target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ (φ .zero).source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .zero (u (endChart .zero (s, t))) - ξ .zero t‖ +
          ‖fderiv ℝ (φ .zero ∘ u ∘ endChart .zero) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .zero) t)‖ ≤ ε) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ .one) ∧ Periodic (ξ .one) 1 ∧
        (∀ t, ξ .one t ∈ (φ .one).target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ (φ .one).source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .one (u (endChart .one (s, t))) - ξ .one t‖ +
          ‖fderiv ℝ (φ .one ∘ u ∘ endChart .one) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .one) t)‖ ≤ ε) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ .inf) ∧ Periodic (ξ .inf) 1 ∧
        (∀ t, ξ .inf t ∈ (φ .inf).target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ (φ .inf).source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .inf (u (endChart .inf (-s, t))) - ξ .inf t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ φ .inf (u (endChart .inf (-z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .inf) t)‖ ≤ ε := by
  -- Read each end off the one-end decay theorem, in the coordinates of the energy identity.
  obtain ⟨ξ₀, hξ₀, hp₀, -, -, ht₀, hsrc₀, hconv₀⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf
      (r := .zero) (by decide) (hKH .zero) (hH .zero) (hHs .zero) hu hfloer hE hs₀ (hB .zero)
      (huB .zero) (fun s t hs ↦ by
        have h := hJ .zero s t hs
        rwa [Puncture.endSign_zero, one_mul] at h) (hJt .zero) (φ .zero) (hBφ .zero)
      (hφ .zero) (hHH' .zero) (hH' .zero) (hH'per .zero) (hJJ' .zero) (hW .zero) (hJ' .zero)
      (hJ'per .zero) (hBW .zero) (hL .zero) (hnd .zero)
  obtain ⟨ξ₁, hξ₁, hp₁, -, -, ht₁, hsrc₁, hconv₁⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf
      (r := .one) (by decide) (hKH .one) (hH .one) (hHs .one) hu hfloer hE hs₀ (hB .one)
      (huB .one) (fun s t hs ↦ by
        have h := hJ .one s t hs
        rwa [Puncture.endSign_one, one_mul] at h) (hJt .one) (φ .one) (hBφ .one)
      (hφ .one) (hHH' .one) (hH' .one) (hH'per .one) (hJJ' .one) (hW .one) (hJ' .one)
      (hJ'per .one) (hBW .one) (hL .one) (hnd .one)
  obtain ⟨ξ', hξ', hp, -, -, ht, hsrc, hconv⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_inf (hKH .inf)
      (hH .inf) (hHs .inf) hu hfloer hE hs₀ (hB .inf) (huB .inf)
      (fun s t hs ↦ by
        have h := hJ .inf s t hs
        rwa [Puncture.endSign_inf, neg_one_mul] at h) (hJt .inf) (φ .inf) (hBφ .inf) (hφ .inf)
      (hHH' .inf) (hH' .inf) (hH'per .inf) (hJJ' .inf) (hW .inf) (hJ' .inf) (hJ'per .inf)
      (hBW .inf) (hL .inf) (hnd .inf)
  exact ⟨fun q ↦ Puncture.rec ξ₀ ξ₁ ξ' q, ⟨hξ₀, hp₀, ht₀, hsrc₀, hconv₀⟩,
    ⟨hξ₁, hp₁, ht₁, hsrc₁, hconv₁⟩, hξ', hp, ht, hsrc, hconv⟩

end Ends

section CapClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace G M] [I.Boundaryless]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The energy identity of a Floer pair of pants with nondegenerate ends at cap classes of its
asymptotic orbits.** Let `ω` be a closed nondegenerate two-form on a compact manifold `M`, and `a`
a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes based at the base
points of the loops `γ₀`, `γ₁` and `γ` below. Let `K` be a perturbation datum on `S` which is `C¹`
on `S × M` and equal to `H_q(t) dt` beyond the height `T₀` on each end `q`, for `1`-periodic `C¹`
Hamiltonians `H_q`. Let `u` be a smooth solution of the Floer equation `(du - X_K)^{0,1} = 0` on `S`
whose energy density, symplectic area density and curvature term are integrable over `S`, and
whose loops along the input ends `0`, `1` and the output end converge to loops `γ₀`, `γ₁` and `γ`.
Suppose that its ends are cylindrical and nondegenerate in symplectic charts, as in
`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf` and
`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_inf`, with smooth
Hamiltonians `F_q` in the charts. Then for cap classes `κ₀`, `κ₁`, `κ` of these loops

`∫_S E = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) - ∫_S R_K(u)`,

where `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action`, `κ₀ ⊔_u κ₁` the cap
class of `γ` glued from `κ₀` and `κ₁` along the seamed pair of pants of `u`, and
`a((κ₀ ⊔_u κ₁) -ᵥ κ)` the area `TauCeti.Floer.PeriodGroup.area` of the class of `u` relative to the
three cap classes. The smooth based caps `h₀₁`, `h₀`, `h₁` of the loops of `u` at height `0`
enter the gluing, and `hc₀`, `hc₁`, `h` those of the asymptotic loops define their actions. -/
theorem integral_floerEnergyDensity_eq_action_add_action_sub_action_of_cylindrical
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q s t, s₀ < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0))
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
 :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  obtain ⟨ξ, ⟨hξ₀, hp₀, ht₀, hsrc₀, hconv₀⟩, ⟨hξ₁, hp₁, ht₁, hsrc₁, hconv₁⟩,
      hξ, hp, ht, hsrc, hconv⟩ :=
    exists_endHypotheses_of_cylindrical hω hKH hH hHs (hu.of_le (by simp)) hfloer
      hE.lintegral_lt_top.ne hs₀ hB huB hJq hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL
      hnd
  exact hω.integral_floerEnergyDensity_eq_action_add_action_sub_action hK hKH hH
    (fun q ↦ (hHs q).continuous) hu hE hA hR hγ₀ hγ₁ hγ
      hξ₀ hp₀ ht₀ hsrc₀ hconv₀ hξ₁ hp₁ ht₁ hsrc₁ hconv₁ hξ hp ht hsrc hconv
    ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ

/-- **The energy cutoff of a Floer pair of pants with nondegenerate ends at cap classes of its
asymptotic orbits.** Under the hypotheses of
`integral_floerEnergyDensity_eq_action_add_action_sub_action_of_cylindrical`, without the
integrability of the energy density, let the almost complex structures `J z` be tamed by `ω` and
the integrated curvature be at least `-C`; the energy density is then integrable
(`integrableOn_floerEnergyDensity_of_isComplexLinearMap`). Then the energy of `u` over every
region `Ω ⊆ S` is at most
`A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + C`:
bounding the actions and the area of the class of `u` bounds its energy. -/
theorem setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q s t, s₀ < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0))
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
    {C : ℝ} (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) + C := by
  -- The energy density is integrable, so the energy is finite.
  have hE := hω.integrableOn_floerEnergyDensity_of_isComplexLinearMap hK hKH hH (hu.of_le (by simp))
    (by simp_rw [eval₂_mfderiv_stdComplexLine ω]; exact hA) hR
    (tendsto_intervalIntegral_endChart_puncture_rec hu.continuousOn (fun q ↦ (hHs q).continuous)
      hγ₀ hγ₁ hγ) hJ hfloer
  obtain ⟨ξ, ⟨hξ₀, hp₀, ht₀, hsrc₀, hconv₀⟩, ⟨hξ₁, hp₁, ht₁, hsrc₁, hconv₁⟩,
      hξ, hp, ht, hsrc, hconv⟩ :=
    exists_endHypotheses_of_cylindrical hω hKH hH hHs (hu.of_le (by simp)) hfloer
      hE.lintegral_lt_top.ne hs₀ hB huB hJq hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL
      hnd
  exact hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add hK hKH hH
    (fun q ↦ (hHs q).continuous) hu hA hR hγ₀ hγ₁ hγ
      hξ₀ hp₀ ht₀ hsrc₀ hconv₀ hξ₁ hp₁ ht₁ hsrc₁ hconv₁ hξ hp ht hsrc hconv
    ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ hC hJ hfloer hΩ

/-- **The capped actions of a Floer pair of pants with nondegenerate ends are bounded below.** Under
the hypotheses of
`setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical`, the capped
actions of the inputs minus that of the output plus the area of the class of `u` are at least `-C`:

`-C ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)`.

This is the lower bound on the area of the classes of Floer pairs of pants between given capped
nondegenerate orbits behind the support of the coefficients of the pair-of-pants product. -/
theorem neg_le_action_add_action_sub_action_of_isComplexLinearMap_of_cylindrical
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q, ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ q s t, s₀ < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : ∀ q, Periodic (H' q) 1) {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0))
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
    {C : ℝ} (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
 :
    -C ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) := by
  have hcut := setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add_of_cylindrical hω
    hK hKH hH hHs hu hfloer hA hR hs₀ hB huB hJq hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per
    hBW hL hnd hγ₀ hγ₁ hγ ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ hC hJ (empty_subset _)
  rw [Measure.restrict_empty, integral_zero_measure] at hcut
  linarith

end CapClass

end TauCeti.SmoothTwoForm.IsNondegenerate

end
