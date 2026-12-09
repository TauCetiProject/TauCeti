/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The energy of a Floer pair of pants with nondegenerate ends at cap classes of its orbits

Let `u` be a finite-energy solution of a Floer equation `(du - X_K)^{0,1} = 0` on the pair of pants
`S = ℂ ∖ {0, 1}` with values in a closed symplectic manifold `(M, ω)`, for a perturbation datum
`K` equal to `H_q(t) dt` far out on each end `q`, whose almost complex structures are cylindrical
on the ends. The energy identity at cap classes
(`integral_floerEnergyDensity_eq_action_add_action_sub_action`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, like the theorems below) holds for maps whose end loops
converge in `C¹`, through charts of `M`, to smooth loops. This file shows that the ends of such a
Floer solution do so when its asymptotic orbits are nondegenerate, and so removes these `C¹`
hypotheses from the energy identity, the energy cutoff and the action bound for Floer solutions.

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
Hamiltonian vector field along it, the derivative of the stationary cylinder
(`exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_cylindrical`). These
are the end hypotheses of the energy identity at cap classes; on the output end they are read with
the height reversed, which does not change the distance of the derivative to that of a stationary
cylinder.

**The energy at cap classes.** Let `γ₀`, `γ₁`, `γ` be the loops in `M` to which the end loops of
`u` converge, and `κ₀`, `κ₁`, `κ` cap classes of them. Then
- the energy is
  `E(u) = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) - ∫_S R_K(u)`
  (`integral_floerEnergyDensity_eq_action_add_action_sub_action_of_cylindrical`), where `A_H` is
  the capped action `TauCeti.Floer.SphericalCapClass.action` and `A = (κ₀ ⊔_u κ₁) -ᵥ κ` the class
  of `u`;
- for almost complex structures tamed by `ω` and integrated curvature at least `-C`, the energy
  of `u` over every region of `S` is at most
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

/-- **The ends of a Floer pair of pants converge in `C¹` to smooth orbits in symplectic charts.**
Let `K` be equal to `H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic `C¹` Hamiltonians
`H_q`, and let `u` be `C³` on `S`, solving the Floer equation `(du - X_K)^{0,1} = 0` on `S` with
finite energy. Suppose that on each end `q`, beyond some `s₀ ≥ T₀`, the end lies in a compact set
`B_q` and the structure is cylindrical, `J(φ_q'(±s, t)) = J_q(t, u(φ_q'(±s, t)))` with `J_q(t, y)`
tamed by `ω` on `B_q`, and that `B_q` lies in the source of a symplectic chart `φ_q` reading `H_q`
as a smooth `1`-periodic Hamiltonian `F_q` and `J_q` as a `1`-periodic family `J'_q`, `C²` on an
open set `W_q ⊇ ℝ × φ_q(B_q)`. If the suspended Hamiltonian vector field of each `F_q` is globally
Lipschitz and every `1`-periodic orbit of `F_q` in `φ_q(B_q)` starts at a nondegenerate fixed
point of the time-one map, then there are smooth `1`-periodic orbits `ξ_q` of the `F_q` in the
targets of the charts such that, for the end chart `φ_q'`, eventually the end lies in the source
of `φ_q`, and for every `ε > 0`, for all large `s` and all `t`,

`‖φ_q(u(φ_q'(±s, t))) - ξ_q(t)‖ + ‖d(φ_q ∘ u ∘ φ_q')(±s, t) - dt ⊗ ξ_q'(t)‖ ≤ ε`.

Here `ξ_q'(t) = X_{F_q(t)}(ξ_q(t))`, so `dt ⊗ ξ_q'(t)` is the derivative of the stationary cylinder
over `ξ_q`. -/
theorem exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_cylindrical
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
    ∃ ξ : Puncture → ℝ → V, ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ q) ∧
      Periodic (ξ q) 1 ∧ (∀ t, HasDerivAt (ξ q) (ω₀.hamiltonianVectorField (H' q t) (ξ q t)) t) ∧
      (∀ t, ξ q t ∈ (φ q).target) ∧
      (∀ᶠ s in atTop, ∀ t, u (endChart q (q.endSign * s, t)) ∈ (φ q).source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ q (u (endChart q (q.endSign * s, t))) - ξ q t‖ +
        ‖fderiv ℝ (φ q ∘ u ∘ endChart q) (q.endSign * s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ q) t)‖ ≤ ε := by
  obtain ⟨y, hy, κ, hκ, C, hdecay⟩ :=
    hω.exists_pos_forall_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical
      hKH hH hHs hu hfloer hE hs₀ hB huB hJ hJt φ hBφ hφ hHH' (fun q ↦ (hH' q).of_le (by simp))
      hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  have hlim : Tendsto (fun s : ℝ ↦ C * exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using tendsto_mul_add_mul_exp_neg_mul_atTop_nhds_zero hκ 0 C
  -- Beyond `s₀` the end lies in `B_q`, in the source of the chart.
  have hsrc (q : Puncture) : ∀ᶠ s in atTop, ∀ t, u (endChart q (q.endSign * s, t)) ∈ B q := by
    filter_upwards [eventually_gt_atTop s₀] with s hs t
    rw [endChart_eq_positiveEndChart]
    exact huB q _ hs
  refine ⟨y, fun q ↦ ⟨?_, (hy q).1, (hy q).2, fun t ↦ ?_, (hsrc q).mono fun s hs t ↦ hBφ q (hs t),
    fun ε hε ↦ ?_⟩⟩
  · -- The orbits of a smooth Hamiltonian are smooth.
    exact ω₀.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤) (by simpa using hH' q)
      (hy q).2
  · -- The orbit is the limit of the end in the compact set `φ_q(B_q)`.
    have hT : Tendsto (fun s ↦ φ q (u (endChart q (q.endSign * s, t)))) atTop (𝓝 (y q t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [hdecay] with s hs
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs q t)
    obtain ⟨x, hx, hxy⟩ :=
      ((hB q).image_of_continuousOn ((φ q).contMDiffOn.continuousOn.mono (hBφ q))).isClosed
        |>.mem_of_tendsto hT ((hsrc q).mono fun s hs ↦ mem_image_of_mem _ (hs t))
    exact hxy ▸ (φ q).map_source (hBφ q hx)
  · filter_upwards [hdecay, hlim.eventually (ge_mem_nhds hε)] with s hs hsε t
    rw [((hy q).2 t).deriv, ← comp_assoc]
    exact (hs q t).trans hsε

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- The conclusion of
`exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_cylindrical` in the
form of the end hypotheses of the energy identity at cap classes: on the input ends the height is
`s`, on the output end it is `-s` and the derivative is taken in the reflected coordinates. -/
private theorem endHypotheses_of_forall {φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)}
    {ξ : Puncture → ℝ → V}
    (h : ∀ q, (∀ᶠ s in atTop, ∀ t, u (endChart q (q.endSign * s, t)) ∈ (φ q).source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ q (u (endChart q (q.endSign * s, t))) - ξ q t‖ +
        ‖fderiv ℝ (φ q ∘ u ∘ endChart q) (q.endSign * s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ q) t)‖ ≤ ε) :
    ((∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ (φ .zero).source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .zero (u (endChart .zero (s, t))) - ξ .zero t‖ +
        ‖fderiv ℝ (φ .zero ∘ u ∘ endChart .zero) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .zero) t)‖ ≤ ε) ∧
    ((∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ (φ .one).source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .one (u (endChart .one (s, t))) - ξ .one t‖ +
        ‖fderiv ℝ (φ .one ∘ u ∘ endChart .one) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .one) t)‖ ≤ ε) ∧
    ((∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ (φ .inf).source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ .inf (u (endChart .inf (-s, t))) - ξ .inf t‖ +
        ‖fderiv ℝ (fun z : ℝ × ℝ ↦ φ .inf (u (endChart .inf (-z.1, z.2)))) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .inf) t)‖ ≤ ε) := by
  refine ⟨by simpa using h .zero, by simpa using h .one, ?_⟩
  obtain ⟨hsrc, hconv⟩ := h .inf
  refine ⟨by simpa using hsrc, fun ε hε ↦ (hconv ε hε).mono fun s hs t ↦ ?_⟩
  -- Reversing the height precomposes the derivative with the isometry `(s, t) ↦ (-s, t)`, which
  -- fixes `dt ⊗ v`, so it does not change the distance to a stationary cylinder.
  set S := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (ξ .inf) t)
  have hS : S = S.comp
      ((LinearIsometryEquiv.negFst ℝ ℝ ℝ : ℝ × ℝ ≃ₗᵢ[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
    ext <;> simp [S]
  rw [fderiv_comp_neg_fst (u := fun z ↦ φ .inf (u (endChart .inf z)))]
  conv_lhs => rw [hS]
  rw [← ContinuousLinearMap.sub_comp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  simpa [comp_def] using hs t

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
`exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_cylindrical`, with
smooth Hamiltonians `F_q` in the charts. Then for cap classes `κ₀`, `κ₁`, `κ` of these loops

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
  have hE' := (hE.lintegral_lt_top).ne
  obtain ⟨ξ, hξ⟩ :=
    hω.exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_cylindrical hKH
      hH hHs (hu.of_le (by simp)) hfloer hE' hs₀ hB huB hJq hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW
      hJ' hJ'per hBW hL hnd
  obtain ⟨⟨hsrc₀, hconv₀⟩, ⟨hsrc₁, hconv₁⟩, ⟨hsrc, hconv⟩⟩ :=
    endHypotheses_of_forall fun q ↦ (hξ q).2.2.2.2
  exact hω.integral_floerEnergyDensity_eq_action_add_action_sub_action hK hKH hH
    (fun q ↦ (hHs q).continuous) hu hE hA hR hγ₀ hγ₁ hγ
      (hξ .zero).1 (hξ .zero).2.1 (hξ .zero).2.2.2.1 hsrc₀ hconv₀
      (hξ .one).1 (hξ .one).2.1 (hξ .one).2.2.2.1 hsrc₁ hconv₁
      (hξ .inf).1 (hξ .inf).2.1 (hξ .inf).2.2.2.1 hsrc hconv
    ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ

/-- **The energy cutoff of a Floer pair of pants with nondegenerate ends at cap classes of its
asymptotic orbits.** Under the hypotheses of
`integral_floerEnergyDensity_eq_action_add_action_sub_action_of_cylindrical`, with finite energy
in place of the integrability of the energy density, let the almost complex structures `J z` be
tamed by `ω` and the integrated curvature be at least `-C`. Then the energy of `u` over every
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
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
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
  have hE' := hE
  obtain ⟨ξ, hξ⟩ :=
    hω.exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_cylindrical hKH
      hH hHs (hu.of_le (by simp)) hfloer hE' hs₀ hB huB hJq hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW
      hJ' hJ'per hBW hL hnd
  obtain ⟨⟨hsrc₀, hconv₀⟩, ⟨hsrc₁, hconv₁⟩, ⟨hsrc, hconv⟩⟩ :=
    endHypotheses_of_forall fun q ↦ (hξ q).2.2.2.2
  exact hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add hK hKH hH
    (fun q ↦ (hHs q).continuous) hu hA hR hγ₀ hγ₁ hγ
      (hξ .zero).1 (hξ .zero).2.1 (hξ .zero).2.2.2.1 hsrc₀ hconv₀
      (hξ .one).1 (hξ .one).2.1 (hξ .one).2.2.2.1 hsrc₁ hconv₁
      (hξ .inf).1 (hξ .inf).2.1 (hξ .inf).2.2.2.1 hsrc hconv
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
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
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
  have hE' := hE
  obtain ⟨ξ, hξ⟩ :=
    hω.exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_cylindrical hKH
      hH hHs (hu.of_le (by simp)) hfloer hE' hs₀ hB huB hJq hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW
      hJ' hJ'per hBW hL hnd
  obtain ⟨⟨hsrc₀, hconv₀⟩, ⟨hsrc₁, hconv₁⟩, ⟨hsrc, hconv⟩⟩ :=
    endHypotheses_of_forall fun q ↦ (hξ q).2.2.2.2
  exact hω.neg_le_action_add_action_sub_action_of_isComplexLinearMap hK hKH hH
    (fun q ↦ (hHs q).continuous) hu hA hR hγ₀ hγ₁ hγ
      (hξ .zero).1 (hξ .zero).2.1 (hξ .zero).2.2.2.1 hsrc₀ hconv₀
      (hξ .one).1 (hξ .one).2.1 (hξ .one).2.2.2.1 hsrc₁ hconv₁
      (hξ .inf).1 (hξ .inf).2.1 (hξ .inf).2.2.2.1 hsrc hconv
    ha₀ ha₁ ha hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁ κ hC hJ hfloer

end CapClass

end TauCeti.SmoothTwoForm.IsNondegenerate

end
