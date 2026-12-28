/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Limit
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# PSS planes converging to a broken PSS plane lie in the glued family

Let `u` be a Floer plane on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end, read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges to a one-periodic orbit `x`, and
let `v` be a Floer cylinder from `x` to `x₊` breaking off that end. For a point `z₀` of the cylinder
and a functional `m` on `V` with `m (∂s v z₀) ≠ 0`, the gluing theorem `TauCeti.Floer.PSSPlane.`
`exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add`
attaches to every large gluing parameter `R` the unique small section `ξ_R ∈ W^{1,p}(ℂ)` for which
`w_R + ξ_R`, with `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, solves the Floer equation and
meets the hyperplane `m = m (v z₀)` at `φ(z₀ + (2R, 0))`. This file proves the converse: Floer
planes converging to the broken plane `(u, v)` eventually belong to the family `w_R + ξ_R`.

When `u` is rigid and `v` has index one, the broken planes `(u, v)` are the boundary points of the
one-dimensional spaces of PSS planes. The gluing theorem gives each of them a one-parameter family
of planes which it ends, and the converse says that there are no other planes near it. Both are
needed to count the boundary points of these spaces, which is how the chain counting rigid PSS
planes, the unit of the pair-of-pants product, is shown to be a cycle.

Convergence of `w_k` to `(u, v)` with gluing parameters `R_k → ∞` is meant as in
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Limit`: `w_k → u` in `C¹` locally uniformly on
the plane, the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly, and the
actions of the loops of `w_k` tend to that of `x₊` at the end. The far ends of the `w_k` take values
in a compact set in which every one-periodic orbit is nondegenerate.

The target is a finite-dimensional symplectic vector space `(V, ω)`. The proof has three steps.

* **The slice.** The cylinder `v` crosses the hyperplane `m = m (v z₀)` at `z₀` with nonzero speed,
  so the translates of `w_k` cross it at points `z₀ + (s_k, 0)` with `s_k → 0`
  (`Filter.Tendsto.exists_tendsto_eventually_apply_prodMk_add_eq`). With the parameter
  `R'_k = R_k + s_k / 2`, the crossing of `w_k` is at `φ(z₀ + (2R'_k, 0))`, where the end
  constraint wants it.
* **The a priori estimate.** The `w_k` still converge to `(u, v)` with the parameters `R'_k`, so
  their differences from `w_{R'_k}` tend to zero in `W^{1,p}(ℂ)` (`TauCeti.Floer.PSSPlane.`
  `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`).
* **Uniqueness.** The difference is a small section satisfying the end constraint for which the
  Floer equation holds, so it is `ξ_{R'_k}`
  (`TauCeti.SymplecticForm.eqOn_add_continuousValue_of_ae_eq_orthonormalJet`).

This is the counterpart for PSS planes of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Surjectivity`. Every PSS plane
is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the results cover the negative plane as
well.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `exists_tendsto_eventually_eq_preglueEnd_add_continuousValue`: given sections `ξ_R` with the
  uniqueness property of the gluing theorem, Floer planes converging to the broken one with
  parameters `R_k` are eventually `w_{R'_k} + ξ_{R'_k}`, with `R'_k - R_k → 0`.
* `exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular`: for a
  regular rigid `u` and a regular `v` of index one, there is a one-parameter family `w_R + ξ_R` of
  Floer planes that eventually contains every such sequence.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of gluing.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-- **Floer planes converging to a broken PSS plane are eventually glued ones**, given the
uniqueness of the constrained solutions. Let the Hamiltonian `H`, the structures `J` and `J_e`, the
perturbation `(K_s, K_t)`, the compact set `K`, the orbits `x`, `x₊`, the maps `u`, `v` and the
Floer planes `w_k` with gluing parameters `R_k → ∞` be as in
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`:
`w_k → u` in `C¹` locally uniformly on the plane, the translates `w_k(φ(s + 2R_k, t))` converge to
`v` in `C¹` locally uniformly, and the actions of the loops of `w_k` tend to that of `x₊`. Let
`2 < p < ∞`, let `z₀` be a point and `m` a functional with `m (∂s v z₀) ≠ 0`. That `J_e` has period
one is not assumed: it agrees with `J` along the end.

Let `ξ_R ∈ W^{1,p}(ℂ)` and `r > 0` be such that for every large `R`, every `η` with `‖η‖ ≤ r` that
satisfies the end constraint and for which `w_R + η`, with `w_R = preglueEnd x u v R`, solves the
Floer equation in the orthonormal frame almost everywhere is `ξ_R`. Then there are `R'_k` with
`R'_k - R_k → 0` such that, for every large `k`, `w_k = w_{R'_k} + ξ_{R'_k}` at every point of the
plane. Neither the Floer equation for `u` and `v` nor their regularity is assumed: in applications
they enter through the uniqueness of `ξ_R`, as in
`exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular`. -/
theorem exists_tendsto_eventually_eq_preglueEnd_add_continuousValue
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    {ΛH : ℝ≥0} (hΛH : LipschitzWith ΛH (ω.timeDependentHamiltonianSuspension H))
    {K : Set V} (hK : IsCompact K)
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hΛH 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKst : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ}
    (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r)
    {ξ : ℝ → W1p V univ cylindricalWeight p}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V univ cylindricalWeight p,
      endConstraint p z₀ m R η = 0 → ‖η‖ ≤ r →
      (∀ᵐ z ∂areaMeasure univ cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
            ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
          (J z (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
              ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
      η = ξ R)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwF : ∀ k z,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0)))
      (fderiv ℝ v) l) :
    ∃ R' : ι → ℝ, Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ z, w k z = preglueEnd x u v (R' k) z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R' k)) z := by
  -- Change `R k` to `R' k = R k + s k / 2`, so as to meet the slice.
  have hφ := (contDiff_realChart (n := 0) positive.contDiff_cylindricalEndLift).continuous
  have hadd (z : ℝ × ℝ) (c : ℝ) : z + (c, 0) = (z.1 + c, z.2) := Prod.ext rfl (add_zero _)
  obtain ⟨s, hs, hsm⟩ := (hR.const_mul_atTop two_pos).exists_tendsto_eventually_apply_prodMk_add_eq
    (g := fun k ↦ w k ∘ realChart positive.cylindricalEndLift) (a := 0)
    (.of_forall fun k ↦ ((hw k).continuous.comp hφ).continuousOn)
    (.of_forall fun z ↦ by simpa only [hadd] using hwv.tendsto_at z)
    ((hv.differentiable two_ne_zero z₀).hasFDerivAt.comp_hasDerivAt z₀.1
      (hasDerivAt_id' z₀.1 |>.prodMk (hasDerivAt_const z₀.1 z₀.2))) hm
  have hR' : Tendsto (fun k ↦ R k + s k / 2) l atTop :=
    hR.atTop_add (by simpa using hs.div_const 2)
  refine ⟨fun k ↦ R k + s k / 2, by simpa using hs.div_const 2, ?_⟩
  have h0 : Tendsto (fun k ↦ ((2 * (R k + s k / 2), 0) - (2 * R k, 0) : ℝ × ℝ)) l (𝓝 0) := by
    simpa [mul_add, mul_div_cancel₀ _ (two_ne_zero' ℝ), Prod.mk_zero_zero] using
      hs.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
  -- `J_e` agrees with `J` along a line of the end, so it has period one.
  have hJeper : Periodic Je 1 := periodic_of_forall_comp_eq
    (realChart_cylindricalEndLift_add_one _ (R₁ + 1)) fun t ↦ hJeq (R₁ + 1, t) (lt_add_one R₁)
  -- Beyond the height `max R₁ 2`, the readings of the `w_k` are Floer cylinders of `H`.
  have hwF' (k : ι) (ζ : ℝ × ℝ) (hζ : max R₁ 2 < ζ.1) :=
    have h1 := (le_max_left R₁ 2).trans_lt hζ
    isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero hH
      (hHs.of_le (by norm_num)) ((le_max_right R₁ 2).trans hζ.le) (hJeq ζ h1) (hKst ζ h1).1
      (hKst ζ h1).2 ((hw k).differentiable three_ne_zero _) (hwF k _)
  -- The a priori estimate applies with the parameters `R' k`.
  obtain ⟨hwj, hwlim⟩ :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto ω hH hH hHs hHs
      hΛH hΛH hK hnd hnd hW hJe hJeper hKW hJet hx hxper hxK hxp hxpper hxpK (hu.of_le one_le_two)
      (hv.of_le one_le_two) hvp hκ hux hvx hvxp hpt hR' hw (R₁ := max R₁ 2) (S₀ := 0)
      (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans_lt hζ)) (fun k ζ hζ _ ↦ hwF' k ζ hζ)
      (fun k ζ hζ _ ↦ hwF' k ζ hζ) hAwxp hwu hdwu
      (hwv.comp_add_of_tendsto_sub hv.continuous h0)
      (hdwv.comp_add_of_tendsto_sub (hv.continuous_fderiv two_ne_zero) h0)
  have hxc : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
    (hHs.of_le (by norm_num)) hx
  have hg {k : ι} := contDiff_preglueEnd (n := 2) (R := R k + s k / 2) hxc hxper hu hv hvp
  have hR1 := hR'.eventually_ge_atTop 1
  have hsmall := Eventually.eventually_exists_ae_eq_orthonormalJet_and_norm_le
    (hR1.mono fun k hk ↦ toLp_orthonormalJet_mem_W1p hpt
      (((hw k).of_le (by norm_num)).sub (hg hk))) hwj hwlim hr
  -- `w k` is a constrained solution near the pre-glued plane, so it is `w_{R' k} + ξ (R' k)`.
  filter_upwards [hsmall, hsm, hR'.eventually hξ, hR1, hR'.eventually_ge_atTop (1 - z₀.1)]
    with k ⟨η, hη, hηr⟩ hk hξk hk1 hkz
  refine fun z ↦ ω.eqOn_add_continuousValue_of_ae_eq_orthonormalJet
    hasBoundedGeometry_cylindricalWeight hp hpt (fun z _ ↦ (hg hk1).differentiable two_ne_zero z)
    (fun z _ ↦ (hw k).differentiable three_ne_zero z) (fun z _ ↦ hwF k z)
    (mem_univ (realChart positive.cylindricalEndLift (z₀ + (2 * (R k + s k / 2), 0))))
    (l := m) ?_ hη hηr (fun x hx ↦ hξk x (by rwa [endConstraint_apply])) (mem_univ z)
  rwa [preglueEnd_realChart_add_of_one_le hxper hvp (by linarith) (by linarith), mul_add,
    mul_div_cancel₀ _ two_ne_zero, hadd]

/-- **Floer planes converging to a regular broken PSS plane lie in one glued one-parameter family.**
Let `2 < p < ∞` and `1 ≤ ℓ ≤ ∞`. Let `H` be a Hamiltonian of period one, of class `C³` and
`C^(ℓ+1)`, with globally Lipschitz suspension, and `J` a family of almost complex structures on the
plane, of class `C^ℓ`, equal at `φ(s, t)`, for `s > R₁`, to a family `J_e(t)`, which therefore
has period one, with the bounds of the Newton iteration for `J` and the perturbation of the plane
given by `H`. Let `K` be a compact set containing the orbits `x` and `x₊` of `H`, near which `J_e`
is of class `C²`, on which it is tamed by `ω`, and in which every one-periodic orbit of `H` is
nondegenerate. Let `u` be a Floer plane of class `C²` whose end converges to `x`, and `v` a Floer
cylinder of class `C³` from `x` to `x₊`, both in `C¹` at the exponential rate `κ > 0`. Let the
derivatives of `u` and `v` and the linearization coefficient along `v` be bounded, and let the jet
of `∂s v` be in `Lᵖ`. Suppose that `u` is regular and rigid, `D_u` having a bounded right inverse
and zero kernel, and that `v` is regular of index one, `D_v` having a bounded right inverse and a
one-dimensional kernel. Let `z₀` be a point and `m` a functional with `m (∂s v z₀) ≠ 0`.

Then there are a constant `C'` and sections `ξ_R ∈ W^{1,p}(ℂ)` with the following properties.

* For every large `R`, `ξ_R` satisfies the end constraint of `m` at `z₀`, `‖ξ_R‖ ≤ C' e^{-κ R}`,
  and `w_R + ξ_R`, with `w_R = preglueEnd x u v R`, is of class `C^ℓ` and solves the Floer
  equation on the plane.
* If Floer planes `w_k` of class `C³`, whose far ends lie in `K`, converge to `(u, v)` with gluing
  parameters `R_k → ∞`, as in `exists_tendsto_eventually_eq_preglueEnd_add_continuousValue`, then
  there are `R'_k` with `R'_k - R_k → 0` such that `w_k = w_{R'_k} + ξ_{R'_k}` for every large `k`.

The family does not depend on the sequence. -/
theorem exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H)) (hHℓ : ContDiff ℝ (ℓ + 1) (uncurry H))
    {ΛH : ℝ≥0} (hΛH : LipschitzWith ΛH (ω.timeDependentHamiltonianSuspension H))
    {K : Set V} (hK : IsCompact K)
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hΛH 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiff ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z)
        (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    {Qu : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker = ⊥)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker = 1)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) p StripSobolev.stripMeasure)
    {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ} (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) :
    ∃ (C' : ℝ) (ξ : ℝ → W1p V univ cylindricalWeight p),
      (∀ᶠ R in atTop, endConstraint p z₀ m R (ξ R) = 0 ∧ ‖ξ R‖ ≤ C' * exp (-(κ * R)) ∧
        ContDiff ℝ ℓ (fun z ↦ preglueEnd x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) ∧
        ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
          (fun z ↦ preglueEnd x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0) ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ},
        Tendsto R l atTop → (∀ k, ContDiff ℝ 3 (w k)) →
        (∀ k z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
          (w k) z = 0) →
        (∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K) →
        (∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H
          (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction H xp))) →
        TendstoLocallyUniformly w u l →
        TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l →
        TendstoLocallyUniformly
          (fun k z ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0))) v l →
        TendstoLocallyUniformly
          (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0)))
          (fderiv ℝ v) l →
        ∃ R' : ι → ℝ, Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
          ∀ᶠ k in l, ∀ z, w k z = preglueEnd x u v (R' k) z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R' k)) z := by
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  obtain ⟨C', r, ξ, hr, hξ⟩ :=
    exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add ω hℓ hH hHℓ
      (le_max_right (R₁ + 1) 2) (fun ζ hζ ↦ hJeq ζ (by linarith [le_max_left (R₁ + 1) 2])) hx hxper
      (hu.of_le one_le_two) huF hv hvp hvF hκ
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _)) huB hvB
      hvBv hp hpt hJℓ hJC hJ hJ'K hJ'L hG hG'K hG'L hQu hDu hQv hdim hj hm
  refine ⟨C', ξ, hξ.mono fun R ⟨h0, hn, _, _, hc, hF⟩ ↦ ⟨h0, hn, hc, hF⟩, ?_⟩
  intro ι l _ w R hR hw hwF hwK hAwxp hwu hdwu hwv hdwv
  exact exists_tendsto_eventually_eq_preglueEnd_add_continuousValue ω hH hHs hΛH hK hnd hW hJe
    hKW hJet hJeq (fun _ _ ↦ ⟨rfl, rfl⟩) hx hxper hxK hxp hxpper hxpK hu
    (hv.of_le (by norm_num)) hvp hκ hux hvx hvxp hp hpt hm hr
    (hξ.mono fun R ⟨_, _, _, huniq, _, _⟩ η h0 hn hF ↦ (huniq η h0 hn).1 hF) hR hw hwF hwK hAwxp
    hwu hdwu hwv hdwv

end TauCeti.Floer.PSSPlane
