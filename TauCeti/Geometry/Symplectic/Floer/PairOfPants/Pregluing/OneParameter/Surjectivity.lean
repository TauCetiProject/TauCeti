/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Limit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Basic
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Pairs of pants converging to a broken pair of pants lie in the glued family

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges to a one-periodic orbit `x`, and let `v` be a Floer cylinder from `x` to `x₊`
breaking off that end. For a point `z₀` of the cylinder and a functional `m` on `V` with
`m (∂s v z₀) ≠ 0`, the gluing theorem
`TauCeti.SymplecticForm.`
`exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add`
attaches to every large gluing parameter `R` the unique small section `ξ_R ∈ W^{1,p}_0(S)` for which
`w_R + ξ_R`, with `w_R = TauCeti.Floer.preglueEnd q x u v R`, solves the Floer equation and meets
the hyperplane `m = m (v z₀)` at `φ'_q(z₀ + (2R, 0))`, where `φ'_q` is the positive end chart. This
file proves the converse: Floer pairs of pants converging to the broken pair of pants `(u, v)`
eventually belong to the family `w_R + ξ_R`.

Convergence of `w_k` to `(u, v)` with gluing parameters `R_k → ∞` is meant as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Limit`: `w_k → u` in `C¹` locally uniformly
on `S`, the translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly, and the
actions of the loops of `w_k` tend along every end to the action of the asymptotic orbit of the
broken pair of pants there. The far ends of the `w_k` take values in a compact set in which every
one-periodic orbit is nondegenerate.

The target is a finite-dimensional symplectic vector space `(V, ω)`. The proof has three steps.

* **The slice.** The cylinder `v` crosses the hyperplane `m = m (v z₀)` at `z₀` with nonzero speed,
  so the translates of `w_k` cross it at points `z₀ + (s_k, 0)` with `s_k → 0`
  (`TauCeti.exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt`). With the parameter
  `R'_k = R_k + s_k / 2`, the crossing of `w_k` is at `φ'_q(z₀ + (2R'_k, 0))`, where the end
  constraint wants it. Unlike for cylinders, whose domain has translations, no reparametrization of
  `w_k` is available or needed.
* **The a priori estimate.** The `w_k` still converge to `(u, v)` with the parameters `R'_k`, so
  their differences from `w_{R'_k}` tend to zero in `W^{1,p}_0(S)` (`TauCeti.SymplecticForm.`
  `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`).
* **Uniqueness.** The difference is a small section satisfying the end constraint for which the
  Floer equation holds, so it is `ξ_{R'_k}`.

This is the counterpart for pairs of pants of
`TauCeti.Geometry.Symplectic.Floer.Gluing.Surjectivity`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_tendsto_eventually_eq_preglueEnd_add_continuousValue`: given sections `ξ_R` with the
  uniqueness property of the gluing theorem, pairs of pants converging to the broken one with
  parameters `R_k` are eventually `w_{R'_k} + ξ_{R'_k}` on `S`, with `R'_k - R_k → 0`.
* `exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular`: for a
  regular rigid `u` and a regular `v` of index one, there is a continuous one-parameter family
  `w_R + ξ_R` of Floer pairs of pants that eventually contains every such sequence.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of gluing.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev ContinuousLinearMap
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Real

/-- **Matching the slice by a change of the gluing parameter.** Let `R k → ∞`, let the maps `w k`,
continuous on `S`, read in the positive end chart of the end `q` and translated by `2 R k`,
converge locally uniformly to `v` along the filter `l`, and let the functional `m` cross its level
at `z₀` along `v` with nonzero speed. Then there are `s k → 0` along `l` such that, for the
parameters `R k + s k / 2`, `w k` passes through the level of `m` at
`φ'_q(z₀ + (2 (R k + s k / 2), 0))`. -/
private theorem exists_tendsto_eventually_end_level_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type*} {l : Filter ι} {q : Puncture} {w : ι → ℝ × ℝ → V}
    {v : ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContinuousOn (w k) thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l) {z₀ : ℝ × ℝ}
    (hv : DifferentiableAt ℝ v z₀) {m : V →L[ℝ] ℝ} (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 0) ∧
      ∀ᶠ k in l, m (w k (positiveEndChart q (z₀ + (2 * (R k + s k / 2), 0)))) = m (v z₀) := by
  have hc : ∀ᶠ k in l, ContinuousOn
      (fun z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) {z | z₀.1 - 1 < z.1} := by
    filter_upwards [hR.eventually_ge_atTop (|z₀.1| + 1)] with k hk
    refine (hw k).comp ((contDiff_positiveEndChart q 0).continuous.comp
      (by fun_prop)).continuousOn fun z hz ↦ positiveEndChart_mem_thricePuncturedSphereReal ?_
    have : z₀.1 - 1 < z.1 := hz
    simp only [Prod.fst_add]
    linarith [neg_abs_le z₀.1, abs_nonneg z₀.1]
  obtain ⟨s, hs, hsv⟩ := exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (sub_one_lt z₀.1)) hc
    (.of_forall hwv.tendsto_at) (hv.hasFDerivAt.hasLineDerivAt (1, 0)) hm
  refine ⟨s, hs, hsv.mono fun k hk ↦ ?_⟩
  have h : z₀ + (2 * (R k + s k / 2), 0) = z₀ + s k • (1, 0) + (2 * R k, 0) := by
    ext <;> simp
    ring
  rw [h]
  exact hk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **Uniqueness applied to one pair of pants.** Let `w` be a Floer pair of pants passing through
the level of `m` at `φ'_q(z₀ + (2R, 0))`, whose difference from the pre-glued map `w_R` has the
orthonormal jet of `η ∈ W^{1,p}_0(S)`. If the weak solutions `w_R + η` satisfying the end
constraint, with `‖η‖ ≤ r`, are all given by `ξ`, and `‖η‖ ≤ r`, then `w = w_R + ξ` on `S`. -/
private theorem eq_preglueEnd_add_continuousValue_of_ae_eq_orthonormalJet {q : Puncture}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpt : p ≠ ∞) {x : ℝ → V} {u v w : ℝ × ℝ → V} {R r : ℝ}
    (hxper : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ContDiffOn ℝ 1 w thricePuncturedSphereReal)
    (hwF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0)
    (hg : ContDiffOn ℝ 1 (preglueEnd q x u v R) thricePuncturedSphereReal) (hR : 1 ≤ R)
    {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ} (hz₀ : 1 ≤ z₀.1 + R)
    (hm : m (w (positiveEndChart q (z₀ + (2 * R, 0)))) = m (v z₀))
    {ξ η : W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hη : (η : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
      =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
        orthonormalJet cylindricalWeight (w - preglueEnd q x u v R)) (hηr : ‖η‖ ≤ r)
    (hξ : ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p,
      endConstraint q p z₀ m R η = 0 → ‖η‖ ≤ r →
      (∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((η : Lp (V × V × V) p
              (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((η : Lp (V × V × V) p
                (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
      η = ξ) :
    ∀ z ∈ thricePuncturedSphereReal, w z = preglueEnd q x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight ξ z := by
  have hS := isOpen_thricePuncturedSphereReal
  have h := eqOn_continuousValue_of_ae_eq hasBoundedGeometry_cylindricalWeight hp hpt
    (hw.continuousOn.sub hg.continuousOn)
    (by filter_upwards [hη] with z hz; rw [hz, orthonormalJet_apply])
  have hz : positiveEndChart q (z₀ + (2 * R, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simp only [Prod.fst_add]; linarith)
  have hc : endConstraint q p z₀ m R η = 0 := by
    rw [endConstraint_eq_zero_iff (x := x) (u := u) hxper hvp (by linarith) hz₀, h hz,
      Pi.sub_apply, add_sub_cancel, hm]
  have hweak := ω.ae_floerConformal_add_of_floerOperator_eq_zero
    hasBoundedGeometry_cylindricalWeight hp hpt
    (fun z hz ↦ (hg.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero)
    (fun z hz ↦ (hw.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero) hwF hη
  intro z hz
  rw [← hξ η hc hηr hweak, h hz, Pi.sub_apply, add_sub_cancel]

/-- **Floer pairs of pants converging to a broken pair of pants are eventually glued ones**, given
the uniqueness of the constrained solutions. Let the data, the compact set `K`, the orbits `x`, `x₊`
of the end `q` and `y_r` of the other ends, the maps `u`, `v` and the Floer pairs of pants `w_k`
with gluing parameters `R_k → ∞` be as in
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`:
`w_k → u` in `C¹` locally uniformly on `S`, the translates `w_k(φ'_q(s + 2R_k, t))` converge to `v`
in `C¹` locally uniformly, and the actions of the loops of `w_k` tend to those of `x₊` along `q` and
of `y_r` along every other end `r`. Let `2 < p < ∞`, let `z₀` be a point and `m` a functional with
`m (∂s v z₀) ≠ 0`.

Let `ξ_R ∈ W^{1,p}_0(S)` and `r > 0` be such that for every large `R`, every `η` with `‖η‖ ≤ r` that
satisfies the end constraint and for which `w_R + η`, with `w_R = preglueEnd q x u v R`, solves the
Floer equation in the orthonormal frame almost everywhere is `ξ_R`. Then there are `R'_k` with
`R'_k - R_k → 0` such that, for every large `k`, `w_k = w_{R'_k} + ξ_{R'_k}` at every point of
`S`. Neither the Floer equation for `u` and `v` nor their regularity is assumed: in applications
they enter through the uniqueness of `ξ_R`, as in
`exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular`. -/
theorem exists_tendsto_eventually_eq_preglueEnd_add_continuousValue
    (q : Puncture) {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : ∀ r, Periodic (Je r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKst : ∀ r, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord r z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ q, Periodic (y r) 1) (hyK : ∀ r ≠ q, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) (hv : ContDiff ℝ 2 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ}
    (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r)
    {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p,
      endConstraint q p z₀ m R η = 0 → ‖η‖ ≤ r →
      (∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((η : Lp (V × V × V) p
              (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((η : Lp (V × V × V) p
                (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
      η = ξ R)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0)
    (hwK : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
      (fun t ↦ (w k ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)))
    (hAwy : ∀ r ≠ q, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ R' : ι → ℝ, Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ z ∈ thricePuncturedSphereReal,
        w k z = preglueEnd q x u v (R' k) z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R' k)) z := by
  -- Change `R k` to `R' k = R k + s k / 2`, so as to meet the slice.
  obtain ⟨s, hs, hsm⟩ := exists_tendsto_eventually_end_level_eq hR (fun k ↦ (hw k).continuousOn)
    hwv (hv.differentiable two_ne_zero z₀) hm
  have hR' : Tendsto (fun k ↦ R k + s k / 2) l atTop :=
    hR.atTop_add (by simpa using hs.div_const 2)
  refine ⟨fun k ↦ R k + s k / 2, by simpa using hs.div_const 2, ?_⟩
  have h0 : Tendsto (fun k ↦ ((s k, 0) : ℝ × ℝ)) l (𝓝 0) := hs.prodMk_nhds tendsto_const_nhds
  have hshift (k : ι) (z : ℝ × ℝ) : z + (2 * (R k + s k / 2), 0) = z + (s k, 0) + (2 * R k, 0) := by
    ext <;> simp
    ring
  -- The a priori estimate applies with the parameters `R' k`.
  obtain ⟨hwj, hwlim⟩ :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto
      (fun r ↦ contDiff_uncurry_positiveEndHamiltonian (hH r))
      (fun r ↦ periodic_positiveEndHamiltonian (hHper r)) hW hJe hJeper hK hKW hJet hL hnd q hx
      hxper hxK hxp hxpper hxpK hy hyper hyK (hu.of_le one_le_two) (hv.of_le one_le_two) hvp hκ₀
      hux huy hvx hvxp hR' hw (R₁ := max R₁ 2)
      (fun r k ζ hζ ↦ hwK r k ζ ((le_max_left _ _).trans hζ))
      (fun r k ζ hζ ↦ (ω.floerOperator_eq_zero_iff (fun p y ↦ Je r p.2 y) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H r p.2) (w k ∘ positiveEndChart r) ζ).1
        (floerOperator_comp_positiveEndChart_eq_zero_of_le ω (hHper r)
          ((hH r).of_le (by norm_num)) (hJeq r) (hKst r) ((hw k).of_le (by norm_num)) (hwF k) hζ))
      hAwxp hAwy hwu hdwu
      (by simpa only [hshift, add_zero] using hwv.comp_add_of_tendsto hv.continuous h0)
      (by simpa only [hshift, add_zero] using
        hdwv.comp_add_of_tendsto (hv.continuous_fderiv two_ne_zero) h0) p hpt
  have hxc : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
    ((contDiff_uncurry_positiveEndHamiltonian (hH q)).of_le (by norm_num)) hx
  have hg (k : ι) := contDiffOn_preglueEnd (q := q) hxc hxper hu hv hvp
    (le_max_left 1 (R k + s k / 2))
  have hR1 := hR'.eventually_ge_atTop 1
  have hsmall := eventually_exists_ae_eq_orthonormalJet_and_norm_le
    (f := fun k ↦ w k - preglueEnd q x u v (max 1 (R k + s k / 2)))
    (fun k ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
      (((hw k).of_le (by norm_num)).sub (hg k)))
    ((hwj.and hR1).mono fun k ⟨h, hk⟩ ↦ by simpa only [max_eq_right hk] using h)
    (hwlim.congr' (hR1.mono fun k hk ↦ by simp only [max_eq_right hk])) hr
  -- `w k` is a constrained solution near the pre-glued map, so it is `w_{R' k} + ξ (R' k)`.
  filter_upwards [hsmall, hsm, hR'.eventually hξ, hR1, hR'.eventually_ge_atTop (1 - z₀.1)]
    with k ⟨η, hη, hηr⟩ hk hξk hk1 hkz
  have hgk := hg k
  rw [max_eq_right hk1] at hη hgk
  exact eq_preglueEnd_add_continuousValue_of_ae_eq_orthonormalJet hp hpt hxper hvp
    ((hw k).of_le (by norm_num)) (hwF k) (hgk.of_le one_le_two) hk1 (by linarith) hk hη hηr hξk

/-- **Floer pairs of pants converging to a regular broken pair of pants lie in one glued
one-parameter family.** Let `2 < p < ∞` and `1 ≤ ℓ ≤ ∞`. Let the data on `S`, with `J` of class
`C^ℓ` and the Hamiltonian terms `K_s`, `K_t` of class `C^(ℓ+1)`, bounded in the metric with two
derivatives, agree far out on every end `r` with the structures `J_r(t)` and the Hamiltonians
`H_r`, which are `C³` of period one, with `J_q` of class `C¹`. Let `K` be a compact set
containing the orbits `x`, `x₊` of the end `q` and `y_r` of every other end `r`, near which every
`J_r` is of class `C²`, on which every `J_r` is tamed by `ω`, and in which every one-periodic orbit
of the end Hamiltonians is nondegenerate. Let `u` be a Floer pair of pants of class `C²`
converging to `x` along the end `q` and to `y_r` along every other end `r`, and `v` a Floer cylinder
of class `C³` from `x` to `x₊`, both in `C¹` at the exponential rate `κ₀ > 0`. Let the derivatives
of `u` and `v` and the linearization coefficient along `v` be bounded, and let the jet of `∂s v` be
in `Lᵖ`. Suppose that `u` is regular and rigid, `D_u` having a bounded right inverse and zero
kernel, and that `v` is regular of index one, `D_v` having a bounded right inverse and a
one-dimensional kernel. Let `z₀` be a point and `m` a functional with `m (∂s v z₀) ≠ 0`.

Then there are a constant `C'` and sections `ξ_R ∈ W^{1,p}_0(S)` with the following properties.

* For large `R`, `ξ_R` depends continuously on `R` in `W^{1,p}_0(S)`.
* For every large `R`, `ξ_R` satisfies the end constraint of `m` at `z₀`, `‖ξ_R‖ ≤ C' e^{-κ₀ R}`,
  and `w_R + ξ_R`, with `w_R = preglueEnd q x u v R`, is of class `C^ℓ` and solves the Floer
  equation on `S`.
* If Floer pairs of pants `w_k` of class `C³`, whose far ends lie in `K`, converge to `(u, v)` with
  gluing parameters `R_k → ∞`, as in `exists_tendsto_eventually_eq_preglueEnd_add_continuousValue`,
  then there are `R'_k` with `R'_k - R_k → 0` such that `w_k = w_{R'_k} + ξ_{R'_k}` on `S` for every
  large `k`.

The family does not depend on the sequence. -/
theorem exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (q : Puncture) {H : Puncture → ℝ → V → ℝ}
    (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeper : ∀ r, Periodic (Je r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKst : ∀ r, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord r z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ q, Periodic (y r) 1) (hyK : ∀ r ≠ q, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = ⊥)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker = 1)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) p StripSobolev.stripMeasure)
    {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ} (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) :
    ∃ (C' : ℝ) (ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p),
      (∃ R₀, ContinuousOn ξ (Ioi R₀)) ∧
      (∀ᶠ R in atTop, endConstraint q p z₀ m R (ξ R) = 0 ∧ ‖ξ R‖ ≤ C' * exp (-(κ₀ * R)) ∧
        ContDiffOn ℝ ℓ (fun z ↦ preglueEnd q x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
            thricePuncturedSphereReal ∧
        ∀ z ∈ thricePuncturedSphereReal,
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (fun z ↦ preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0) ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ},
        Tendsto R l atTop → (∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal) →
        (∀ k, ∀ z ∈ thricePuncturedSphereReal,
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0) →
        (∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K) →
        (∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
          (fun t ↦ (w k ∘ positiveEndChart q) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp))) →
        (∀ r ≠ q, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
          (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)))) →
        TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal →
        TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
          thricePuncturedSphereReal →
        TendstoLocallyUniformly
          (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l →
        TendstoLocallyUniformly
          (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l →
        ∃ R' : ι → ℝ, Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
          ∀ᶠ k in l, ∀ z ∈ thricePuncturedSphereReal,
            w k z = preglueEnd q x u v (R' k) z +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R' k)) z := by
  have hmem {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) := (le_max_left R₁ 2).trans hζ
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  obtain ⟨C', r, ξ, hr, hξc, hξ⟩ :=
    exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add ω hℓ hHper
      ((hH q).of_le (by norm_num)) hJq (hJeper q) (le_max_right R₁ 2)
      (fun ζ hζ ↦ hJeq q ζ (hmem hζ))
      (fun z hz hzR ↦ hKst q z hz ((le_max_left _ _).trans hzR)) hx hxper
      hu huF hv hvp hvF hκ₀
      (hux.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
      (hux.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _)) huB hvB hvBv hp hpt hJℓ hKsℓ hKtℓ
      hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQu hDu hQv hdim hj hm
  refine ⟨C', ξ, hξc, hξ.mono fun R ⟨h0, hn, _, _, hc, hF⟩ ↦ ⟨h0, hn, hc, hF⟩, ?_⟩
  intro ι l _ w R hR hw hwF hwK hAwxp hAwy hwu hdwu hwv hdwv
  exact exists_tendsto_eventually_eq_preglueEnd_add_continuousValue q hH hHper hW hJe hJeper hK hKW
    hJet hL hnd hJeq hKst hx hxper hxK hxp hxpper hxpK hy hyper hyK hu (hv.of_le (by norm_num)) hvp
    hκ₀ hux huy hvx hvxp hp hpt hm hr
    (hξ.mono fun R ⟨_, _, _, huniq, _, _⟩ η h0 hn hF ↦ (huniq η h0 hn).1 hF) hR hw hwF hwK hAwxp
    hAwy hwu hdwu hwv hdwv

end TauCeti.SymplecticForm
