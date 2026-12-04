/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Exponential decay along a long Floer neck in a symplectic chart of a manifold

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, such as a closed
symplectic manifold, and `H : ℝ → M → ℝ` a Hamiltonian. A *neck* is a finite cylinder
`[a, b] × [0, 1]` on which a solution `u` of the Floer equation

`∂_s u + J (∂_t u - X_{H_t}(u)) = 0`,

for the cylindrical perturbation `K = H_t dt`, stays close to a nondegenerate `1`-periodic orbit.
Necks appear between the levels of a breaking sequence of Floer trajectories, along the ends of a
pair of pants that is about to break, and in the glued solutions near a broken one. For a
symplectic vector space target, `TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck` shows
that the energy on a neck concentrates exponentially at its two ends and that the neck converges
exponentially, in `C¹` when its energy is small, to the stationary cylinder over the orbit towards
its middle, with constants that depend neither on the solution nor on the length of the neck. This
file transfers these estimates to a manifold target, for a neck near an orbit lying in a symplectic
chart.

The chart is a smooth partial diffeomorphism `φ` from `M` onto an open subset of a
finite-dimensional normed space `V` (an inner product space for the small-energy theorems) with a
constant symplectic form `ω₀`, pulling `ω₀` back to `ω` at the points of a set `B ⊆ φ.source`
containing the loops of the neck: a Darboux chart
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`) has this property on its whole source.
The Hamiltonian is read in the chart through a Hamiltonian `H'` on `V` with `H t = H' t ∘ φ` near
every point of `B`, and the almost complex structures through structures `J'` on `V` with
`dφ ∘ J = J' ∘ dφ`. By `TauCeti.Geometry.Symplectic.Floer.Chart`, the coordinate map `φ ∘ u` is
then a Floer solution in `(V, ω₀)` for `H'` and `J'` with the energy density of `u`, so the energy
of `u` over every part of the neck, an intrinsic quantity on `M`, is that of `φ ∘ u`. The orbit `x`
is an orbit of `H'` in `V`, and the closeness of `u` to the orbit is measured in the chart.

The five theorems of the vector-space file transfer, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`. In each, the constants depend only on the chart data, the
orbit and the bounds on the almost complex structures, not on the solution or the length of the
neck, and `E` is the energy of `u` over `[a, b] × [0, 1]`.

* **The energy concentrates at the ends**
  (`IsNondegenerate.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp`): if the
  coordinate loops are `δ`-close to `x` on the neck, then for `a ≤ s₁ ≤ s₂ ≤ b` the energy of `u`
  over `[s₁, s₂] × [0, 1]` is at most `4 E (exp (-κ (b - s₂)) + exp (-κ (s₁ - a)))`. The almost
  complex structures may depend on the domain point, with uniform taming constants in the chart.
* **Exponential `C⁰` convergence** (`IsNondegenerate.exists_pos_forall_norm_sub_le_mul_exp_min`):
  if moreover `‖∂_s (φ ∘ u)‖ ≤ L`, then
  `‖φ (u (s, t)) - x(t)‖ ≤ (C (1 + √E) + L) exp (-κ min (s - a, b - s))`.

For a time-dependent family `J_t(y)`, read in the chart through a `C²` family `J'_t` near the image
of a compact set `B` on which `J_t` is tamed by `ω`, a neck of small energy `E ≤ δ` with loops in
`B` decays in `C¹` without any bound on its derivative being assumed. Away from collars of a fixed
width `ρ` at the ends of the neck:

* `‖∂_s (φ ∘ u)(s, t)‖ ≤ C √E exp (-κ min (s - a, b - s))`
  (`IsNondegenerate.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`);
* `‖φ (u (s, t)) - x(t)‖ ≤ C exp (-κ min (s - a, b - s))`
  (`IsNondegenerate.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le`);
* `‖φ (u (s, t)) - x(t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ X_{H'_t}(x(t))‖ ≤ C exp (-κ min (s - a, b - s))`
  (`IsNondegenerate.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`),
  where `dt ⊗ X_{H'_t}(x(t))` is the derivative of the stationary cylinder over `x`.

These are the neck counterparts in a manifold of the end estimates of
`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Manifold`. On a vector-space target the `C¹`
neck estimate is the a priori input of the comparison between solutions near a broken trajectory
and pre-glued maps (`TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori`); in a closed manifold
it controls, in a symplectic chart around the breaking orbit, the long necks of a sequence of
solutions that breaks.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on exponential decay at nondegenerate orbits and the
  compactness and gluing of Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 4,
  on long cylinders of small energy in the bubbling analysis.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {B : Set M}

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : ℝ → V → ℝ} {x : ℝ → V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I (⊤ : ℕ∞) M] in
/-- The coordinate map of a `Cᵏ` map `u` on an open set `U ⊇ [a, b] × ℝ`, whose loops on `[a, b]`
lie in `B ⊆ φ.source`, is `Cᵏ` on the open set `U ∩ u⁻¹(φ.source) ⊇ [a, b] × ℝ`. -/
private theorem isOpen_and_contDiffOn_comp_and_subset {k : WithTop ℕ∞}
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hk : k ≤ (⊤ : ℕ∞)) {u : ℝ × ℝ → M}
    {U : Set (ℝ × ℝ)} {a b : ℝ} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I k u U)
    (hab : Icc a b ×ˢ univ ⊆ U) (huB : ∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) (hBφ : B ⊆ φ.source) :
    IsOpen (U ∩ u ⁻¹' φ.source) ∧ ContDiffOn ℝ k (φ ∘ u) (U ∩ u ⁻¹' φ.source) ∧
      Icc a b ×ˢ univ ⊆ U ∩ u ⁻¹' φ.source :=
  ⟨hu.continuousOn.isOpen_inter_preimage hU φ.open_source,
    φ.contDiffOn_comp_of_contMDiffOn hk (hu.mono inter_subset_left) fun _ hz ↦ hz.2,
    fun z hz ↦ ⟨hab hz, hBφ (huB z.1 hz.1 z.2)⟩⟩

/-- At a point `z` of an open set on which `u` is `Cⁿ`, with `u z ∈ B ⊆ φ.source`, the coordinate
map `φ ∘ u` has the energy density of `u` for the cylindrical perturbation, and solves the
coordinate Floer equation for the structure `J'` read in the chart wherever `u` solves the Floer
equation for `J`. -/
private theorem floerEnergyDensity_comp_and_isComplexLinearMap (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 1 (uncurry H'))
    (hBφ : B ⊆ φ.source) {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u U) {z : ℝ × ℝ} (hz : z ∈ U) (huz : u z ∈ B) :
    ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ∧
      ∀ {J : AlmostComplexStructure (TangentSpace I (u z))} {J' : AlmostComplexStructure V},
        IsComplexLinearMap J J' (mvfderiv I φ (u z)).toLinearMap →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) J'
          (ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z).toLinearMap := by
  have hum := (hu.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt hn
  have hφx := φ.mdifferentiableAt (by simp) (hBφ huz)
  have hsurj := (φ.bijective_mvfderiv (by simp) (hBφ huz)).surjective
  have hH'z := (hH'.comp (contDiff_prodMk_right z.2)).differentiable one_ne_zero (φ (u z))
  exact ⟨hω.floerEnergyDensity_comp hum hφx hsurj (hφ _ huz) EventuallyEq.rfl (hHH' z.2 _ huz)
      (differentiableAt_const _) hH'z,
    fun hJJ' hfl ↦ (hω.isComplexLinearMap_perturbedFDeriv_comp_iff hum hφx hsurj (hφ _ huz)
      EventuallyEq.rfl (hHH' z.2 _ huz) (differentiableAt_const _) hH'z hJJ').2 hfl⟩

omit [FiniteDimensional ℝ E] in
/-- The energy of `u` over `[a, b] × [0, 1]` is the energy of its coordinate map when the two
energy densities agree there. -/
private theorem setIntegral_floerEnergyDensity_comp {u : ℝ × ℝ → M} {φ : M → V} (a b : ℝ)
    (h : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1,
      ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z =
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z :=
  setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) h

/-- **The energy on a neck in a symplectic chart concentrates at its ends.** Let `φ` be a smooth
partial diffeomorphism from `M` onto an open subset of `V`, pulling the symplectic form `ω₀` back
to the nondegenerate form `ω` at the points of `B ⊆ φ.source`, and let `H'` be a `C²` Hamiltonian
on `V` with `H t = H' t ∘ φ` near every point of `B`. Let `x` be an orbit of the Hamiltonian vector
field of `H'` with `x 1 = x 0` which is nondegenerate: the propagator of
`ζ' = dX_{H'_t}(x(t)) ζ` has no nonzero fixed vector at time `1`. Let `c > 0` and `M'` be
tameness constants. Then there are `δ > 0` and `κ > 0`, depending only on these data, with the
following property. Let `u` be `C²` on an open set containing `[a, b] × ℝ`, with loops
`u(s, ·)` in `B` and `u(s, 1) = u(s, 0)` for `s ∈ [a, b]`, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for structures `J z` whose readings
`J' z` in the chart, `dφ ∘ J z = J' z ∘ dφ`, satisfy `c ‖v‖² ≤ ω₀(v, J' z v)` and
`‖J' z v‖ ≤ M' ‖v‖` there, and `δ`-close to `x` in the chart there:
`‖φ (u (s, t)) - x(t)‖ ≤ δ`. Then for `a ≤ s₁ ≤ s₂ ≤ b` the energy of `u` over
`[s₁, s₂] × [0, 1]` is at most `4 E (exp (-κ (b - s₂)) + exp (-κ (s₁ - a)))`, where `E` is the
energy of `u` over `[a, b] × [0, 1]`. -/
theorem exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 2 (uncurry H'))
    (hBφ : B ⊆ φ.source)
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) (c M' : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ κ > 0, ∀ {u : ℝ × ℝ → M}
      {J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
      {J' : ℝ × ℝ → AlmostComplexStructure V} {U : Set (ℝ × ℝ)} {a b : ℝ},
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) → (∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1,
        IsComplexLinearMap (J z (u z)) (J' z) (mvfderiv I φ (u z)).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω₀ v (J' z v)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, ‖J' z v‖ ≤ M' * ‖v‖) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∀ ⦃s₁ s₂ : ℝ⦄, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
        ∫ z in Icc s₁ s₂ ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
          4 * (∫ z in Icc a b ×ˢ Icc 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) *
            (Real.exp (-(κ * (b - s₂))) + Real.exp (-(κ * (s₁ - a)))) := by
  obtain ⟨δ, hδ, κ, hκ, hdecay⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp
      (ω := ω₀) hH' hx hx1 hnd c M' hc
  refine ⟨δ, hδ, κ, hκ, fun {u J J' U a b} hU hu hab huB hper hJJ' hJc hJM hfloer hclose
    s₁ s₂ h₁ h₁₂ h₂ ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    floerEnergyDensity_comp_and_isComplexLinearMap (n := 2) hω φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  have h := hdecay (u := φ ∘ u) (J := J') hU' hcd hsub (fun s hs ↦ congrArg φ (hper s hs)) hJc
    hJM (fun z hz ↦ (hchart z hz).2 (hJJ' z hz) (hfloer z hz)) hclose h₁ h₁₂ h₂
  rwa [setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1,
    setIntegral_floerEnergyDensity_comp s₁ s₂ fun z hz ↦
      (hchart z ⟨⟨h₁.trans hz.1.1, hz.1.2.trans h₂⟩, hz.2⟩).1] at h

/-- **The loops on a neck in a symplectic chart converge to the orbit exponentially.** Under the
hypotheses of
`IsNondegenerate.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp`,
there are `δ > 0`, `κ > 0` and `C`, depending only on the chart data, `x`, `c` and `M'`, with the
following property. Let `u` be a `C²` solution of the Floer equation on `[a, b] × [0, 1]` which is
`δ`-close to `x` in the chart there, under the hypotheses of that theorem, and suppose that
`‖∂_s (φ ∘ u)‖ ≤ L` there. Then for `s ∈ [a, b]` and `t ∈ [0, 1]`

`‖φ (u (s, t)) - x(t)‖ ≤ (C (1 + √E) + L) exp (-κ min (s - a, b - s))`,

where `E` is the energy of `u` over `[a, b] × [0, 1]`. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_min
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 2 (uncurry H'))
    (hBφ : B ⊆ φ.source)
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) (c M' : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ κ > 0, ∃ C, ∀ {u : ℝ × ℝ → M}
      {J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
      {J' : ℝ × ℝ → AlmostComplexStructure V} {U : Set (ℝ × ℝ)} {a b L : ℝ},
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) → (∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1,
        IsComplexLinearMap (J z (u z)) (J' z) (mvfderiv I φ (u z)).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω₀ v (J' z v)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, ‖J' z v‖ ≤ M' * ‖v‖) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖fderiv ℝ (φ ∘ u) z (1, 0)‖ ≤ L) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (u (s, t)) - x t‖ ≤
        (C * (1 + √(∫ z in Icc a b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)) + L) *
          Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨δ, hδ, κ, hκ, C, hloop⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min
      (ω := ω₀) hH' hx hx1 hnd c M' hc
  refine ⟨δ, hδ, κ, hκ, C, fun {u J J' U a b L} hU hu hab huB hper hJJ' hJc hJM hfloer hclose
    hL s hs t ht ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    floerEnergyDensity_comp_and_isComplexLinearMap (n := 2) hω φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  have h := hloop (u := φ ∘ u) (J := J') hU' hcd hsub (fun s hs ↦ congrArg φ (hper s hs)) hJc
    hJM (fun z hz ↦ (hchart z hz).2 (hJJ' z hz) (hfloer z hz)) hclose hL s hs t ht
  rwa [setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1] at h

end NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : ℝ → V → ℝ}
  {J : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
  {J' : ℝ → V → AlmostComplexStructure V} {W : Set (ℝ × V)} {x : ℝ → V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The data of a time-dependent family `J_t` on `M`, read in a chart through a family `J'_t` near
the image of a compact set `B` on which `J_t` is tamed by `ω`, give the hypotheses of the
small-energy neck estimates for the coordinate maps: `φ(B)` is compact and `J'_t` is tamed by
`ω₀` on it. -/
private theorem isCompact_image_and_tames (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hB : IsCompact B) (hBφ : B ⊆ φ.source)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y)) :
    IsCompact (φ '' B) ∧ ∀ t, ∀ y ∈ φ '' B, ω₀.Tames (J' t y) :=
  ⟨hB.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hBφ),
    fun t _ ↦ hω.tames_of_mem_image φ hφ (hJJ' t) hBφ (hJt t)⟩

/-- **`∂ₛ` of a neck in a symplectic chart decays exponentially towards its middle.** Let `φ` be a
smooth partial diffeomorphism from `M` onto an open subset of `V`, pulling the symplectic form `ω₀`
back to the nondegenerate form `ω` at the points of a compact set `B ⊆ φ.source`. Let `H'` be a
`C³`, `1`-periodic Hamiltonian on `V` with `H t = H' t ∘ φ` near every point of `B`, and let
`J'_t(y)` be a `1`-periodic family of almost complex structures on `V`, `C²` on an open set
`W ⊆ ℝ × V` containing `ℝ × φ(B)`, which reads `J` in the chart:
`dφ_y ∘ J_t(y) = J'_t(φ y) ∘ dφ_y` for `y ∈ B`, with `J_t(y)` tamed by `ω` there. Let `x` be a
nondegenerate orbit of the Hamiltonian vector field of `H'` with `x 1 = x 0`. Then there are
`δ > 0`, `ρ > 0`, `κ > 0` and `C`, depending only on these data, with the following property. Let
`u` be `C³` on an open set containing `[a, b] × ℝ`, with `1`-periodic loops `t ↦ u(s, t)` in `B`
for `s ∈ [a, b]`, solving the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on
`[a, b] × [0, 1]`, `δ`-close to `x` in the chart there, and of energy `E ≤ δ` over
`[a, b] × [0, 1]`. Then for `s ∈ [a + ρ, b - ρ]` and every `t`

`‖∂ₛ(φ ∘ u)(s, t)‖ ≤ C √E exp (-κ min (s - a, b - s))`. -/
theorem exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry H'))
    (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t, ‖fderiv ℝ (φ ∘ u) (s, t) (1, 0)‖ ≤
        C * √(∫ z in Icc a b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) *
          Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨hK, hJ't⟩ := isCompact_image_and_tames hω φ hφ hJJ' hB hBφ hJt
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hderiv⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min
      (ω := ω₀) hH' hH'per hW hJ' hJ'per hK hBW hJ't hx hx1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, C, fun u U a b hU hu hab hper huB hfloer hclose hE s hs t ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    floerEnergyDensity_comp_and_isComplexLinearMap (n := 3) hω φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  have hEq := setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1
  have h := hderiv hU' hcd hsub (fun s hs t ↦ congrArg φ (hper s hs t))
    (fun s hs t ↦ ⟨u (s, t), huB s hs t, rfl⟩)
    (fun z hz ↦ (hchart z hz).2 (hJJ' z.2 _ (huB z.1 hz.1 z.2)) (hfloer z hz)) hclose
    (hEq.trans_le hE) s hs t
  rwa [hEq] at h

/-- **On a neck of small energy in a symplectic chart the loops converge to the orbit
exponentially.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`,
there are `δ > 0`, `ρ > 0`, `κ > 0` and `C`, depending only on the chart data, `J` and `x`, with
the following property. Let `u` be a `C³` solution of the Floer equation on `[a, b] × [0, 1]`, with
`1`-periodic loops in `B`, which is `δ`-close to `x` in the chart there and has energy at most `δ`
over `[a, b] × [0, 1]`. Then for `s ∈ [a + ρ, b - ρ]` and `t ∈ [0, 1]`

`‖φ (u (s, t)) - x(t)‖ ≤ C exp (-κ min (s - a, b - s))`.

No bound on the derivative of `u` is assumed: the small energy of the neck supplies one away from
its ends. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry H'))
    (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖φ (u (s, t)) - x t‖ ≤ C * Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨hK, hJ't⟩ := isCompact_image_and_tames hω φ hφ hJJ' hB hBφ hJt
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hloop⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le
      (ω := ω₀) hH' hH'per hW hJ' hJ'per hK hBW hJ't hx hx1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, C, fun u U a b hU hu hab hper huB hfloer hclose hE ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    floerEnergyDensity_comp_and_isComplexLinearMap (n := 3) hω φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  exact hloop hU' hcd hsub (fun s hs t ↦ congrArg φ (hper s hs t))
    (fun s hs t ↦ ⟨u (s, t), huB s hs t, rfl⟩)
    (fun z hz ↦ (hchart z hz).2 (hJJ' z.2 _ (huB z.1 hz.1 z.2)) (hfloer z hz)) hclose
    ((setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1).trans_le hE)

/-- **A neck of small energy in a symplectic chart converges to the orbit exponentially in
`C¹`.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`,
there are `δ > 0`, `ρ > 0`, `κ > 0` and `C`, depending only on the chart data, `J` and `x`, with
the following property. Let `u` be a `C³` solution of the Floer equation on `[a, b] × [0, 1]`, with
`1`-periodic loops in `B`, which is `δ`-close to `x` in the chart there and has energy at most `δ`
over `[a, b] × [0, 1]`. Then for `s ∈ [a + ρ, b - ρ]` and `t ∈ [0, 1]`

`‖φ (u (s, t)) - x(t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ X_{H'_t}(x(t))‖ ≤ C exp (-κ min (s - a, b - s))`,

where `dt ⊗ X_{H'_t}(x(t))`, the map `(σ, τ) ↦ τ X_{H'_t}(x(t))`, is the derivative of the
stationary cylinder `(s, t) ↦ x(t)`. This is the neck counterpart of
`IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`
at a cylindrical end, with constants that do not depend on the solution or the length of the
neck. -/
theorem exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry H'))
    (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (u (s, t)) - x t‖ +
        ‖fderiv ℝ (φ ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤
          C * Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨hK, hJ't⟩ := isCompact_image_and_tames hω φ hφ hJJ' hB hBφ hJt
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hC1⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min
      (ω := ω₀) hH' hH'per hW hJ' hJ'per hK hBW hJ't hx hx1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, C, fun u U a b hU hu hab hper huB hfloer hclose hE ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    floerEnergyDensity_comp_and_isComplexLinearMap (n := 3) hω φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  exact hC1 hU' hcd hsub (fun s hs t ↦ congrArg φ (hper s hs t))
    (fun s hs t ↦ ⟨u (s, t), huB s hs t, rfl⟩)
    (fun z hz ↦ (hchart z hz).2 (hJJ' z.2 _ (huB z.1 hz.1 z.2)) (hfloer z hz)) hclose
    ((setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1).trans_le hE)

end TauCeti.SmoothTwoForm.IsNondegenerate

end
