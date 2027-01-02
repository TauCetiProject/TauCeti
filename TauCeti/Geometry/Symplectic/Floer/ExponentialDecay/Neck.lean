/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.SpecificLimits.ShiftDoubling
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Exponential decay along a long Floer neck near a nondegenerate orbit

Let `(V, ω)` be a symplectic vector space, `H : ℝ → V → ℝ` a `C²` Hamiltonian and `x` a
`1`-periodic orbit of its Hamiltonian vector field which is nondegenerate: the propagator of the
linearized equation `ζ' = dX_{H_t}(x(t)) ζ` has no nonzero fixed vector at time `1`. A *neck* is a
finite cylinder `[a, b] × [0, 1]` on which a solution `u` of the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0`, for uniformly tame almost complex structures, stays close to
`x`. Necks appear between the levels of a breaking sequence of Floer trajectories, along the ends of
a pair of pants that is about to break, and in the glued solutions near a broken one.

This file shows that on a neck the energy concentrates exponentially at its two ends, with
constants that depend only on `ω`, `H`, `x` and the tameness constants `c`, `M`, not on the
solution or on the length of the neck. There are `δ > 0` and `κ > 0` such that if the loops of `u`
are `δ`-close to `x` on `[a, b] × [0, 1]`, then for `a ≤ s₁ ≤ s₂ ≤ b`

`E([s₁, s₂]) ≤ 4 E([a, b]) (exp (-κ (b - s₂)) + exp (-κ (s₁ - a)))`,

where `E(I)` is the energy of `u` over `I × [0, 1]`
(`TauCeti.SymplecticForm.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp`).
If moreover `‖∂_s u‖ ≤ L` on the neck, its loops converge to `x` exponentially fast towards the
middle of the neck: for some `κ' > 0` and `C` depending only on the same data,

`‖u(s, t) - x(t)‖ ≤ (C (1 + √E([a, b])) + L) exp (-κ' min (s - a, b - s))`

(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min`). Such estimates control the
middle of the long necks that appear in the compactness and gluing theory of Floer trajectories and
pairs of pants: no energy is lost there, and the loops there are uniformly close to the orbit.

**The proof.** Write `g(s) = A_H(u(s, ·)) - A_H(x)` for the action of the loop at `s` relative to
the orbit. By the energy identity
`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`, `g` is
nondecreasing and the energy over `[s₁, s₂] × [0, 1]` is `g(s₂) - g(s₁)`. Near the nondegenerate
orbit, `|g(s)|` is at most `K` times the energy of the slice at `s`
(`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity`),
with `K` independent of `u`. Integrating this over a step `[s, s + K]` shows that the positive part
of `g` doubles forwards and its negative part doubles backwards, `2 g(s) ≤ g(s + K)` and
`g(s) ≤ 2 g(s + K)` (`TauCeti.two_mul_sub_le_and_sub_le_two_mul_of_abs_sub_le_mul`), and
`TauCeti.sub_le_mul_exp_add_exp_of_two_mul_le` turns this into the
two-sided decay at the rate `κ = log 2 / K`. For the `C⁰` estimate, a slice of small energy in a
short window `[s, s + h]` is uniformly close to `x` by
`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity`, and the
bound on `∂_s u` carries this to the loop at `s`. The window length `h = exp (-κ' d)`, with
`d = min (s - a, b - s)` and `κ' = κ / 3`, balances the two errors.

**Necks of small energy converge in `C¹`.** For a `C³` Hamiltonian, `1`-periodic in time, and a
`1`-periodic family `J_t(x)` of almost complex structures, `C²` and tamed by `ω` on a compact set
`K` containing the image of `u`, a neck whose energy `E` is small decays in `C¹`, with no bound on
`∂ₛu` assumed. Away from the ends, at distance at least a fixed `ρ`,

`‖∂ₛu(s, t)‖ ≤ C √E exp (-κ min (s - a, b - s))`

(`TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`).
On a band `[s - r, s + r]` of small energy, `‖∂ₛu(s, t)‖²` is at most a constant times the energy
of the band, by the mean-value inequality
(`exists_pos_forall_ofReal_norm_fderiv_sq_le_mul_setLIntegral_floerEnergyDensity_of_le` in
`TauCeti.Geometry.Symplectic.Floer.CylindricalEnd`), and the energy of the band decays
exponentially towards the middle of the neck by the first theorem above. The bound on `∂ₛu` in the
middle of the neck then gives the exponential convergence of the loops there
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le`), and the
equation `∂ₜu - X_{H_t}(u) = J_t(u) ∂ₛu`
(`TauCeti.SymplecticForm.norm_fderiv_sub_smulRight_le_of_isComplexLinearMap`) gives the
exponential convergence of the whole derivative to that of the stationary cylinder over `x`:

`‖u(s, t) - x(t)‖ + ‖du(s, t) - dt ⊗ X_{H_t}(x(t))‖ ≤ C exp (-κ min (s - a, b - s))`

(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`).
All constants depend only on `ω`, `H`, `J`, `K` and `x`, not on the solution or the length of the
neck. This is the counterpart along a neck of
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp` at a
cylindrical end: it bounds the distance in `C¹` between a Floer cylinder that is about to break and
the stationary cylinder over the breaking orbit on the neck away from collars of fixed width `ρ` at
its ends, an estimate used in comparing solutions near a broken trajectory with pre-glued maps.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp`:
  the energy in the middle of a neck near a nondegenerate orbit is exponentially small, uniformly
  in the solution and in the length of the neck.
* `TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min`: the loops in the middle of
  such a neck converge to the orbit exponentially fast, given a bound on `∂_s u`.
* `TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`:
  on a neck of small energy `E`, `∂ₛu` decays like `√E` times an exponential towards the middle.
* `TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le`: the loops
  of a neck of small energy converge to the orbit exponentially fast, with no bound on `∂ₛu`
  assumed.
* `TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`:
  a neck of small energy converges to the stationary cylinder over the orbit exponentially fast
  in `C¹`.
* `TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_thin`:
  a family of necks `[c_k - (R_k - T), c_k + (R_k - T)]` that are thin converges to the stationary
  cylinder over the orbit exponentially fast in `C¹`, uniformly in `k`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on exponential decay at nondegenerate orbits and the
  compactness and gluing of Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 4,
  on long cylinders of small energy in the bubbling analysis.
-/

public section

open Set MeasureTheory Function

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {x : ℝ → V}

/-- **The energy on a neck near a nondegenerate orbit concentrates at its ends.** Let `H` be a `C²`
Hamiltonian, `x` a nondegenerate orbit of its Hamiltonian vector field with `x 1 = x 0`, and `c > 0`
and `M` tameness constants. Then there are `δ > 0` and `κ > 0`, depending only on `ω`, `H`, `x`,
`c` and `M`, with the following property. Let `u` be `C²` on an open set containing
`[a, b] × ℝ`, with `u(s, 1) = u(s, 0)` for `s ∈ [a, b]`, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for almost complex structures
satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there, and `δ`-close to `x` there:
`‖u(s, t) - x(t)‖ ≤ δ`. Then for `a ≤ s₁ ≤ s₂ ≤ b` the energy over `[s₁, s₂] × [0, 1]` is at most
`4 E (exp (-κ (b - s₂)) + exp (-κ (s₁ - a)))`, where `E` is the energy over `[a, b] × [0, 1]`. -/
theorem exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ κ > 0, ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {a b : ℝ}, IsOpen U → ContDiffOn ℝ 2 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      ∀ ⦃s₁ s₂ : ℝ⦄, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
        ∫ z in Icc s₁ s₂ ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
          4 * (∫ z in Icc a b ×ˢ Icc 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) *
            (Real.exp (-(κ * (b - s₂))) + Real.exp (-(κ * (s₁ - a)))) := by
  obtain ⟨δ, hδ, K, hK, hslice⟩ :=
    exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity hH hx hx1 hnd c M hc
  refine ⟨δ, hδ, Real.log 2 / K, div_pos (Real.log_pos one_lt_two) hK,
    fun {u J U a b} hU hu hab hper hJc hJM hfloer hclose s₁ s₂ h₁ h₁₂ h₂ ↦ ?_⟩
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  set g : ℝ → ℝ := fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t)) - ω.hamiltonianAction H x
  have hH1 : ContDiff ℝ 1 (uncurry H) := hH.of_le (by norm_num)
  have hrect {s s' : ℝ} (hs : a ≤ s) (hs' : s' ≤ b) : Icc s s' ×ˢ Icc (0 : ℝ) 1 ⊆ U :=
    fun z hz ↦ hab ⟨⟨hs.trans hz.1.1, hz.1.2.trans hs'⟩, mem_univ _⟩
  -- The energy over a subrectangle is the increase of `g`.
  have henergy {s s' : ℝ} (hs : a ≤ s) (hss' : s ≤ s') (hs' : s' ≤ b) :
      ∫ z in Icc s s' ×ˢ Icc 0 1, e z = g s' - g s := by
    rw [ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub hH1 hU hu hss' (hrect hs hs')
      fun r hr ↦ hper r ⟨hs.trans hr.1, hr.2.trans hs'⟩]
    ring
  have he0 (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc 0 1) : 0 ≤ e z :=
    ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc z hz)) (hfloer z hz)
  have hmono : MonotoneOn g (Icc a b) := fun s hs s' hs' hss' ↦ by
    have h := henergy hs.1 hss' hs'.2
    have : 0 ≤ ∫ z in Icc s s' ×ˢ Icc 0 1, e z :=
      setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
        he0 z ⟨⟨hs.1.trans hz.1.1, hz.1.2.trans hs'.2⟩, hz.2⟩
    linarith
  -- Near `x` the action defect of a loop is at most `K` times the energy of its slice.
  have hg (r : ℝ) (hr : r ∈ Icc a b) : |g r| ≤ K * ∫ t in Icc (0 : ℝ) 1, e (r, t) :=
    hslice hU (hu.of_le (by norm_num)) (fun t ↦ hab ⟨hr, mem_univ t⟩) (hper r hr)
      (fun t ht ↦ hJc _ ⟨hr, ht⟩) (fun t ht ↦ hJM _ ⟨hr, ht⟩) (fun t ht ↦ hfloer _ ⟨hr, ht⟩)
      fun t ht ↦ hclose _ ⟨hr, ht⟩
  -- Hence the positive part of `g` doubles forwards and its negative part doubles backwards.
  have hstep (s : ℝ) (hs : a ≤ s) (hsK : s + K ≤ b) :
      2 * g s ≤ g (s + K) ∧ g s ≤ 2 * g (s + K) := by
    obtain ⟨hint, heq⟩ := ω.integrableOn_and_integral_setIntegral_floerEnergyDensity_eq hH1 hU hu
      (by linarith : s ≤ s + K) (hrect hs hsK) fun r hr ↦ hper r ⟨hs.trans hr.1, hr.2.trans hsK⟩
    simpa only [sub_zero] using two_mul_sub_le_and_sub_le_two_mul_of_abs_sub_le_mul (a₀ := 0)
      (σ := fun r ↦ ∫ t in Icc (0 : ℝ) 1, e (r, t)) hK.le (hmono.mono (Icc_subset_Icc hs hsK))
      (fun r hr ↦ by simpa only [sub_zero] using hg r ⟨hs.trans hr.1, hr.2.trans hsK⟩) hint
      (heq.trans (by simp only [g]; ring))
  have hab' : a ≤ b := h₁.trans (h₁₂.trans h₂)
  rw [henergy h₁ h₁₂ h₂, henergy le_rfl hab' le_rfl]
  exact sub_le_mul_exp_add_exp_of_two_mul_le hmono hstep h₁ h₁₂ h₂

/-- The bound of `TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min` at distance
`d < 1` from an end follows from the closeness `δ` alone, once `C ≥ δ exp κ`. -/
private theorem le_mul_exp_neg_of_lt_one {δ κ d C E L : ℝ} (hδ : 0 ≤ δ) (hκ : 0 < κ) (hd1 : d < 1)
    (hC : δ * Real.exp κ ≤ C) (hL : 0 ≤ L) :
    δ ≤ (C * (1 + √E) + L) * Real.exp (-(κ * d)) := by
  have hκd : 1 ≤ Real.exp κ * Real.exp (-(κ * d)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ δ * Real.exp κ).trans hC
  calc δ ≤ δ * Real.exp κ * Real.exp (-(κ * d)) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right hδ hκd
    _ ≤ (C * (1 + √E) + L) * Real.exp (-(κ * d)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg E]) (Real.exp_pos _).le

/-- In the proof of `TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min`: the energy
bound of a window `[s, s + h] ⊆ [a, b]` with `h = exp (-κ₀ d / 3) ≤ 1`, where `d ≤ s - a` and
`d ≤ b - s`, gives `W / h ≤ 4 (exp κ₀ + 1) E h²`. -/
private theorem div_le_mul_sq_of_le_mul_exp_add_exp {W E κ₀ a b s d h : ℝ} (hκ₀ : 0 < κ₀)
    (hE : 0 ≤ E) (hda : d ≤ s - a) (hdb : d ≤ b - s) (hh : h = Real.exp (-(κ₀ / 3 * d)))
    (hh1 : h ≤ 1)
    (hW : W ≤ 4 * E * (Real.exp (-(κ₀ * (b - (s + h)))) + Real.exp (-(κ₀ * (s - a))))) :
    W / h ≤ 4 * (Real.exp κ₀ + 1) * E * h ^ 2 := by
  have hh0 : 0 < h := hh ▸ Real.exp_pos _
  have hh3 : h ^ 3 = Real.exp (-(κ₀ * d)) := by
    rw [hh, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h₁ : Real.exp (-(κ₀ * (b - (s + h)))) ≤ Real.exp κ₀ * h ^ 3 := by
    rw [hh3, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have h₂ : Real.exp (-(κ₀ * (s - a))) ≤ h ^ 3 := by
    rw [hh3, Real.exp_le_exp]
    nlinarith
  rw [div_le_iff₀ hh0]
  refine hW.trans ?_
  nlinarith

/-- **The loops on a neck near a nondegenerate orbit converge to it exponentially.** Let `H`, `x`,
`c` and `M` be as in
`TauCeti.SymplecticForm.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp`. Then
there are `δ > 0`, `κ > 0` and `C`, depending only on `ω`, `H`, `x`, `c` and `M`, with the
following property. Let `u` be a `C²` solution of the Floer equation on `[a, b] × [0, 1]` which is
`δ`-close to `x` there, under the hypotheses of that theorem, and suppose that `‖∂_s u‖ ≤ L` there.
Then for `s ∈ [a, b]` and `t ∈ [0, 1]`

`‖u(s, t) - x(t)‖ ≤ (C (1 + √E) + L) exp (-κ min (s - a, b - s))`,

where `E` is the energy of `u` over `[a, b] × [0, 1]`. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_min
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ κ > 0, ∃ C, ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {a b L : ℝ}, IsOpen U → ContDiffOn ℝ 2 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤
        (C * (1 + √(∫ z in Icc a b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)) + L) *
          Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨δ₁, hδ₁, κ₀, hκ₀, hdecay⟩ :=
    exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp hH hx hx1 hnd c M hc
  obtain ⟨δ₂, hδ₂, K, hK, hwin⟩ :=
    exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity hH hx hx1 hnd c M hc
  set δ := min δ₁ δ₂
  set κ := κ₀ / 3
  set C := max (δ * Real.exp κ) (K * √(4 * (Real.exp κ₀ + 1)))
  refine ⟨δ, lt_min hδ₁ hδ₂, κ, by positivity, C,
    fun {u J U a b L} hU hu hab hper hJc hJM hfloer hclose hL s hs t ht ↦ ?_⟩
  set E := ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z
  set d := min (s - a) (b - s)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (s, t) ⟨hs, ht⟩)
  have hκ : 0 < κ := by positivity
  have hd : 0 ≤ d := le_min (sub_nonneg.2 hs.1) (sub_nonneg.2 hs.2)
  have hda : d ≤ s - a := min_le_left _ _
  have hdb : d ≤ b - s := min_le_right _ _
  set h := Real.exp (-(κ * d)) with hhdef
  have hh : 0 < h := Real.exp_pos _
  have hE0 : 0 ≤ E := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc z hz)) (hfloer z hz)
  rcases lt_or_ge (b - s) 1 with hshort | hlong
  · -- Near the right end the closeness to `x` already gives the bound.
    exact (hclose (s, t) ⟨hs, ht⟩).trans (le_mul_exp_neg_of_lt_one (lt_min hδ₁ hδ₂).le hκ
      (by linarith) (le_max_left _ _) hL0)
  -- Otherwise use the energy of the window `[s, s + h]`, `h ≤ 1`.
  have hh1 : h ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ.le hd))
  have hwab : Icc s (s + h) ⊆ Icc a b := Icc_subset_Icc hs.1 (by linarith)
  have hwin' := div_le_mul_sq_of_le_mul_exp_add_exp hκ₀ hE0 hda hdb hhdef hh1
    (hdecay hU hu hab hper hJc hJM hfloer (fun z hz ↦ (hclose z hz).trans (min_le_left _ _))
      hs.1 (by linarith) (by linarith))
  have hw (z : ℝ × ℝ) (hz : z ∈ Icc s (s + h) ×ˢ Icc 0 1) : z ∈ Icc a b ×ˢ Icc 0 1 :=
    ⟨hwab hz.1, hz.2⟩
  refine (hwin hU (hu.of_le (by norm_num)) ((prod_mono hwab le_rfl).trans hab) hh
    (fun r hr ↦ hper r (hwab hr)) (fun z hz ↦ hJc z (hw z hz)) (fun z hz ↦ hJM z (hw z hz))
    (fun z hz ↦ hfloer z (hw z hz)) (fun z hz ↦ (hclose z (hw z hz)).trans (min_le_right _ _))
    (fun z hz ↦ hL z (hw z hz)) t ht).trans ?_
  calc _ ≤ L * h + K * √(4 * (Real.exp κ₀ + 1) * E * h ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hwin') hK) _
    _ = (L + K * √(4 * (Real.exp κ₀ + 1)) * √E) * h := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
        ring
    _ ≤ (C * (1 + √E) + L) * h := by
        refine mul_le_mul_of_nonneg_right ?_ hh.le
        have hC : 0 ≤ C := le_max_of_le_left (by positivity)
        have h₁ := mul_le_mul_of_nonneg_right (le_max_right _ _ : K * √(4 * (Real.exp κ₀ + 1)) ≤ C)
          (Real.sqrt_nonneg E)
        nlinarith

end TauCeti.SymplecticForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V} {x : ℝ → V}

/-- In the proof of
`TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`: the
energy bound of a band `[s - r, s + r] ⊆ [a, b]`, in terms of the distance `d` from `s` to the ends,
`W ≤ 8 exp (κ r) E exp (-κ d)`. -/
private theorem le_mul_exp_min_of_le_mul_exp_add_exp {W E κ a b s r : ℝ} (hκ : 0 ≤ κ)
    (hE : 0 ≤ E)
    (hW : W ≤ 4 * E * (Real.exp (-(κ * (b - (s + r)))) + Real.exp (-(κ * (s - r - a))))) :
    W ≤ 8 * Real.exp (κ * r) * E * Real.exp (-(κ * min (s - a) (b - s))) := by
  have h₁ : Real.exp (-(κ * (b - (s + r)))) ≤
      Real.exp (κ * r) * Real.exp (-(κ * min (s - a) (b - s))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [min_le_right (s - a) (b - s)]
  have h₂ : Real.exp (-(κ * (s - r - a))) ≤
      Real.exp (κ * r) * Real.exp (-(κ * min (s - a) (b - s))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [min_le_left (s - a) (b - s)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hE, mul_le_mul_of_nonneg_left h₂ hE]

/-- If `y ≥ 0` and `y² ≤ C E exp (-κ d)` with `C, E ≥ 0`, then `y ≤ √C √E exp (-(κ / 2) d)`. -/
private theorem le_sqrt_mul_sqrt_mul_exp_of_sq_le {y C E κ d : ℝ} (hy : 0 ≤ y) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (h : y ^ 2 ≤ C * E * Real.exp (-(κ * d))) :
    y ≤ √C * √E * Real.exp (-(κ / 2 * d)) := by
  have hexp : (√C * √E * Real.exp (-(κ / 2 * d))) ^ 2 = C * E * Real.exp (-(κ * d)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hE, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  exact (pow_le_pow_iff_left₀ hy (by positivity) two_ne_zero).1 (h.trans_eq hexp.symm)

/-- **`∂ₛu` decays exponentially towards the middle of a neck.** Let `H` be a `C³`, `1`-periodic
Hamiltonian and `J_t(x)` a `1`-periodic family of almost complex structures, `C²` on an open set
`W ⊆ ℝ × V` containing `ℝ × K` for a compact `K ⊆ V`, and tamed by `ω` on `ℝ × K`, and let `x` be
an orbit of the Hamiltonian vector field with `x 1 = x 0` which is nondegenerate: the propagator of
`ζ' = dX_{H_t}(x(t)) ζ` has no nonzero fixed vector at time `1`. Then there are `δ > 0`, `ρ > 0`,
`κ > 0` and `C`, depending only on these data, with the following property. Let `u` be `C³` on an
open set containing `[a, b] × ℝ`, with `1`-periodic loops `t ↦ u(s, t)` in `K` for `s ∈ [a, b]`,
solving the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]`,
`δ`-close to `x` there, and of energy `E ≤ δ` over `[a, b] × [0, 1]`. Then for `s ∈ [a + ρ, b - ρ]`
and every `t`

`‖∂ₛu(s, t)‖ ≤ C √E exp (-κ min (s - a, b - s))`. -/
theorem exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → V⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContDiffOn ℝ 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ K) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t, ‖fderiv ℝ u (s, t) (1, 0)‖ ≤
        C * √(∫ z in Icc a b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) *
          Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hK
    (hJ.continuousOn.mono hKW) hJper hJt
  -- The energy of a neck decays exponentially towards its middle, at a rate `κ`.
  obtain ⟨δ₁, hδ₁, κ, hκ, hdecay⟩ :=
    exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp (hH.of_le (by norm_num))
      hx hx1 hnd c M hc
  -- On a band of width `r` and energy at most `ε`, `‖∂ₛu‖²` is at most `C₁` times the energy.
  obtain ⟨r, hr, ε, hε, C₁, hband⟩ :=
    exists_pos_forall_ofReal_norm_fderiv_sq_le_mul_setLIntegral_floerEnergyDensity_of_le hH hHper
      hW hJ hJper hK hKW hJt
  set C₂ := max C₁ 0 * (8 * Real.exp (κ * r))
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, 2 * r, by positivity, κ / 2, by positivity, √C₂,
    fun u U a b hU hu hab hper huK hfloer hclose hE s hs t ↦ ?_⟩
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  set E := ∫ z in Icc a b ×ˢ Icc 0 1, e z
  set d := min (s - a) (b - s)
  have hJc (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc 0 1) (v : V) :
      c * ‖v‖ ^ 2 ≤ ω v (J z.2 (u z) v) := (hcM _ _ (huK z.1 hz.1 z.2) v).1
  have he0 (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc 0 1) : 0 ≤ e z :=
    ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc z hz)) (hfloer z hz)
  have hint : IntegrableOn e (Icc a b ×ˢ Icc 0 1) :=
    ω.integrableOn_floerEnergyDensity hU (hu.of_le (by norm_num)) contDiffOn_const
      (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))).contDiffOn
      (isCompact_Icc.prod isCompact_Icc) ((prod_mono le_rfl (subset_univ _)).trans hab)
  have hE0 : 0 ≤ E := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) he0
  -- The band `[s - r, s + r]` lies in the open neck `(a, b)`.
  have hwin : Icc (s - r) (s + r) ⊆ Ioo a b := fun σ hσ ↦
    ⟨by linarith [hσ.1, hs.1], by linarith [hσ.2, hs.2]⟩
  have hwab : Icc (s - r) (s + r) ×ˢ Icc (0 : ℝ) 1 ⊆ Icc a b ×ˢ Icc 0 1 :=
    prod_mono (hwin.trans Ioo_subset_Icc_self) le_rfl
  -- The energy `Wb` of the band is at most `E` and, by the decay of the energy, at most
  -- `8 exp (κ r) E exp (-κ d)`.
  set Wb := ∫ z in Icc (s - r) (s + r) ×ˢ Icc 0 1, e z
  have hW0 : 0 ≤ Wb := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ he0 z (hwab hz)
  have hWE : Wb ≤ E := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) he0)
    (Filter.Eventually.of_forall hwab)
  have hWdecay := le_mul_exp_min_of_le_mul_exp_add_exp hκ.le hE0
    (hdecay (J := fun z ↦ J z.2 (u z)) hU (hu.of_le (by norm_num)) hab
      (fun σ hσ ↦ by simpa using hper σ hσ 0) hJc
      (fun z hz v ↦ (hcM _ _ (huK z.1 hz.1 z.2) v).2) hfloer
      (fun z hz ↦ (hclose z hz).trans (min_le_left _ _)) (s₁ := s - r) (s₂ := s + r)
      (by linarith [hs.1]) (by linarith) (by linarith [hs.2]))
  -- The band has energy at most `ε`, so `‖∂ₛu(s, t)‖² ≤ C₁ Wb`.
  have hWlin : ∫⁻ z in Icc (s - r) (s + r) ×ˢ Icc 0 1, ENNReal.ofReal (e z) =
      ENNReal.ofReal Wb :=
    (ofReal_integral_eq_lintegral_ofReal (hint.mono_set hwab)
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
        fun z hz ↦ he0 z (hwab hz))).symm
  have hpt : ‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 ≤ max C₁ 0 * Wb := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (le_max_right _ _),
      ← hWlin]
    refine (hband (z := (s, t)) (isOpen_Ioo (a := a) (b := b)) hwin
      (hu.mono ((prod_mono Ioo_subset_Icc_self le_rfl).trans hab))
      (fun σ hσ ↦ hper σ (Ioo_subset_Icc_self hσ)) (fun σ hσ ↦ huK σ (Ioo_subset_Icc_self hσ))
      (fun z hz ↦ hfloer z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
      (hWlin.trans_le (ENNReal.ofReal_le_ofReal (hWE.trans (hE.trans (min_le_right _ _)))))).trans
      ?_
    gcongr
    exact le_max_left _ _
  refine le_sqrt_mul_sqrt_mul_exp_of_sq_le (norm_nonneg _) (by positivity) hE0 ?_
  calc _ ≤ max C₁ 0 * Wb := hpt
    _ ≤ max C₁ 0 * (8 * Real.exp (κ * r) * E * Real.exp (-(κ * d))) :=
      mul_le_mul_of_nonneg_left hWdecay (le_max_right _ _)
    _ = C₂ * E * Real.exp (-(κ * d)) := by ring

/-- In the proof of
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le`: a bound in
terms of the distance from `s` to the ends of `[a + ρ, b - ρ]` gives one in terms of the distance
to the ends of `[a, b]`, at the cost of the factor `exp (κ ρ)`, and `C (1 + √E)` is at most
`max C 0 (1 + √δ)` when `E ≤ δ`. -/
private theorem add_mul_exp_min_sub_le_mul_exp_mul_exp_min {C E δ L κ ρ a b s : ℝ}
    (hEδ : E ≤ δ) :
    (C * (1 + √E) + L) * Real.exp (-(κ * min (s - (a + ρ)) (b - ρ - s))) ≤
      (max C 0 * (1 + √δ) + L) * Real.exp (κ * ρ) * Real.exp (-(κ * min (s - a) (b - s))) := by
  have hmin : min (s - (a + ρ)) (b - ρ - s) = min (s - a) (b - s) - ρ := by
    rw [← min_sub_sub_right]
    ring_nf
  rw [hmin, show -(κ * (min (s - a) (b - s) - ρ)) = κ * ρ + -(κ * min (s - a) (b - s)) by ring,
    Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have hC : C * (1 + √E) ≤ max C 0 * (1 + √δ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by gcongr) (le_max_right _ _))
  linarith

/-- **On a neck of small energy the loops converge to the orbit exponentially.** Under the
hypotheses of
`TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`,
there are `δ > 0`, `ρ > 0`, `κ > 0` and `C`, depending only on `ω`, `H`, `J`, `K` and `x`, with
the following property. Let `u` be a `C³` solution of the Floer equation on `[a, b] × [0, 1]`, with
`1`-periodic loops in `K`, which is `δ`-close to `x` there and has energy at most `δ` over
`[a, b] × [0, 1]`. Then for `s ∈ [a + ρ, b - ρ]` and `t ∈ [0, 1]`

`‖u(s, t) - x(t)‖ ≤ C exp (-κ min (s - a, b - s))`.

Unlike `TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min`, no bound on `∂ₛu` is
assumed: the small energy of the neck supplies one away from its ends. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → V⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContDiffOn ℝ 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ K) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hK
    (hJ.continuousOn.mono hKW) hJper hJt
  -- In the middle `[a + ρ, b - ρ]` of the neck, `∂ₛu` is at most `C₁ √E`.
  obtain ⟨δ₁, hδ₁, ρ, hρ, κ₁, hκ₁, C₁, hderiv⟩ :=
    exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min hH hHper hW hJ hJper hK
      hKW hJt hx hx1 hnd
  -- Given that bound, the loops of the middle converge to `x` at a rate `κ`.
  obtain ⟨δ₂, hδ₂, κ, hκ, C₂, hloop⟩ :=
    exists_pos_forall_norm_sub_le_mul_exp_min (hH.of_le (by norm_num)) hx hx1 hnd c M hc
  set δ := min δ₁ δ₂
  set L := max C₁ 0 * √δ
  refine ⟨δ, lt_min hδ₁ hδ₂, ρ, hρ, κ, hκ, (max C₂ 0 * (1 + √δ) + L) * Real.exp (κ * ρ),
    fun u U a b hU hu hab hper huK hfloer hclose hE s hs t ht ↦ ?_⟩
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  have hsub : Icc (a + ρ) (b - ρ) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have hsub' : Icc (a + ρ) (b - ρ) ×ˢ Icc (0 : ℝ) 1 ⊆ Icc a b ×ˢ Icc 0 1 := prod_mono hsub le_rfl
  have hJc (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc 0 1) (v : V) :
      c * ‖v‖ ^ 2 ≤ ω v (J z.2 (u z) v) := (hcM _ _ (huK z.1 hz.1 z.2) v).1
  have he0 (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc 0 1) : 0 ≤ e z :=
    ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc z hz)) (hfloer z hz)
  have hEδ : ∫ z in Icc a b ×ˢ Icc 0 1, e z ≤ δ :=
    le_min (hE.trans (min_le_left _ _)) (hE.trans (min_le_right _ _))
  -- The energy of the middle is at most `δ`.
  have hint : IntegrableOn e (Icc a b ×ˢ Icc 0 1) :=
    ω.integrableOn_floerEnergyDensity hU (hu.of_le (by norm_num)) contDiffOn_const
      (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))).contDiffOn
      (isCompact_Icc.prod isCompact_Icc) ((prod_mono le_rfl (subset_univ _)).trans hab)
  have hE' : ∫ z in Icc (a + ρ) (b - ρ) ×ˢ Icc 0 1, e z ≤ δ :=
    (setIntegral_mono_set hint
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) he0)
      (Filter.Eventually.of_forall hsub')).trans hEδ
  -- The bound `L` on `∂ₛu` over the middle.
  have hdu (z : ℝ × ℝ) (hz : z ∈ Icc (a + ρ) (b - ρ) ×ˢ Icc 0 1) : ‖fderiv ℝ u z (1, 0)‖ ≤ L := by
    refine (hderiv hU hu hab hper huK hfloer (fun z hz ↦ (hclose z hz).trans (min_le_left _ _))
      (hE.trans (min_le_left _ _)) z.1 hz.1 z.2).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (Real.sqrt_le_sqrt hEδ) (Real.sqrt_nonneg _) (le_max_right _ _)) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)))
    exact mul_nonneg hκ₁.le (le_min (by linarith [hz.1.1]) (by linarith [hz.1.2]))
  refine (hloop (J := fun z ↦ J z.2 (u z)) (L := L) hU (hu.of_le (by norm_num))
    ((prod_mono hsub le_rfl).trans hab) (fun σ hσ ↦ by simpa using hper σ (hsub hσ) 0)
    (fun z hz v ↦ hJc z (hsub' hz) v) (fun z hz v ↦ (hcM _ _ (huK z.1 (hsub hz.1) z.2) v).2)
    (fun z hz ↦ hfloer z (hsub' hz)) (fun z hz ↦ (hclose z (hsub' hz)).trans (min_le_right _ _))
    hdu s hs t ht).trans ?_
  -- Pass from the distance to the ends of the middle to the distance to the ends of the neck.
  exact add_mul_exp_min_sub_le_mul_exp_mul_exp_min hE'

/-- **A neck near a nondegenerate orbit converges to it exponentially in `C¹`.** Under the
hypotheses of
`TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`,
there are `δ > 0`, `ρ > 0`, `κ > 0` and `C`, depending only on `ω`, `H`, `J`, `K` and `x`, with
the following property. Let `u` be a `C³` solution of the Floer equation on `[a, b] × [0, 1]`, with
`1`-periodic loops in `K`, which is `δ`-close to `x` there and has energy at most `δ` over
`[a, b] × [0, 1]`. Then for `s ∈ [a + ρ, b - ρ]` and `t ∈ [0, 1]`

`‖u(s, t) - x(t)‖ + ‖du(s, t) - dt ⊗ X_{H_t}(x(t))‖ ≤ C exp (-κ min (s - a, b - s))`,

where `dt ⊗ X_{H_t}(x(t))`, the map `(σ, τ) ↦ τ X_{H_t}(x(t))`, is the derivative of the stationary
cylinder `(s, t) ↦ x(t)`. This is the neck counterpart of
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp` at a
cylindrical end, with constants that do not depend on the solution or the length of the neck. -/
theorem exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → V⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContDiffOn ℝ 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ K) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨_, -, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hK
    (hJ.continuousOn.mono hKW) hJper hJt
  -- `∂ₛu` and `u - x` decay exponentially in the middle of the neck.
  obtain ⟨δ₁, hδ₁, ρ₁, hρ₁, κ₁, hκ₁, C₁, hderiv⟩ :=
    exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min hH hHper hW hJ hJper hK
      hKW hJt hx hx1 hnd
  obtain ⟨δ₂, hδ₂, ρ₂, -, κ₂, hκ₂, C₂, hloop⟩ :=
    exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le hH hHper hW hJ hJper hK hKW hJt hx
      hx1 hnd
  -- A Lipschitz constant for every `X_{H_t}` on `K` and the orbit.
  obtain ⟨Lx, hLx⟩ := ω.exists_forall_lipschitzOnWith_hamiltonianVectorField
    (hH.of_le (by norm_num)) hHper (hK.union (isCompact_Icc.image
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt))).isBounded
  set δ := min δ₁ δ₂
  set κ := min κ₁ κ₂
  set L := max C₁ 0 * √δ
  refine ⟨δ, lt_min hδ₁ hδ₂, max ρ₁ ρ₂, lt_max_of_lt_left hρ₁, κ, lt_min hκ₁ hκ₂,
    (1 + Lx) * max C₂ 0 + (1 + max M 0) * L,
    fun u U a b hU hu hab hper huK hfloer hclose hE s hs t ht ↦ ?_⟩
  set d := min (s - a) (b - s)
  have hs₁ : s ∈ Icc (a + ρ₁) (b - ρ₁) :=
    ⟨by linarith [hs.1, le_max_left ρ₁ ρ₂], by linarith [hs.2, le_max_left ρ₁ ρ₂]⟩
  have hs₂ : s ∈ Icc (a + ρ₂) (b - ρ₂) :=
    ⟨by linarith [hs.1, le_max_right ρ₁ ρ₂], by linarith [hs.2, le_max_right ρ₁ ρ₂]⟩
  have hsab : s ∈ Icc a b := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hexp (κ' : ℝ) (hκ' : κ ≤ κ') : Real.exp (-(κ' * d)) ≤ Real.exp (-(κ * d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hκ'
      (le_min (by linarith [hs₁.1]) (by linarith [hs₁.2]))))
  have hEδ := le_min (hE.trans (min_le_left δ₁ δ₂)) (hE.trans (min_le_right δ₁ δ₂))
  have hu₁ : ‖fderiv ℝ u (s, t) (1, 0)‖ ≤ L * Real.exp (-(κ * d)) :=
    (hderiv hU hu hab hper huK hfloer (fun z hz ↦ (hclose z hz).trans (min_le_left _ _))
      (hE.trans (min_le_left _ _)) s hs₁ t).trans (mul_le_mul
        (mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt hEδ) (Real.sqrt_nonneg _)
          (le_max_right _ _)) (hexp κ₁ (min_le_left _ _)) (Real.exp_pos _).le (by positivity))
  have hu₂ : ‖u (s, t) - x t‖ ≤ max C₂ 0 * Real.exp (-(κ * d)) :=
    (hloop hU hu hab hper huK hfloer (fun z hz ↦ (hclose z hz).trans (min_le_right _ _))
      (hE.trans (min_le_right _ _)) s hs₂ t ht).trans (mul_le_mul (le_max_left _ _)
        (hexp κ₂ (min_le_right _ _)) (Real.exp_pos _).le (le_max_right _ _))
  -- The Floer equation bounds `du - dt ⊗ X_{H_t}(x(t))` by `∂ₛu` and `u - x`.
  have hD := norm_fderiv_sub_smulRight_le_of_isComplexLinearMap (z := (s, t))
    (hfloer (s, t) ⟨hsab, ht⟩) (fun v ↦ (hcM t _ (huK s hsab t) v).2) (hLx t)
    (Or.inl (huK s hsab t)) (Or.inr (mem_image_of_mem x ht))
  have : (0 : ℝ) ≤ Lx := Lx.coe_nonneg
  calc _ ≤ ‖u (s, t) - x t‖ +
        ((1 + max M 0) * ‖fderiv ℝ u (s, t) (1, 0)‖ + Lx * ‖u (s, t) - x t‖) := by
        refine add_le_add le_rfl (hD.trans ?_)
        gcongr
        exact le_max_left _ _
    _ = (1 + Lx) * ‖u (s, t) - x t‖ + (1 + max M 0) * ‖fderiv ℝ u (s, t) (1, 0)‖ := by ring
    _ ≤ (1 + Lx) * (max C₂ 0 * Real.exp (-(κ * d))) +
        (1 + max M 0) * (L * Real.exp (-(κ * d))) := by gcongr
    _ = _ := by ring

/-- **A family of thin necks converges to the orbit uniformly.** Let `H`, `J`, `K` and the orbit `x`
be as in
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let `U_k` be open sets of heights and `w_k` maps, for large `k` `C³` with loops of period one in `K`
on `U_k × ℝ`, which solve the Floer equation on `U_k × [0, 1]`, and let `c_k` and `R_k` be such that
for every `δ > 0` there is `T` for which, for all large `k`, the neck
`[c_k - (R_k - T), c_k + (R_k - T)]` lies in `U_k`, and there `w_k` is `δ`-close to `x` and has
energy at most `δ`. Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k`, the
distance of `w_k`, in values and derivatives, to the stationary cylinder over `x` is at most
`C e^{-κ (R_k - |s - c_k|)}` for `|s - c_k| ≤ R_k - ρ` and `t ∈ [0, 1]`. The necks `[T, 2R_k - T]`
are the case `c_k = R_k`, and the necks `[-(R_k - T), R_k - T]` the case `c_k = 0`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    {ι : Type*} {l : Filter ι} (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    {w : ι → ℝ × ℝ → V} {c R : ι → ℝ} {U : ι → Set ℝ} (hU : ∀ k, IsOpen (U k))
    (hw : ∀ᶠ k in l, ContDiffOn ℝ 3 (w k) (U k ×ˢ univ))
    (hwper : ∀ᶠ k in l, ∀ s ∈ U k, Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ᶠ k in l, ∀ s ∈ U k, ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ᶠ k in l, ∀ z ∈ U k ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∃ T, ∀ᶠ k in l, Icc (c k - (R k - T)) (c k + (R k - T)) ⊆ U k ∧
      (∀ z ∈ Icc (c k - (R k - T)) (c k + (R k - T)) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (c k - (R k - T)) (c k + (R k - T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, |s - c k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (s, t) - x t‖ + ‖fderiv ℝ (w k) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * (R k - |s - c k|))) := by
  obtain ⟨δ, hδ, ρ, -, κ, hκ, C, hdecay⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hH hHper hW hJ hJper hK
      hKW hJt hx hx1 hnd
  obtain ⟨T, hT⟩ := hneck δ hδ
  refine ⟨max C 0 * Real.exp (κ * T), κ, hκ, max (T + ρ) 0, le_max_right _ _, ?_⟩
  -- On the window `[c_k - (R_k - T), c_k + (R_k - T)]`, whose ends are at distance at least
  -- `R_k - |s - c_k| - T` from `s`.
  filter_upwards [hT, hw, hwper, hwK, hwF] with k ⟨hsub, hclose, hE⟩ hwk hwperk hwKk hwFk s hs t ht
  have hρ := le_max_left (T + ρ) 0
  have habs₁ := neg_abs_le (s - c k)
  have habs₂ := le_abs_self (s - c k)
  have h := (hdecay ((hU k).prod isOpen_univ) hwk (prod_mono_left hsub)
    (fun σ hσ ↦ hwperk σ (hsub hσ)) (fun σ hσ ↦ hwKk σ (hsub hσ))
    (fun z hz ↦ hwFk z ⟨hsub hz.1, hz.2⟩) hclose hE s ⟨by linarith, by linarith⟩ t ht).trans
    (mul_exp_neg_mul_le_max_mul_exp_neg_mul hκ.le (d := R k - |s - c k| - T)
      (le_min (by linarith) (by linarith)))
  rwa [exp_neg_mul_sub, ← mul_assoc] at h

end TauCeti.SymplecticForm
