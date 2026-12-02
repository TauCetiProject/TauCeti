/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.JointSmooth
public import TauCeti.Analysis.PDE.Vortex.FieldSpace
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.UniformDerivativeDecay
import Mathlib.Data.Fintype.Order
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Analysis.PDE.Vortex.FramedGauge.Moduli
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.PDE.Vortex.FramedGauge.CoefficientDecay

/-!
# Uniform bounds for the normalized plane vortices over compact divisor windows

For lower coefficients `a ∈ ℂᵐ`, `m ≥ 1`, let `P_a` be the monic polynomial with these
coefficients (`TauCeti.Polynomial.monicOfCoeff`), `x_a = TauCeti.Vortex.polynomialVortex P_a` the
plane vortex with zero divisor `P_a`, and `g_a = TauCeti.Vortex.polynomialGauge a` its
end-normalizing polynomial gauge. The normalized vortex `y_a = g_a · x_a` is smooth, and outside a
disc its section is `|α|` times the winding phase `(z / |z|)ᵐ`. Let `x_ref` be a smooth reference
field equal to `(-i m dθ, (z / |z|)ᵐ)` outside a disc (`TauCeti.Vortex.referenceField`).

For one vortex, every derivative of `y_a - x_ref` is `O(exp (-c |z|))` at infinity for every rate
`c < 1 / 2` (`TauCeti.Vortex.isBigO_iteratedFDeriv_sub_referenceField`). This file makes the
constant uniform over every bounded set of coefficients, and so over every compact set of divisors
in `Sym ℂ m`, collisions of zeros included, and over the whole plane:

* `exists_norm_iteratedFDeriv_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded` and
  `exists_norm_iteratedFDeriv_gaugeTransform_sub_referenceField_le_mul_exp_of_isCompact`: for
  every order `n` and rate `0 ≤ c < 1 / 2` there is `K ≥ 0` with
  `‖Dⁿ (y_a - x_ref) (z)‖ ≤ K exp (-c |z|)` for all `a` in the window and all `z ∈ ℂ`.

Since the reference field has bounded derivatives
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_referenceField_apply_le`), the normalized vortices
have uniformly bounded coordinates with all derivatives of bounded order:

* `exists_norm_iteratedFDeriv_gaugeTransform_apply_le_of_isBounded` and
  `exists_norm_iteratedFDeriv_gaugeTransform_apply_le_of_isCompact`: for every order `k` there is
  `B` with `‖Dⁿ (y_a)ᵢ (z)‖ ≤ B` for every coordinate `i`, every `n ≤ k`, every `a` in the window
  and every `z ∈ ℂ`.

The zeroth-order coefficients of the gauge-fixed operator `L_{y_a}` are built from the
coordinates of `y_a`, so these bounds control the coefficients of `L_{y_a}` uniformly over a
compact window of divisors, as elliptic estimates with window-uniform constants require.

The proof splits the plane. On a disc, `(a, z) ↦ y_a z` is jointly smooth
(`TauCeti.Vortex.contDiff_normalizedVortex_uncurry`), so its spatial
derivatives are bounded on the product of the closure of the window with the disc. Outside the
disc, `y_a - x_ref` is the end trivialization `u⁻¹ · y_a - (0, 1)`, `u` the winding phase, with its
section part multiplied by the reference section (`TauCeti.Vortex.sub_referenceField_apply_eq`);
the end trivialization decays uniformly over the window
(`exists_norm_iteratedFDeriv_gaugeTransform_inv_sub_vacuumField_le_mul_exp_of_isBounded`), and the
reference section has bounded derivatives, so the Leibniz rule gives the bound
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_sub_referenceField_le_mul`).

**Joint bounds.** The same splitting bounds the derivatives jointly in the coefficients and the
point. On a disc this is the joint smoothness; outside it, the joint derivatives of the end
trivializations decay uniformly over the window
(`exists_norm_iteratedFDeriv_uncurry_gaugeTransform_inv_sub_vacuumField_le_mul_exp_of_isBounded`),
and the reference section, a function of the point alone, enters through the Leibniz rule. Moving
the divisor along a family of coefficients `σ` over a base then gives a family of plane fields
with bounded derivatives, by the Faà di Bruno bound (`norm_iteratedFDeriv_comp_le`):

* `exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded` and
  `exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isCompact`: for every order `n` there
  is `B` with `‖Dⁿ_{(a, z)} y_a(z)‖ ≤ B` for every `a` in the window and every `z ∈ ℂ`.
* `exists_norm_iteratedFDeriv_normalizedVortex_comp_le`: if `σ : ℂ → ℂᵐ` takes values in the window
  and has derivatives of orders `1` through `k` bounded by `B`, the moving family
  `(w, z) ↦ y_{σ w}(z)` has derivatives of order at most `k` bounded by a constant depending only
  on the window, `k` and `B`.

These are the bounds that make the moving vortex families of Taubes's gluing vary on the vortex
scale after dilation of the normal plane.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Metric Set
open TauCeti.Polynomial
open scoped ContDiff _root_.Polynomial

/-! ### Uniform decay of the normalized vortices -/

/-- **Uniform decay of the normalized vortices over a bounded window of coefficients.** Let
`m ≥ 1`, and for lower coefficients `a ∈ ℂᵐ` let `y_a = g_a · x_a` be the plane vortex whose zero
divisor is the monic polynomial `P_a` with these coefficients, normalized at its end by the
polynomial gauge `g_a`. For every bounded set `S` of coefficients, order `n` and rate
`0 ≤ c < 1 / 2` there is `K ≥ 0` such that `‖Dⁿ (y_a - x_ref) (z)‖ ≤ K exp (-c |z|)` for every
`a ∈ S` and every `z ∈ ℂ`. -/
theorem exists_norm_iteratedFDeriv_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded
    {m : ℕ} (hm : 0 < m) (f : ContDiffBump (0 : ℝ)) {S : Set (Fin m → ℂ)}
    (hS : Bornology.IsBounded S) (n : ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, 0 ≤ K ∧ ∀ a ∈ S, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (gaugeTransform (polynomialGauge a)
          (polynomialVortex (monicOfCoeff a)) - referenceField f m) z‖ ≤
        K * Real.exp (-(c * ‖z‖)) := by
  set y : (Fin m → ℂ) → ℂ → EuclideanSpace ℝ (Fin 4) := fun a ↦
    gaugeTransform (polynomialGauge a) (polynomialVortex (monicOfCoeff a))
  have hY : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦ y p.1 p.2 :=
    by simpa only [normalizedVortex_def] using contDiff_normalizedVortex_uncurry
  -- Outside a disc: the end trivialization decays uniformly, with one constant for all orders
  -- at most `n`.
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_sub_referenceField_le_mul f m n
  choose K R _ h using fun i : Fin (n + 1) ↦
    exists_norm_iteratedFDeriv_gaugeTransform_inv_sub_vacuumField_le_mul_exp_of_isBounded hm hS i
      hc₀ hc
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le K
  obtain ⟨R₁, hR₁⟩ := Finite.exists_le R
  set R₂ := max (f.rOut + 1) R₁
  -- On the disc of radius `R₂`: joint smoothness in the coefficients and the point.
  have hYr : ContDiff ℝ ∞ (Function.uncurry fun a ↦ y a - referenceField f m) :=
    hY.sub ((contDiff_referenceField f m).comp contDiff_snd)
  have hYn : ContDiffOn ℝ n (Function.uncurry fun a ↦ y a - referenceField f m) univ :=
    (hYr.of_le (by exact_mod_cast le_top)).contDiffOn
  obtain ⟨A, hA0, hA⟩ := hYn.exists_nonneg_bound_iteratedFDeriv_uncurry_of_isOpen isOpen_univ
    hS.isCompact_closure (isCompact_closedBall 0 R₂) (subset_univ _)
  refine ⟨max (A * Real.exp (c * R₂)) (C * K₁), by positivity, fun a ha z ↦ ?_⟩
  have he : 0 < Real.exp (-(c * ‖z‖)) := Real.exp_pos _
  rcases le_or_gt ‖z‖ R₂ with hz | hz
  · have hb := (hA a (subset_closure ha) z (mem_closedBall_zero_iff.2 hz)).2 n le_rfl
    calc _ ≤ A := hb
      _ = A * Real.exp (c * R₂) * Real.exp (-(c * R₂)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ A * Real.exp (c * R₂) * Real.exp (-(c * ‖z‖)) := by
          gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hz1 : f.rOut + 1 < ‖z‖ := (le_max_left _ _).trans_lt hz
    have hz2 : f.rOut < ‖z‖ ^ 2 := by nlinarith [f.rOut_pos]
    -- Off the origin the winding phase, hence the end trivialization, is smooth.
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0, f.rOut_pos.not_gt] at hz2
    have hya : ContDiff ℝ ∞ (y a) := hY.comp ((contDiff_const (c := a)).prodMk contDiff_id)
    have hvac : ContDiffAt ℝ n vacuumField z := by
      rw [show vacuumField = fun _ ↦ !₂[0, 0, 1 / 2, 0] from funext vacuumField_apply]
      exact contDiffAt_const
    have hG : ContDiffAt ℝ n
        (fun w ↦ gaugeTransform (windingPhase m)⁻¹ (y a) w - vacuumField w) z :=
      (contDiffAt_gaugeTransform (Circle.contDiffAt_coe_inv (contDiffAt_windingPhase m hz0))
        (hya.contDiffAt.of_le (by exact_mod_cast le_top))).sub hvac
    have hb := hC (y a) z hz2 hG (K₁ * Real.exp (-(c * ‖z‖))) fun i hi ↦
        (h ⟨i, Nat.lt_succ_iff.2 hi⟩ a ha z (((hR₁ _).trans (le_max_right _ _)).trans hz.le)).trans
          (mul_le_mul_of_nonneg_right (hK₁ _) he.le)
    calc _ ≤ C * (K₁ * Real.exp (-(c * ‖z‖))) := hb
      _ = C * K₁ * Real.exp (-(c * ‖z‖)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Uniform decay of the normalized vortices over a compact window of divisors.** For `m ≥ 1`,
a compact set `S` of divisors in `Sym ℂ m`, collisions of zeros included, an order `n` and a rate
`0 ≤ c < 1 / 2`, there is `K ≥ 0` such that the normalized vortex `y_D` with zero divisor `D`
satisfies `‖Dⁿ (y_D - x_ref) (z)‖ ≤ K exp (-c |z|)` for every `D ∈ S` and every `z ∈ ℂ`. -/
theorem exists_norm_iteratedFDeriv_gaugeTransform_sub_referenceField_le_mul_exp_of_isCompact
    {m : ℕ} (hm : 0 < m) (f : ContDiffBump (0 : ℝ)) {S : Set (Sym ℂ m)} (hS : IsCompact S)
    (n : ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, 0 ≤ K ∧ ∀ D ∈ S, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (gaugeTransform (polynomialGauge (Sym.coeffEquiv ℂ m D))
          (polynomialVortex (Sym.toMonic D : ℂ[X])) - referenceField f m) z‖ ≤
        K * Real.exp (-(c * ‖z‖)) := by
  have hS' : IsCompact (Sym.coeffEquiv ℂ m '' S) := by
    simpa only [Sym.coeffHomeomorph_apply] using hS.image (Sym.coeffHomeomorph ℂ m).continuous
  obtain ⟨K, hK, h⟩ :=
    exists_norm_iteratedFDeriv_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded hm f
      hS'.isBounded n hc₀ hc
  refine ⟨K, hK, fun D hD z ↦ ?_⟩
  rw [Sym.toMonic_eq_monicOfCoeff_coeffEquiv]
  exact h _ ⟨D, hD, rfl⟩ z

/-! ### Uniform bounds on the coordinates -/

/-- **Uniform bounds on the normalized vortices over a bounded window of coefficients.** For
`m ≥ 1`, a bounded set `S` of coefficients and an order `k`, there is `B` such that every
coordinate of every normalized vortex `y_a = g_a · x_a`, `a ∈ S`, has all derivatives of order at
most `k` bounded by `B` on the whole plane. -/
theorem exists_norm_iteratedFDeriv_gaugeTransform_apply_le_of_isBounded {m : ℕ} (hm : 0 < m)
    {S : Set (Fin m → ℂ)} (hS : Bornology.IsBounded S) (k : ℕ) :
    ∃ B, ∀ a ∈ S, ∀ i : Fin 4, ∀ n ≤ k, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun z ↦ gaugeTransform (polynomialGauge a)
          (polynomialVortex (monicOfCoeff a)) z i) z‖ ≤ B := by
  set f : ContDiffBump (0 : ℝ) := default
  set y : (Fin m → ℂ) → ℂ → EuclideanSpace ℝ (Fin 4) := fun a ↦
    gaugeTransform (polynomialGauge a) (polynomialVortex (monicOfCoeff a))
  have hY : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦ y p.1 p.2 :=
    by simpa only [normalizedVortex_def] using contDiff_normalizedVortex_uncurry
  -- Bounds for `y_a - x_ref` (rate `0`) and for the reference field, order by order.
  choose K _ hK using fun n : ℕ ↦
    exists_norm_iteratedFDeriv_gaugeTransform_sub_referenceField_le_mul_exp_of_isBounded hm f hS n
      le_rfl (by norm_num)
  choose Cr hCr using fun (i : Fin 4) (n : ℕ) ↦
    exists_norm_iteratedFDeriv_referenceField_apply_le f m i n
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin (k + 1) × Fin 4 ↦
    ‖EuclideanSpace.proj (𝕜 := ℝ) p.2‖ * K p.1 + Cr p.2 p.1
  refine ⟨B, fun a ha i n hn z ↦ ?_⟩
  have hya : ContDiff ℝ ∞ (y a) := hY.comp (contDiff_const.prodMk contDiff_id)
  have hd : ContDiff ℝ ∞ (y a - referenceField f m) := hya.sub (contDiff_referenceField f m)
  have hr : ContDiff ℝ ∞ fun z ↦ referenceField f m z i :=
    contDiff_euclidean.1 (contDiff_referenceField f m) i
  have hsplit : (fun z ↦ y a z i) =
      fun z ↦ EuclideanSpace.proj (𝕜 := ℝ) i ((y a - referenceField f m) z) +
        referenceField f m z i := by
    ext z
    simp
  have hp : ContDiff ℝ ∞ fun z ↦ EuclideanSpace.proj (𝕜 := ℝ) i ((y a - referenceField f m) z) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hd
  rw [hsplit, fun_iteratedFDeriv_add_apply (hp.contDiffAt.of_le (by exact_mod_cast le_top))
    (hr.contDiffAt.of_le (by exact_mod_cast le_top))]
  have h₁ := ((EuclideanSpace.proj (𝕜 := ℝ) i).norm_iteratedFDeriv_comp_left hd.contDiffAt
    (n := n) (by exact_mod_cast le_top)).trans
    (mul_le_mul_of_nonneg_left (hK n a ha z) (norm_nonneg _))
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at h₁
  calc _ ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * K n + Cr i n :=
        (norm_add_le _ _).trans (add_le_add h₁ (hCr i n z))
    _ ≤ B := hB (⟨n, Nat.lt_succ_iff.2 hn⟩, i)

/-- **Uniform bounds on the normalized vortices over a compact window of divisors.** For `m ≥ 1`,
a compact set `S` of divisors in `Sym ℂ m`, collisions of zeros included, and an order `k`, there
is `B` such that every coordinate of every normalized vortex `y_D`, `D ∈ S`, has all derivatives
of order at most `k` bounded by `B` on the whole plane. -/
theorem exists_norm_iteratedFDeriv_gaugeTransform_apply_le_of_isCompact {m : ℕ} (hm : 0 < m)
    {S : Set (Sym ℂ m)} (hS : IsCompact S) (k : ℕ) :
    ∃ B, ∀ D ∈ S, ∀ i : Fin 4, ∀ n ≤ k, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun z ↦ gaugeTransform (polynomialGauge (Sym.coeffEquiv ℂ m D))
          (polynomialVortex (Sym.toMonic D : ℂ[X])) z i) z‖ ≤ B := by
  have hS' : IsCompact (Sym.coeffEquiv ℂ m '' S) := by
    simpa only [Sym.coeffHomeomorph_apply] using hS.image (Sym.coeffHomeomorph ℂ m).continuous
  obtain ⟨B, h⟩ := exists_norm_iteratedFDeriv_gaugeTransform_apply_le_of_isBounded hm
    hS'.isBounded k
  refine ⟨B, fun D hD i n hn z ↦ ?_⟩
  rw [Sym.toMonic_eq_monicOfCoeff_coeffEquiv]
  exact h _ ⟨D, hD, rfl⟩ i n hn z

/-! ### Joint bounds in the coefficients and the point -/

section Joint

open Filter Topology

/-- The reference field has bounded derivatives of every order. -/
private theorem exists_norm_iteratedFDeriv_referenceField_le (f : ContDiffBump (0 : ℝ)) (m n : ℕ) :
    ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (referenceField f m) z‖ ≤ C := by
  choose Cr hCr using fun i : Fin 4 ↦ exists_norm_iteratedFDeriv_referenceField_apply_le f m i n
  refine ⟨∑ i, Cr i, fun z ↦ ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.norm_iteratedFDeriv_le_sum
    ((contDiff_referenceField f m).contDiffAt.of_le (by exact_mod_cast le_top))).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  simpa using hCr i z

/-- Off `z = 0`, the end trivializations `(a, z) ↦ u⁻¹ · y_a (z) - (0, 1)` of the normalized
vortices, `u` the winding phase, are jointly smooth. -/
private theorem contDiffAt_uncurry_gaugeTransform_inv_sub_vacuumField {m : ℕ} {a : Fin m → ℂ}
    {z : ℂ} (hz : z ≠ 0) {n : ℕ} :
    ContDiffAt ℝ n (fun q : (Fin m → ℂ) × ℂ ↦ gaugeTransform (windingPhase m)⁻¹
      (gaugeTransform (polynomialGauge q.1) (polynomialVortex (monicOfCoeff q.1))) q.2 -
        vacuumField q.2) (a, z) := by
  have hY : ContDiffAt ℝ n (fun q : (Fin m → ℂ) × ℂ ↦
      gaugeTransform (polynomialGauge q.1) (polynomialVortex (monicOfCoeff q.1)) q.2) (a, z) := by
    have := (contDiff_normalizedVortex_uncurry (m := m)).contDiffAt (x := (a, z)).of_le
      (m := n) (by exact_mod_cast le_top)
    simpa [normalizedVortex_def] using this
  refine (contDiffAt_parametric_gaugeTransform (u := fun _ ↦ (windingPhase m)⁻¹)
    (x := fun a ↦ gaugeTransform (polynomialGauge a) (polynomialVortex (monicOfCoeff a)))
    (ContDiffAt.comp (g := fun w ↦ (((windingPhase m)⁻¹ w : Circle) : ℂ)) (a, z)
      (Circle.contDiffAt_coe_inv (contDiffAt_windingPhase m hz)) contDiffAt_snd) hY).sub ?_
  simp only [vacuumField_apply]
  exact contDiffAt_const

/-- Outside the cutoff disc, the joint derivatives of order `n` of a family
`(a, z) ↦ (x_a - x_ref)(z)` of plane fields are bounded by a constant, depending only on `f`, `m`
and `n`, times a bound for the joint derivatives of order at most `n` of the end trivializations
`(a, z) ↦ u⁻¹ · x_a (z) - (0, 1)`, `u` the winding phase. -/
private theorem exists_norm_iteratedFDeriv_uncurry_sub_referenceField_le_mul {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (f : ContDiffBump (0 : ℝ)) (m n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (x : P → ℂ → EuclideanSpace ℝ (Fin 4)) (q₀ : P × ℂ), f.rOut < ‖q₀.2‖ ^ 2 →
      ContDiffAt ℝ n (fun q : P × ℂ ↦ gaugeTransform (windingPhase m)⁻¹ (x q.1) q.2 -
        vacuumField q.2) q₀ →
      ∀ E : ℝ, (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun q : P × ℂ ↦
        gaugeTransform (windingPhase m)⁻¹ (x q.1) q.2 - vacuumField q.2) q₀‖ ≤ E) →
      ‖iteratedFDeriv ℝ n (fun q : P × ℂ ↦ (x q.1 - referenceField f m) q.2) q₀‖ ≤ C * E := by
  -- One bound `M` for the derivatives of order at most `n` of the reference section.
  choose Cs hCs using fun i : Fin (n + 1) ↦ exists_norm_iteratedFDeriv_referenceSection_le f m i
  obtain ⟨M, hM⟩ := Finite.exists_le Cs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hCs 0 0).trans (hM 0))
  set s : P × ℂ → ℂ := referenceSection f m ∘ Prod.snd
  have hsC : ContDiff ℝ ∞ s := (contDiff_referenceSection f m).comp contDiff_snd
  have hsM : ∀ i ≤ n, ∀ q, ‖iteratedFDeriv ℝ i s q‖ ≤ M := fun i hi q ↦
    (Prod.norm_iteratedFDeriv_comp_snd q).le.trans ((hCs ⟨i, Nat.lt_succ_iff.2 hi⟩ _).trans (hM _))
  -- The linear maps of `sub_referenceField_apply_eq`, as in
  -- `TauCeti.Vortex.exists_norm_iteratedFDeriv_sub_referenceField_le_mul`.
  set Pr : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)
  set Q : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (EuclideanSpace.proj 2).smulRight (1 : ℂ) + (EuclideanSpace.proj 3).smulRight Complex.I
  set J : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Complex.reCLM.smulRight (EuclideanSpace.single 2 1) +
      Complex.imCLM.smulRight (EuclideanSpace.single 3 1)
  set B := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨‖Pr‖ + ‖J‖ * (‖B‖ * 2 ^ n * M * ‖Q‖), by positivity, fun x q₀ hz hG E hE ↦ ?_⟩
  set G : P × ℂ → EuclideanSpace ℝ (Fin 4) := fun q ↦
    gaugeTransform (windingPhase m)⁻¹ (x q.1) q.2 - vacuumField q.2
  have hQG : ContDiffAt ℝ n (fun q ↦ Q (G q)) q₀ := Q.contDiff.contDiffAt.comp q₀ hG
  -- Near `q₀`, `(x_a - x_ref)(z) = P G + J (s Q G)`.
  have heq : (fun q : P × ℂ ↦ (x q.1 - referenceField f m) q.2) =ᶠ[𝓝 q₀]
      fun q ↦ Pr (G q) + J (B (s q) (Q (G q))) := by
    filter_upwards [(isOpen_lt continuous_const
      ((continuous_norm.comp continuous_snd).pow 2)).mem_nhds hz] with q hq
    rw [sub_referenceField_apply_eq f hq.le (g := G q) rfl,
      show s q = referenceSection f m q.2 from rfl]
    generalize referenceSection f m q.2 = σ
    generalize G q = v
    ext i
    fin_cases i <;> simp [Pr, Q, J, B, add_comm]
  have hprod : ‖iteratedFDeriv ℝ n (fun q ↦ B (s q) (Q (G q))) q₀‖ ≤ ‖B‖ * 2 ^ n * M * (‖Q‖ * E) :=
    B.norm_iteratedFDeriv_le_of_bilinear_of_forall_le
      (hsC.contDiffAt.of_le (by exact_mod_cast le_top)) hQG (fun i hi ↦ hsM i hi q₀) fun i hi ↦
        (Q.norm_iteratedFDeriv_comp_left hG (by exact_mod_cast hi)).trans
          (mul_le_mul_of_nonneg_left (hE i hi) (norm_nonneg _))
  have hPG : ContDiffAt ℝ n (fun q ↦ Pr (G q)) q₀ := Pr.contDiff.contDiffAt.comp q₀ hG
  have hBQG : ContDiffAt ℝ n (fun q ↦ B (s q) (Q (G q))) q₀ :=
    (B.contDiff.contDiffAt.comp q₀ (hsC.contDiffAt.of_le (by exact_mod_cast le_top))).clm_apply hQG
  have hJ : ContDiffAt ℝ n (fun q ↦ J (B (s q) (Q (G q)))) q₀ := J.contDiff.contDiffAt.comp q₀ hBQG
  rw [(heq.iteratedFDeriv ℝ n).self_of_nhds, fun_iteratedFDeriv_add_apply hPG hJ]
  have hP := (Pr.norm_iteratedFDeriv_comp_left hG le_rfl).trans
    (mul_le_mul_of_nonneg_left (hE n le_rfl) (norm_nonneg _))
  have hJ' := (J.norm_iteratedFDeriv_comp_left (f := fun q ↦ B (s q) (Q (G q))) hBQG le_rfl).trans
    (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
  calc _ ≤ ‖Pr‖ * E + ‖J‖ * (‖B‖ * 2 ^ n * M * (‖Q‖ * E)) :=
        (norm_add_le _ _).trans (add_le_add hP hJ')
    _ = _ := by ring

/-- **Joint bounds on the normalized vortices over a bounded window of coefficients.** For
`m ≥ 1`, a bounded set `S` of coefficients and an order `n`, there is `B` such that the `n`-th
joint derivative in the coefficients and the point of `(a, z) ↦ y_a(z)`, `y_a` the normalized
vortex with divisor coefficients `a`, is bounded by `B` at every `(a, z)` with `a ∈ S`. -/
theorem exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded {m : ℕ} (hm : 0 < m)
    {S : Set (Fin m → ℂ)} (hS : Bornology.IsBounded S) (n : ℕ) :
    ∃ B, ∀ a ∈ S, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℂ) × ℂ ↦ normalizedVortex q.1 q.2) (a, z)‖ ≤ B := by
  set f : ContDiffBump (0 : ℝ) := default
  have hY : ContDiff ℝ ∞ fun q : (Fin m → ℂ) × ℂ ↦ normalizedVortex q.1 q.2 :=
    contDiff_normalizedVortex_uncurry
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- Outside a disc the end trivializations have bounded joint derivatives (rate `0`).
  obtain ⟨C, -, hC⟩ :=
    exists_norm_iteratedFDeriv_uncurry_sub_referenceField_le_mul (P := Fin m → ℂ) f m n
  choose K R hKR using fun i : Fin (n + 1) ↦
    exists_norm_iteratedFDeriv_uncurry_gaugeTransform_inv_sub_vacuumField_le_mul_exp_of_isBounded
      hm hS i (c := 0) (by norm_num)
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le K
  obtain ⟨R₁, hR₁⟩ := Finite.exists_le R
  set R₂ := max (f.rOut + 1) R₁
  obtain ⟨Cr, hCr⟩ := exists_norm_iteratedFDeriv_referenceField_le f m n
  -- On the disc of radius `R₂`, continuity on a compact set.
  obtain ⟨A, hA⟩ := (hS.isCompact_closure.prod
    (isCompact_closedBall (0 : ℂ) R₂)).exists_bound_of_continuousOn
      (hY.continuous_iteratedFDeriv hn).continuousOn
  refine ⟨max A (Cr + C * K₁), fun a ha z ↦ ?_⟩
  rcases le_or_gt ‖z‖ R₂ with hz | hz
  · exact (hA (a, z) ⟨subset_closure ha, mem_closedBall_zero_iff.2 hz⟩).trans (le_max_left _ _)
  have hz1 : f.rOut + 1 < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hz2 : f.rOut < ‖z‖ ^ 2 := by nlinarith [f.rOut_pos]
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0, f.rOut_pos.not_gt] at hz2
  -- Split off the reference field: `y_a(z) = x_ref(z) + (y_a - x_ref)(z)`.
  set X : (Fin m → ℂ) → ℂ → EuclideanSpace ℝ (Fin 4) := fun a ↦
    gaugeTransform (polynomialGauge a) (polynomialVortex (monicOfCoeff a))
  have hsplit : (fun q : (Fin m → ℂ) × ℂ ↦ normalizedVortex q.1 q.2) =
      fun q ↦ referenceField f m q.2 + (X q.1 - referenceField f m) q.2 := by
    funext q
    simp [X, normalizedVortex_def]
  have hr : ContDiff ℝ ∞ fun q : (Fin m → ℂ) × ℂ ↦ referenceField f m q.2 :=
    (contDiff_referenceField f m).comp contDiff_snd
  have hd : ContDiff ℝ ∞ fun q : (Fin m → ℂ) × ℂ ↦ (X q.1 - referenceField f m) q.2 := by
    simpa [X, normalizedVortex_def] using hY.sub hr
  rw [hsplit, fun_iteratedFDeriv_add_apply (hr.contDiffAt.of_le hn) (hd.contDiffAt.of_le hn)]
  have h₁ : ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℂ) × ℂ ↦ referenceField f m q.2) (a, z)‖ ≤ Cr :=
    (Prod.norm_iteratedFDeriv_comp_snd (f := referenceField f m) (a, z)).le.trans (hCr z)
  -- The end trivializations have joint derivatives at most `K₁` there.
  have h₂ := hC X (a, z) hz2 (contDiffAt_uncurry_gaugeTransform_inv_sub_vacuumField hz0) K₁
    fun i hi ↦ by
    have := hKR ⟨i, Nat.lt_succ_iff.2 hi⟩ a ha z
      (((hR₁ _).trans (le_max_right _ _)).trans hz.le)
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    exact this.trans (hK₁ _)
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans (le_max_right _ _)

/-- **Joint bounds on the normalized vortices over a compact window of divisors.** For `m ≥ 1`, a
compact set `S` of divisors in `Sym ℂ m`, collisions of zeros included, and an order `n`, there is
`B` such that the `n`-th joint derivative in the coefficients and the point of `(a, z) ↦ y_a(z)` is
bounded by `B` at the symmetric coordinates `a` of every `D ∈ S` and every `z ∈ ℂ`. -/
theorem exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isCompact {m : ℕ} (hm : 0 < m)
    {S : Set (Sym ℂ m)} (hS : IsCompact S) (n : ℕ) :
    ∃ B, ∀ D ∈ S, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℂ) × ℂ ↦ normalizedVortex q.1 q.2)
        (Sym.coeffEquiv ℂ m D, z)‖ ≤ B := by
  have hS' : IsCompact (Sym.coeffEquiv ℂ m '' S) := by
    simpa only [Sym.coeffHomeomorph_apply] using hS.image (Sym.coeffHomeomorph ℂ m).continuous
  obtain ⟨B, h⟩ :=
    exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded hm hS'.isBounded n
  exact ⟨B, fun D hD z ↦ h _ ⟨D, hD, rfl⟩ z⟩

/-- **Bounds on moving families of normalized vortices.** For `m ≥ 1`, a bounded set `S` of
coefficients, an order `k` and a bound `B`, there is `B'` such that for every `Cᵏ` family
`σ : ℂ → ℂᵐ` of divisor coefficients over the base with values in `S` and derivatives of orders
`1` through `k` bounded by `B`, the family `(w, z) ↦ y_{σ w}(z)` of normalized vortices has
derivatives of order at most `k` bounded by `B'` on all of `ℂ × ℂ`. -/
theorem exists_norm_iteratedFDeriv_normalizedVortex_comp_le {m : ℕ} (hm : 0 < m)
    {S : Set (Fin m → ℂ)} (hS : Bornology.IsBounded S) (k : ℕ) (B : ℝ) :
    ∃ B', ∀ σ : ℂ → Fin m → ℂ, ContDiff ℝ k σ → (∀ w, σ w ∈ S) →
      (∀ i, 1 ≤ i → i ≤ k → ∀ w, ‖iteratedFDeriv ℝ i σ w‖ ≤ B) →
      ∀ i ≤ k, ∀ p : ℂ × ℂ,
        ‖iteratedFDeriv ℝ i (fun p : ℂ × ℂ ↦ normalizedVortex (σ p.1) p.2) p‖ ≤ B' := by
  choose C hC using fun j : Fin (k + 1) ↦
    exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded hm hS j
  obtain ⟨C₁, hC₁⟩ := Finite.exists_le C
  set D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨k.factorial * max C₁ 0 * D ^ k, fun σ hσ hσS hσB i hi p ↦ ?_⟩
  have hik : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  have hf : ContDiff ℝ k fun p : ℂ × ℂ ↦ (σ p.1, p.2) := (hσ.comp contDiff_fst).prodMk contDiff_snd
  -- The derivatives of `p ↦ (σ p.1, p.2)` of order `j ≥ 1` are at most `D ^ j`.
  have hfD (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ i) :
      ‖iteratedFDeriv ℝ j (fun p : ℂ × ℂ ↦ (σ p.1, p.2)) p‖ ≤ D ^ j := by
    have hjk : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj.trans hi
    rw [iteratedFDeriv_prodMk (f := fun p : ℂ × ℂ ↦ σ p.1) (g := fun p : ℂ × ℂ ↦ p.2)
      (hσ.comp contDiff_fst).contDiffAt contDiff_snd.contDiffAt hjk,
      ContinuousMultilinearMap.opNorm_prod]
    have hDj : D ≤ D ^ j := le_self_pow₀ hD (by omega)
    refine max_le ?_ ?_
    · exact (Prod.norm_iteratedFDeriv_comp_fst (f := σ) p).le.trans
        ((hσB j hj₁ (hj.trans hi) p.1).trans ((le_max_right _ _).trans hDj))
    · exact (Prod.norm_iteratedFDeriv_comp_snd (f := id) p).le.trans
        ((norm_iteratedFDeriv_id_le_one hj₁ _).trans (hD.trans hDj))
  have hcomp := norm_iteratedFDeriv_comp_le
    (g := fun q : (Fin m → ℂ) × ℂ ↦ normalizedVortex q.1 q.2)
    (contDiff_normalizedVortex_uncurry.of_le (by exact_mod_cast le_top)) hf hik p (C := max C₁ 0)
    (fun j hj ↦ ((hC ⟨j, by omega⟩ _ (hσS p.1) p.2).trans (hC₁ _)).trans (le_max_left _ _)) hfD
  refine hcomp.trans ?_
  gcongr

end Joint

end TauCeti.Vortex
