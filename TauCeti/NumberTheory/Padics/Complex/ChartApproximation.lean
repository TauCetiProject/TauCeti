/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.FixedSubalgebra
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Chart.Constants
public import TauCeti.RingTheory.Perfectoid.Chart.Frobenius
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
public import TauCeti.RingTheory.WittVector.PadicInt
public import TauCeti.Topology.Algebra.Valued.NormedValued

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.Perfectoid.Chart.AdicBasis
import TauCeti.RingTheory.Perfectoid.Chart.ShiftedTheta
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# Approximating Galois-fixed elements of the tilt by values on a chart

Let `c` be a chart of `A_inf = W(A♭)` with ring `S` (`TauCeti.Perfectoid.Chart`), and let
`θ_n = θ ∘ φ⁻ⁿ` be the shifted Fontaine maps. Given a ring homomorphism `j : A → ℂ_p` that is
injective onto the closed unit ball and compatible with the `p`-adic constants, the subrings
`j(θ_n(S))` of `ℂ_p` increase with `n`, consist of elements algebraic over `ℚ_p` (Weierstrass
division by `φⁿ(E)` writes `θ_n(s)` as a polynomial in `θ_n(z)` over the constants, and `θ_n(z)`
is a root of a monic polynomial over the constants), and are saturated for nonzero `p`-adic
integers on the closed unit ball. The Ax–Sen–Tate approximation of main's
`PadicComplex.eventually_exists_norm_sub_lt_of_forall_fixed` then applies to `θ_N([y])` for any
`y ∈ A♭` fixed by the Galois elements fixing `S`, and reading off modulo `p` gives:

* `TauCeti.Perfectoid.Chart.eventually_exists_coeff_eq_of_fixed`: if `y ∈ A♭` is fixed by every
  Galois element whose action on `A_inf` fixes `S` pointwise, then for each `N` and all large
  `n`, the `N`-th component of `y` is the `n`-th component of the reduction modulo `p` of some
  `s ∈ S`.
* `TauCeti.Perfectoid.Chart.eventually_exists_coeff_eq_of_fixed_padicComplex`: the case
  `A = 𝒪[ℂ_p]`, the valuation ring of the norm, with the Galois action of
  `TauCeti.NumberTheory.Padics.Complex.GaloisAction`.

Along the way: naturality `θ_n ∘ W(τ♭) = τ ∘ θ_n` (`TauCeti.WittVector.fontaineThetaShifted_map`),
algebraicity of the values of `θ_n` on `S`
(`TauCeti.Perfectoid.Chart.isIntegral_fontaineThetaShifted`), and surjectivity of `θ` for the
valuation ring of a complete perfectoid field
(`TauCeti.Perfectoid.Chart.surjective_fontaineTheta_integer`).

The result is the approximation input to Kisin's frame theorem for period matrices (CRKM 5.4).

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006).

## Provenance

Adapted from `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`,
`New.Lift.Chart.mem_of_fixed_thetaPhiInvS`, `New.Lift.Chart.exists_thetaPhiInv_eq_of_smul_eq` and
`New.Lift.thetaPhiInv_smul` in `src/Lib/PadicHodge/Kisin/Charts.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6`, Apache 2.0). The source works over `O_C` with a fixed Galois action; here
`A` is any `p`-adically complete ring with such a `j` and endomorphisms lifting the action.
-/

public section

open Filter Polynomial
open scoped NormedField Valued

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- The shifted Fontaine map `θ_n` undoes `n` Frobenius steps: `θ_n(φⁿ x) = θ(x)`. -/
theorem fontaineThetaShifted_iterate_frobenius (n : ℕ) (x : _root_.WittVector p (PreTilt A p)) :
    TauCeti.WittVector.fontaineThetaShifted A p n (_root_.WittVector.frobenius^[n] x) =
      _root_.WittVector.fontaineTheta A p x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fontaineThetaShifted_succ_frobenius, ih]

/-- **Naturality of the shifted Fontaine maps**: `θ_n ∘ W(τ♭) = τ ∘ θ_n` for a ring endomorphism
`τ` of `A`. -/
theorem fontaineThetaShifted_map (τ : A →+* A) (n : ℕ) (x : _root_.WittVector p (PreTilt A p)) :
    TauCeti.WittVector.fontaineThetaShifted A p n (_root_.WittVector.map (PreTilt.map p τ) x) =
      τ (TauCeti.WittVector.fontaineThetaShifted A p n x) := by
  obtain ⟨y, rfl⟩ :=
    ((_root_.WittVector.frobenius_bijective p (PreTilt A p)).surjective.iterate n) x
  rw [Function.Semiconj.iterate_right (_root_.WittVector.map_frobenius _) n y,
    fontaineThetaShifted_iterate_frobenius, fontaineThetaShifted_iterate_frobenius,
    _root_.WittVector.theta_natural]

end TauCeti.WittVector

namespace TauCeti.Perfectoid.Chart

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) 𝒪[C]]

/-- Fontaine's map `θ : W(𝒪[C]♭) → 𝒪[C]` of a complete perfectoid field is surjective: `𝒪[C]` is
the power-bounded subring of `C`, which is integral perfectoid. -/
theorem surjective_fontaineTheta_integer [CompleteSpace C] [IsPerfectoidTateRing p C] :
    Function.Surjective (_root_.WittVector.fontaineTheta 𝒪[C] p) := by
  refine _root_.surjective_fontaineTheta ((TauCeti.surjective_frobenius_modP_iff 𝒪[C]).mpr
    fun x ↦ ?_)
  obtain ⟨y, hy⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p)
    (TauCeti.Huber.powerBoundedSubringEquivInteger.symm x)
  refine ⟨TauCeti.Huber.powerBoundedSubringEquivInteger y, ?_⟩
  simpa using map_dvd TauCeti.Huber.powerBoundedSubringEquivInteger hy

end PerfectoidField


section Approximation

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] [IsDomain (PreTilt A p)] {f : ℕ} (c : Chart p A f)

omit [IsDomain (PreTilt A p)] in
/-- The values of `θ_n` on the constants of a chart are values of `θ` on the constants. -/
theorem exists_fontaineThetaShifted_seriesMap_C_eq (n : ℕ)
    (a : _root_.WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    ∃ b : _root_.WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (PowerSeries.C a)) =
        thetaConst p A f b := by
  let : PerfectRing (frobeniusFixedSubring (PreTilt A p) p f) p :=
    perfectRing_frobeniusFixedSubring (PreTilt A p) p f c.f_ne_zero
  obtain ⟨b, rfl⟩ := ((_root_.WittVector.frobenius_bijective p
    (frobeniusFixedSubring (PreTilt A p) p f)).surjective.iterate n) a
  refine ⟨b, ?_⟩
  rw [c.seriesMap_C, Function.Semiconj.iterate_right (_root_.WittVector.map_frobenius _) n b,
    TauCeti.WittVector.fontaineThetaShifted_iterate_frobenius, thetaConst_apply]

/-- Modulo `φⁿ(E)`, the value `θ_n(s)` of `s ∈ S` is a polynomial of degree `< pⁿ e` in `θ_n(z)`
with coefficients the values of `θ_n` on constants. -/
theorem exists_fontaineThetaShifted_eq_sum (hpA : (p : A) ≠ 0) (n : ℕ) (s : c.S) :
    ∃ w : Fin (p ^ n * c.e) → _root_.WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      TauCeti.WittVector.fontaineThetaShifted A p n s = ∑ i : Fin (p ^ n * c.e),
        TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (PowerSeries.C (w i))) *
          TauCeti.WittVector.fontaineThetaShifted A p n c.z ^ i.val := by
  obtain ⟨w, k, hk⟩ := c.exists_frobE_dvd_sub_sum_z_pow hpA n s
  refine ⟨w, ?_⟩
  let φ := (TauCeti.WittVector.fontaineThetaShifted A p n).comp c.S.subtype
  have h := congrArg φ hk
  simp only [map_sub, map_mul, map_sum, map_pow] at h
  simp only [φ, RingHom.comp_apply, Subring.subtype_apply, c.fontaineThetaShifted_frobE, zero_mul,
    coe_seriesEquiv_apply] at h
  exact sub_eq_zero.mp h

variable (j : A →+* ℂ_[p])
  (hj0 : ∀ x : ℤ_[p], j (_root_.WittVector.fontaineTheta A p
    (TauCeti.WittVector.padicIntHom p (PreTilt A p) x)) =
      algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] x))
include hj0

/-- The values of `θ` on the constants of a chart are algebraic over `ℚ_p` in `ℂ_p`. -/
theorem isIntegral_thetaConst (hf : f ≠ 0)
    (b : _root_.WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    IsIntegral ℚ_[p] (j (thetaConst p A f b)) := by
  obtain ⟨y, hy⟩ := exists_thetaConst_lift hf (algebraMap (PadicAlgCl p) ℂ_[p]) j
    (algebraMap ℤ_[p] (PadicAlgCl p)) (by
      ext x
      simp only [RingHom.comp_apply, thetaConst_apply, TauCeti.WittVector.map_padicIntHom, hj0]
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
        ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]) b
  rw [← hy]
  exact (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y).map
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])

/-- The values of `θ_n` on a chart ring are algebraic over `ℚ_p` in `ℂ_p`. -/
theorem isIntegral_fontaineThetaShifted (hpA : (p : A) ≠ 0) (n : ℕ) (s : c.S) :
    IsIntegral ℚ_[p] (j (TauCeti.WittVector.fontaineThetaShifted A p n s)) := by
  let T := integralClosure ℚ_[p] ℂ_[p]
  have hC (a : _root_.WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
      j (TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (PowerSeries.C a))) ∈ T := by
    obtain ⟨b, hb⟩ := c.exists_fontaineThetaShifted_seriesMap_C_eq n a
    rw [hb]
    exact isIntegral_thetaConst j hj0 c.f_ne_zero b
  have hz : j (TauCeti.WittVector.fontaineThetaShifted A p n c.z) ∈ T := by
    obtain ⟨w, hw⟩ := c.exists_fontaineThetaShifted_eq_sum hpA n (⟨c.z, c.z_mem_S⟩ ^ (p ^ n * c.e))
    set x := j (TauCeti.WittVector.fontaineThetaShifted A p n c.z)
    let P : T[X] := X ^ (p ^ n * c.e) -
      ∑ i : Fin (p ^ n * c.e), Polynomial.C (⟨_, hC (w i)⟩ : T) * X ^ (i : ℕ)
    have hx : IsIntegral T x := ⟨P, Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt _),
      by
        have h := congrArg j hw
        simp only [Subring.coe_pow, map_pow, map_sum, map_mul] at h
        rw [← Polynomial.aeval_def]
        simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          sub_eq_zero]
        exact h⟩
    exact isIntegral_trans x hx
  obtain ⟨w, hw⟩ := c.exists_fontaineThetaShifted_eq_sum hpA n s
  have : j (TauCeti.WittVector.fontaineThetaShifted A p n s) ∈ T := by
    rw [hw, map_sum]
    exact Subalgebra.sum_mem _ fun i _ ↦ by
      rw [map_mul, map_pow]
      exact Subalgebra.mul_mem _ (hC (w i)) (Subalgebra.pow_mem _ hz _)
  exact this

omit [IsDomain (PreTilt A p)] in
/-- The padic integers have preimages in the chart ring under each `θ_n`. -/
theorem exists_fontaineThetaShifted_eq_padicInt (n : ℕ) (a : ℤ_[p]) :
    ∃ α : c.S, j (TauCeti.WittVector.fontaineThetaShifted A p n α) =
      algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) := by
  have hmem : TauCeti.WittVector.padicIntHom p (PreTilt A p) a ∈ c.S := by
    rw [← TauCeti.WittVector.map_padicIntHom p (frobeniusFixedSubring (PreTilt A p) p f).subtype,
      ← c.seriesMap_C]
    exact c.seriesMap_mem_S _
  refine ⟨c.frobenius^[n] ⟨_, hmem⟩, ?_⟩
  rw [coe_frobenius_iterate_apply, TauCeti.WittVector.fontaineThetaShifted_iterate_frobenius, hj0]

omit [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A] [IsDomain (PreTilt A p)]
  hj0 in
/-- If `A` maps to `ℂ_p`, then `p ≠ 0` in `A`. -/
theorem natCast_ne_zero_of_ringHom (j : A →+* ℂ_[p]) : (p : A) ≠ 0 :=
  fun h ↦ Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    (by simpa using congrArg j h : (p : ℂ_[p]) = 0)

/-- The subrings `j(θ_n(S))` of `ℂ_p` are saturated for nonzero `p`-adic integers on the closed
unit ball. -/
theorem mem_map_fontaineThetaShifted_of_mul_mem (hj : Function.Injective j)
    (hθ : Function.Surjective (_root_.WittVector.fontaineTheta A p))
    (hjs : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ∃ a, j a = z) (n : ℕ) {a : ℤ_[p]} (ha : a ≠ 0) {z : ℂ_[p]}
    (hz : ‖z‖ ≤ 1)
    (hmem : algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) * z ∈
      c.S.map (j.comp (TauCeti.WittVector.fontaineThetaShifted A p n))) :
    z ∈ c.S.map (j.comp (TauCeti.WittVector.fontaineThetaShifted A p n)) := by
  obtain ⟨s, hs, hsz⟩ := Subring.mem_map.mp hmem
  obtain ⟨w, rfl⟩ := hjs z hz
  obtain ⟨α, hα⟩ := c.exists_fontaineThetaShifted_eq_padicInt j hj0 n a
  have hdvd : TauCeti.WittVector.fontaineThetaShifted A p n α ∣
      TauCeti.WittVector.fontaineThetaShifted A p n
        ((⟨s, hs⟩ : c.S) : _root_.WittVector p (PreTilt A p)) :=
    ⟨w, hj (by rw [map_mul, hα]; exact hsz)⟩
  have hϖ := c.uniformizer_ne_zero (natCast_ne_zero_of_ringHom (p := p) j)
  obtain ⟨s', k, hk⟩ := c.exists_frobE_dvd_sub_of_dvd hθ n (c.coord₀ hϖ) α _ hdvd
  rw [c.coord₀_coe hϖ] at hk
  let φ := (TauCeti.WittVector.fontaineThetaShifted A p n).comp c.S.subtype
  have h := congrArg φ hk
  simp only [map_sub, map_mul] at h
  simp only [φ, RingHom.comp_apply, Subring.subtype_apply, c.fontaineThetaShifted_frobE,
    zero_mul, sub_eq_zero] at h
  have ha' : algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) ≠ 0 := by
    simpa using ha
  refine Subring.mem_map.mpr ⟨s', s'.property, mul_left_cancel₀ ha' ?_⟩
  rw [← hsz]
  simp only [RingHom.comp_apply]
  rw [h, map_mul, hα]

omit [IsDomain (PreTilt A p)] hj0 in
/-- A Galois element `g` fixing every value `j(θ_n(s))`, `s ∈ S`, fixes `S` in `A_inf`, for an
endomorphism `τ` of `A` lifting `g` along an injective `j`. -/
theorem map_eq_self_of_forall_fixed (hj : Function.Injective j) {τ : A →+* A}
    {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hτ : ∀ a, j (τ a) = g • j a)
    (hg : ∀ n, ∀ x ∈ c.S.map (j.comp (TauCeti.WittVector.fontaineThetaShifted A p n)),
      g • x = x)
    {s : _root_.WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    _root_.WittVector.map (PreTilt.map p τ) s = s := by
  have : IsDomain A := hj.isDomain j
  refine sub_eq_zero.mp (TauCeti.WittVector.eq_zero_of_forall_fontaineThetaShifted_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (natCast_ne_zero_of_ringHom (p := p) j)) fun n ↦ hj ?_)
  rw [map_sub, TauCeti.WittVector.fontaineThetaShifted_map, map_sub, hτ, map_zero, sub_eq_zero]
  exact hg n _ (Subring.mem_map.mpr ⟨s, hs, rfl⟩)

/-- **Approximation of Galois-fixed elements of the tilt by values on a chart.** Let `j : A → ℂ_p`
be an injective ring homomorphism onto the closed unit ball, compatible with the `p`-adic
constants, and let `τ g` be ring endomorphisms of `A` lifting the Galois action on `ℂ_p`. If
`y ∈ A♭` is fixed by every `τ g` whose Witt vector map fixes the chart ring `S` pointwise, then
for each `N` and all large `n`, the `N`-th component of `y` is the `n`-th component of the
reduction of some `s ∈ S`. -/
theorem eventually_exists_coeff_eq_of_fixed (hj : Function.Injective j)
    (hθ : Function.Surjective (_root_.WittVector.fontaineTheta A p))
    (hjn : ∀ a, ‖j a‖ ≤ 1) (hjs : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ∃ a, j a = z)
    (τ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → A →+* A) (hτ : ∀ g a, j (τ g a) = g • j a)
    {y : PreTilt A p}
    (hy : ∀ g, (∀ s ∈ c.S, _root_.WittVector.map (PreTilt.map p (τ g)) s = s) →
      PreTilt.map p (τ g) y = y)
    (N : ℕ) :
    ∀ᶠ n in atTop, ∃ s : c.S, PreTilt.coeff N y = PreTilt.coeff n
      (_root_.WittVector.constantCoeff (s : _root_.WittVector p (PreTilt A p))) := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmono : Monotone fun n ↦
      c.S.map (j.comp (TauCeti.WittVector.fontaineThetaShifted A p n)) :=
    monotone_nat_of_le_succ fun n x hx ↦ by
      obtain ⟨s, hs, rfl⟩ := Subring.mem_map.mp hx
      exact Subring.mem_map.mpr ⟨_root_.WittVector.frobenius s, c.frobenius_mem_S hs, by
        simp [TauCeti.WittVector.fontaineThetaShifted_succ_frobenius]⟩
  set t := j (TauCeti.WittVector.fontaineThetaShifted A p N (_root_.WittVector.teichmuller p y))
  have hpos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr hp0
  filter_upwards [PadicComplex.eventually_exists_norm_sub_lt_of_forall_fixed (R := ℤ_[p]) hmono
    (fun n x hx ↦ by
      obtain ⟨s, hs, rfl⟩ := Subring.mem_map.mp hx
      exact c.isIntegral_fontaineThetaShifted j hj0 (natCast_ne_zero_of_ringHom (p := p) j) n
        ⟨s, hs⟩)
    (fun r ↦ ⟨0, by
      obtain ⟨α, hα⟩ := c.exists_fontaineThetaShifted_eq_padicInt j hj0 0 r
      exact Subring.mem_map.mpr ⟨α, α.property, hα⟩⟩)
    (fun n _ ha _ hz hmem ↦ c.mem_map_fontaineThetaShifted_of_mul_mem j hj0 hj hθ hjs n ha hz hmem)
    (hjn _ : ‖t‖ ≤ 1) (fun g hg ↦ by
      rw [← hτ, ← TauCeti.WittVector.fontaineThetaShifted_map (p := p),
        _root_.WittVector.map_teichmuller,
        hy g fun s hs ↦ c.map_eq_self_of_forall_fixed j hj (hτ g) hg hs])
    hpos] with n ⟨b, hb, hbt⟩
  obtain ⟨s, hs, rfl⟩ := Subring.mem_map.mp hb
  obtain ⟨w, hw⟩ := hjs ((t - j (TauCeti.WittVector.fontaineThetaShifted A p n s)) / p) (by
    rw [norm_div, div_le_one hpos]
    exact hbt.le)
  have hdiv : TauCeti.WittVector.fontaineThetaShifted A p N (_root_.WittVector.teichmuller p y) -
      TauCeti.WittVector.fontaineThetaShifted A p n s = p * w := hj (by
    rw [map_sub, map_mul, map_natCast, hw, mul_div_cancel₀ _ hp0])
  refine ⟨⟨s, hs⟩, ?_⟩
  have h1 := TauCeti.WittVector.mk_fontaineThetaShifted_eq_coeff N
    (_root_.WittVector.teichmuller p y)
  have h2 := TauCeti.WittVector.mk_fontaineThetaShifted_eq_coeff n s
  rw [_root_.WittVector.teichmuller_coeff_zero] at h1
  rw [← h1, _root_.WittVector.constantCoeff_apply, ← h2, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  exact ⟨w, hdiv⟩

end Approximation

section PadicComplex

attribute [local instance high] NormedField.toValued

variable {p : ℕ} [Fact p.Prime]

/-- The prime `p` is not a unit in the valuation ring `𝒪[ℂ_p]` of the norm. -/
instance : Fact ¬IsUnit (p : 𝒪[ℂ_[p]]) :=
  ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p])) (by
    simpa using h.map (PadicComplexInt.integerEquiv p).symm)⟩

/-- **Approximation over `ℂ_p`.** Let `c` be a chart of `𝒪[ℂ_p]` and let `y ∈ 𝒪[ℂ_p]♭` be fixed
by every `g ∈ Gal(PadicAlgCl p / ℚ_p)` whose action on `A_inf` fixes the chart ring `S`
pointwise. Then for each `N` and all large `n`, the `N`-th component of `y` is the `n`-th
component of the reduction of some `s ∈ S`. -/
theorem eventually_exists_coeff_eq_of_fixed_padicComplex {f : ℕ} (c : Chart p 𝒪[ℂ_[p]] f)
    {y : PreTilt 𝒪[ℂ_[p]] p}
    (hy : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      (∀ s ∈ c.S, _root_.WittVector.map
        (PreTilt.map p (MulSemiringAction.toRingHom _ 𝒪[ℂ_[p]] g)) s = s) →
      PreTilt.map p (MulSemiringAction.toRingHom _ 𝒪[ℂ_[p]] g) y = y)
    (N : ℕ) :
    ∀ᶠ n in atTop, ∃ s : c.S, PreTilt.coeff N y = PreTilt.coeff n
      (_root_.WittVector.constantCoeff (s : _root_.WittVector p (PreTilt 𝒪[ℂ_[p]] p))) := by
  set e := PadicComplexInt.integerEquiv p
  refine c.eventually_exists_coeff_eq_of_fixed (𝒪[ℂ_[p]]).subtype (fun x ↦ ?_)
    Subtype.val_injective surjective_fontaineTheta_integer (fun a ↦ ?_) (fun z hz ↦ ?_)
    (fun g ↦ MulSemiringAction.toRingHom _ 𝒪[ℂ_[p]] g) (fun g a ↦ ?_) hy N
  · have h := _root_.WittVector.theta_natural (p := p) (e : 𝓞_ℂ_[p] →+* 𝒪[ℂ_[p]])
      (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p) x)
    rw [TauCeti.WittVector.map_padicIntHom,
      PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap] at h
    rw [Subring.subtype_apply, h]
    simp [e]
  · obtain ⟨b, rfl⟩ := e.surjective a
    rw [Subring.subtype_apply, PadicComplexInt.coe_integerEquiv]
    exact PadicComplexInt.mem_iff_norm_le_one.mp b.property
  · exact ⟨e ⟨z, PadicComplexInt.mem_iff_norm_le_one.mpr hz⟩, PadicComplexInt.coe_integerEquiv _ _⟩
  · obtain ⟨b, rfl⟩ := e.surjective a
    simp only [Subring.subtype_apply, MulSemiringAction.toRingHom_apply]
    rw [← PadicComplexInt.integerEquiv_smul, PadicComplexInt.coe_integerEquiv,
      PadicComplexInt.coe_integerEquiv, TauCeti.PadicComplexInt.smul_eq_galoisEquiv,
      TauCeti.PadicComplexInt.galoisEquiv_apply_coe]

end PadicComplex

end TauCeti.Perfectoid.Chart
