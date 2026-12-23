/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.TameSubgroup
public import TauCeti.NumberTheory.Padics.Complex.KummerChart.Basic
public import TauCeti.NumberTheory.Padics.CupOrthogonality.TameType
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Factorial
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Inertia
import TauCeti.NumberTheory.Padics.Complex.KummerChart.FixingGroup
import TauCeti.NumberTheory.Padics.Complex.PreTilt.Inertia
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Chart.Existence
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.Untilt

/-!
# Tame Kummer charts

A *tame chart* of a group `Γ` with `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` is a Kummer chart
(`TauCeti.PadicComplexInt.KummerChart`) with coordinate `z` and ramification index `e`, together
with an element `ϖ` of `PadicAlgCl p` with `ϖ ^ e = p` and `θ(z) = ϖ`, and an element `s` of `Γ`
mapping into inertia with `s(z) = ξ z` for a constant `ξ ∈ Λ = W(𝔽_{p^f}) ⊆ W(𝓞_ℂ_[p]♭)` whose
reduction is a primitive `e`-th root of unity. Then `e` divides `p ^ f - 1`, so it is prime to
`p`, and the subgroup `Γ′` of the chart is the preimage of
`PadicAlgCl.tameSubgroup f ϖ`, hence normal. Elements of this subgroup come from inertia
on towers in the tilt (`K = ℚ_[p]`, `π = p` in
`TauCeti.PadicComplexInt.exists_mem_inertiaGroup_preTiltMap_eq_of_pow_eq_uniformizer`).

## Main definitions and results

* `TauCeti.PadicComplexInt.TameChart`: tame charts.
* `TauCeti.PadicComplexInt.TameChart.dvd_prime_pow_sub_one`, `TameChart.not_dvd_e`: `e` divides
  `p ^ f - 1` and is prime to `p`.
* `TauCeti.PadicComplexInt.TameChart.subgroup_eq_comap`, `TameChart.subgroup_normal`: `Γ′` is the
  preimage of `tameSubgroup f ϖ` and is normal.
* `TauCeti.PadicComplexInt.TameChart.apply_ϖ`: `Γ′` fixes `ϖ`.
* `TauCeti.PadicComplexInt.TameChart.map_tameGen_pow_const`, `TameChart.map_tameGen_pow_z`:
  `s ^ k` fixes `Λ` pointwise, and `s ^ k (z) = ξ ^ k z`.
* `TauCeti.PadicComplexInt.TameChart.differentBound_le_one`: the different bound is at most `1`.
* `TauCeti.PadicComplexInt.mem_tameSubgroup_of_preTiltMap_eq`,
  `TauCeti.PadicComplexInt.exists_mem_tameSubgroup_map_teichmuller_eq`: for `u♯ = ϖ` and
  `ε♯ = 1`, every `[ε] ^ l [u]` is the image of `[u]` under an element of `tameSubgroup f ϖ`.
* `TauCeti.PadicComplexInt.TameChart.exists_f_eq_and_e_eq`: if `j` is surjective, `f` is
  prime to `p` and `e` divides `p ^ f - 1`, there is a tame chart with residue degree `f` and
  ramification index `e`.
  `TauCeti.PadicComplexInt.TameChart.exists_e_eq_lcmPowSubOne` takes
  `e = TauCeti.Padics.CupOrthogonality.lcmPowSubOne p r` for `r < p`.

## Provenance

Adapted from `New.Lift.TameChart`, `New.Lift.exists_normal_fixer_index_coprime` and
`New.Lift.exists_tameChart` (`src/New/Congruences/Lifting/TameCharts.lean`) of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC. There a tame
chart is a class over a group with a map to `G_p`, the tame generator is a Weil pair of degree `0`
and the fixing of `Λ` by its powers is a field; here `j` and `ε` are parameters as in
`TauCeti.PadicComplexInt.KummerChart`, the generator lies in the inertia group, and the action of
its powers on `Λ` and `z` is proved (`TauCeti.PadicComplexInt.TameChart.map_tameGen_pow_const`,
`TauCeti.PadicComplexInt.TameChart.map_tameGen_pow_z`).
-/

public section

open Topology _root_.WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- For a chart `c` with `θ(z) = ϖ` in `ℂ_[p]`, an automorphism fixes `Λ` pointwise and fixes
`θ(z)` exactly when it lies in `tameSubgroup f ϖ`. -/
theorem fixesConstAndThetaZ_iff_mem_tameSubgroup {f : ℕ}
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) {ϖ : PadicAlgCl p}
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]))
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    FixesConstAndThetaZ c σ ↔ σ ∈ PadicAlgCl.tameSubgroup f ϖ := by
  rw [fixesConstAndThetaZ_iff, PadicAlgCl.mem_tameSubgroup,
    ← fixes_roots_iff_map_map_subtype_eq c.f_ne_zero σ,
    galoisEquiv_eq_self_iff_apply_eq_of_coe_eq hθ σ]

/-- A *tame chart* of `Γ` with `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])`, relative to `ε`: a Kummer
chart with coordinate `z` and ramification index `e`, an element `ϖ` with `ϖ ^ e = p` and
`θ(z) = ϖ`, and a tame generator `s ∈ Γ` with image in inertia such that `s(z) = ξ z` for a
constant `ξ ∈ Λ = W(𝔽_{p^f})` whose reduction is a primitive `e`-th root of unity. -/
structure TameChart {Γ : Type*} [Group Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (ε : PreTilt 𝓞_ℂ_[p] p) extends KummerChart j ε where
  /-- The constant `ξ ∈ Λ` by which the tame generator multiplies `z`. -/
  tameMultiplier : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)
  /-- Modulo `p`, `ξ` is a primitive `e`-th root of unity. -/
  isPrimitiveRoot_tameMultiplier : IsPrimitiveRoot (tameMultiplier.coeff 0) chart.e
  /-- The tame generator `s`. -/
  tameGen : Γ
  /-- The image of `s` lies in inertia. -/
  tameGen_mem_inertiaGroup : j tameGen ∈
    (PadicAlgCl.integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  /-- `s(z) = ξ z`. -/
  map_tameGen_z : WittVector.map (PreTilt.map p (galoisEquiv (j tameGen) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
      chart.z = WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype
        tameMultiplier * chart.z
  /-- The element `ϖ = θ(z)` of `PadicAlgCl p`. -/
  ϖ : PadicAlgCl p
  /-- `θ(z) = ϖ` in `ℂ_[p]`. -/
  coe_fontaineTheta_z : ((fontaineTheta 𝓞_ℂ_[p] p chart.z : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p])
  /-- `ϖ ^ e = p`. -/
  ϖ_pow : ϖ ^ chart.e = p

namespace TameChart

attribute [simp] ϖ_pow

variable {Γ : Type*} [Group Γ] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ε : PreTilt 𝓞_ℂ_[p] p} (d : TameChart j ε)

/-- The ramification index `e` divides `p ^ f - 1`, as `𝔽_{p^f}` has a primitive `e`-th root of
unity. -/
theorem dvd_prime_pow_sub_one : d.chart.e ∣ p ^ d.f - 1 :=
  d.isPrimitiveRoot_tameMultiplier.dvd_prime_pow_sub_one d.chart.e_ne_zero

/-- The ramification index `e` is prime to `p`. -/
theorem not_dvd_e : ¬p ∣ d.chart.e := fun h ↦
  hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero d.chart.f_ne_zero)
    (h.trans d.dvd_prime_pow_sub_one)

/-- The subgroup `Γ′` is the preimage of `tameSubgroup f ϖ`. -/
theorem subgroup_eq_comap : d.subgroup = (PadicAlgCl.tameSubgroup d.f d.ϖ).comap j := by
  ext g
  rw [Subgroup.mem_comap, d.mem_subgroup_iff,
    fixesConstAndThetaZ_iff_mem_tameSubgroup d.chart d.coe_fontaineTheta_z]

/-- The subgroup `Γ′` is normal. -/
instance subgroup_normal : d.subgroup.Normal := by
  rw [d.subgroup_eq_comap]
  exact (PadicAlgCl.tameSubgroup_normal d.dvd_prime_pow_sub_one d.ϖ_pow).comap j

/-- Every element of `Γ′` fixes `ϖ`. -/
@[simp]
theorem apply_ϖ {g : Γ} (hg : g ∈ d.subgroup) : j g d.ϖ = d.ϖ :=
  (galoisEquiv_eq_self_iff_apply_eq_of_coe_eq d.coe_fontaineTheta_z (j g)).mp
    ((fixesConstAndThetaZ_iff _ _).mp (d.fixes g hg)).2

/-- `θ(z) = ϖ` in terms of the uniformizer of the chart, the simp normal form of `θ(z)`. -/
@[simp]
theorem coe_untilt_uniformizer :
    ((d.chart.uniformizer.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (d.ϖ : ℂ_[p]) := by
  rw [← d.chart.fontaineTheta_z, d.coe_fontaineTheta_z]

/-- The powers of the tame generator fix the constants `Λ` pointwise. -/
theorem map_tameGen_pow_const (k : ℕ)
    (a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p d.f)) :
    WittVector.map (PreTilt.map p (galoisEquiv (j (d.tameGen ^ k)) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p d.f).subtype a) =
      WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p d.f).subtype a :=
  map_map_subtype_eq_of_mem_inertiaGroup d.chart.f_ne_zero
    (by rw [map_pow]; exact pow_mem d.tameGen_mem_inertiaGroup k) a

/-- `s ^ k (z) = ξ ^ k z`. -/
theorem map_tameGen_pow_z (k : ℕ) :
    WittVector.map (PreTilt.map p (galoisEquiv (j (d.tameGen ^ k)) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        d.chart.z =
      WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p d.f).subtype
        (d.tameMultiplier ^ k) * d.chart.z := by
  have hz := d.map_tameGen_z
  rw [map_galoisEquiv_eq_smul] at hz ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := d.map_tameGen_pow_const 1 (d.tameMultiplier ^ k)
    rw [pow_one, map_galoisEquiv_eq_smul] at hc
    rw [pow_succ', map_mul, mul_smul, ih, smul_mul', hc, hz, ← mul_assoc, ← map_mul, ← pow_succ]

/-- A tame chart has `differentBound ≤ 1`, since `p` does not divide its ramification index. -/
theorem differentBound_le_one : d.differentBound ≤ 1 := by
  rw [KummerChart.differentBound_def]
  split_ifs <;> simp [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd d.not_dvd_e]

end TameChart

section Inertia

/-- An element `σ` of inertia that maps `u` to `v` with `v♯ = u♯` lies in `tameSubgroup f ϖ`,
`f ≠ 0`, if `u♯ = ϖ` in `ℂ_[p]`. -/
theorem mem_tameSubgroup_of_preTiltMap_eq {f : ℕ} (hf : f ≠ 0) {ϖ : PadicAlgCl p}
    {u v : PreTilt 𝓞_ℂ_[p] p} (hϖ : ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]))
    (hv : v.untilt = u.untilt) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hσu : PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v) :
    σ ∈ PadicAlgCl.tameSubgroup f ϖ := by
  refine PadicAlgCl.mem_tameSubgroup.mpr ⟨fun _ hζ ↦
    PadicAlgCl.apply_eq_self_of_mem_inertiaGroup_of_pow_eq_one hσ
      (hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero hf)) hζ,
    (galoisEquiv_eq_self_iff_apply_eq_of_coe_eq hϖ σ).mp ?_⟩
  have h1 := congrArg PreTilt.untilt hσu
  rw [PreTilt.untilt_natural, hv] at h1
  simpa using h1

/-- Let `u` in the tilt of `𝓞_ℂ_[p]` satisfy `u♯ ^ e = p` and `u♯ = ϖ` in `ℂ_[p]`, and
let `ε♯ = 1`. Then every `[ε] ^ l [u]` is the image of `[u]` under an element of
`tameSubgroup f ϖ`, `f ≠ 0`. -/
theorem exists_mem_tameSubgroup_map_teichmuller_eq {f e : ℕ} (hf : f ≠ 0)
    {u : PreTilt 𝓞_ℂ_[p] p} (hu : u.untilt ^ e = (p : 𝓞_ℂ_[p])) {ϖ : PadicAlgCl p}
    (hϖ : ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p])) {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.untilt = 1) (l : ℕ) :
    ∃ σ ∈ PadicAlgCl.tameSubgroup f ϖ,
      WittVector.map (PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        (WittVector.teichmuller p u) =
      WittVector.teichmuller p ε ^ l * WittVector.teichmuller p u := by
  have hv : (ε ^ l * u).untilt = u.untilt := by rw [map_mul, map_pow, hε, one_pow, one_mul]
  obtain ⟨σ, hσ, hσu⟩ := exists_mem_inertiaGroup_preTiltMap_eq_of_pow_eq_uniformizer
    (isUniformizer_padicPrimeUnit p)
    (by rw [hu]; simp) (by rw [hv])
  refine ⟨σ, mem_tameSubgroup_of_preTiltMap_eq hf hϖ hv hσ hσu, ?_⟩
  rw [WittVector.map_teichmuller, hσu, map_mul, map_pow]

end Inertia

section Existence

/-- For `f ≠ 0` and `e ≠ 0` there are `u` in the tilt of `𝓞_ℂ_[p]` with `u♯ ^ e = p`, a chart
with residue degree `f`, ramification index `e` and coordinate `z = [u]`, and `ϖ ∈ PadicAlgCl p`
with `ϖ = u♯` in `ℂ_[p]`. -/
private theorem exists_chart_z_eq_teichmuller {f e : ℕ} (hf : f ≠ 0) (he : e ≠ 0) :
    ∃ (u : PreTilt 𝓞_ℂ_[p] p) (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) (ϖ : PadicAlgCl p),
      u.untilt ^ e = (p : 𝓞_ℂ_[p]) ∧ c.e = e ∧ c.z = WittVector.teichmuller p u ∧
      fontaineTheta 𝓞_ℂ_[p] p c.z = u.untilt ∧
      ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]) ∧ ϖ ^ e = p := by
  obtain ⟨w, hw⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p : 𝓞_ℂ_[p])
    (Nat.pos_of_ne_zero he)
  obtain ⟨u, hu⟩ := PreTilt.untilt_surjective
    (fun y : 𝓞_ℂ_[p] ↦ TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y hp.out.pos) w
  have hue : u.untilt ^ e = (p : 𝓞_ℂ_[p]) := by rw [hu, hw]
  have hpow : u.untilt ^ e * ((-1 : (𝓞_ℂ_[p])ˣ) : 𝓞_ℂ_[p]) = -(p : 𝓞_ℂ_[p]) := by
    rw [hue]
    simp
  have : IsAdicComplete (Ideal.span {u}) (PreTilt 𝓞_ℂ_[p] p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := e) (by rw [hue])
  let c := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg hf hpow (-1) (by simp)
  have hθ : fontaineTheta 𝓞_ℂ_[p] p c.z = u.untilt := by
    rw [c.fontaineTheta_z, TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_uniformizer]
  obtain ⟨ϖ, hϖ, hϖc⟩ := PadicComplex.exists_coe_eq_of_pow_eq_coe he
    (a := (p : PadicAlgCl p)) (y := ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p])) (by
      rw [← SubmonoidClass.coe_pow, hue]
      simp)
  exact ⟨u, c, ϖ, hue, TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_e _ _ _ _,
    TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_z _ _ _ _, hθ, hϖc.symm, hϖ⟩

/-- **Existence of tame charts.** Let `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` be surjective, let
`f` be prime to `p`, and let `e` divide `p ^ f - 1`. Then there is a tame chart with residue
degree `f` and ramification index `e`. -/
theorem TameChart.exists_f_eq_and_e_eq {Γ : Type*} [Group Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Function.Surjective j)
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) {f : ℕ} (hpf : ¬p ∣ f) {e : ℕ}
    (he : e ∣ p ^ f - 1) :
    ∃ d : TameChart j ε, d.f = f ∧ d.chart.e = e := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact hpf (dvd_zero p)
  have he0 : e ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt (Nat.one_lt_pow hf hp.out.one_lt)).ne' he
  obtain ⟨u, c, ϖ, hue, hce, hcz, hθ, hϖc, hϖ⟩ := exists_chart_z_eq_teichmuller (p := p) hf he0
  have hθϖ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]) := by
    rw [hθ]
    exact hϖc
  -- The tame generator multiplies `z = [u]` by `[a]`, for a primitive `e`-th root of unity `a`.
  obtain ⟨a, ha⟩ :=
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_isPrimitiveRoot_frobeniusFixedSubring
      (A := PreTilt 𝓞_ℂ_[p] p) p hf he
  have ha1 : (a : PreTilt 𝓞_ℂ_[p] p) ^ e = 1 := by
    rw [← SubmonoidClass.coe_pow, ha.pow_eq_one, OneMemClass.coe_one]
  obtain ⟨σ₀, hσ₀, hσ₀u⟩ := exists_mem_inertiaGroup_preTiltMap_eq_of_pow_eq_uniformizer
    (isUniformizer_padicPrimeUnit p) (by rw [hue]; simp)
    (v := (a : PreTilt 𝓞_ℂ_[p] p) * u) (by rw [map_mul, mul_pow, ← map_pow, ha1, map_one, one_mul])
  obtain ⟨s, rfl⟩ := hj σ₀
  refine ⟨{
    isPrimitiveRootSystem := hε
    f := f
    chart := c
    subgroup := (PadicAlgCl.tameSubgroup f ϖ).comap j
    index_coprime := by
      rw [Subgroup.index_comap_of_surjective _ hj]
      exact PadicAlgCl.index_tameSubgroup_coprime hpf he hϖ
    fixes := fun g hg ↦ (fixesConstAndThetaZ_iff_mem_tameSubgroup c hθϖ (j g)).mpr hg
    exists_eq_of_fixes := fun σ hσ ↦ by
      obtain ⟨g, rfl⟩ := hj σ
      exact ⟨g, (fixesConstAndThetaZ_iff_mem_tameSubgroup c hθϖ _).mp hσ, rfl⟩
    -- `∀ᶠ g in comap j (𝓝 1), g ∈ H.comap j` unfolds to `j ⁻¹' H ∈ comap j (𝓝 1)`.
    eventually_mem := Filter.preimage_mem_comap
      ((PadicAlgCl.isOpen_tameSubgroup hf ϖ).mem_nhds (PadicAlgCl.tameSubgroup f ϖ).one_mem)
    exists_map_z := fun l ↦ by
      obtain ⟨σ, hσ, hσu⟩ := exists_mem_tameSubgroup_map_teichmuller_eq hf hue hϖc
        hε.untilt_eq_one l
      obtain ⟨g, rfl⟩ := hj σ
      rw [hcz]
      exact ⟨g, hσ, hσu⟩
    tameMultiplier := WittVector.teichmuller p a
    isPrimitiveRoot_tameMultiplier := by rwa [WittVector.teichmuller_coeff_zero, hce]
    tameGen := s
    tameGen_mem_inertiaGroup := hσ₀
    map_tameGen_z := by
      rw [hcz, WittVector.map_teichmuller, hσ₀u, map_mul, WittVector.map_teichmuller,
        Subring.subtype_apply]
    ϖ := ϖ
    coe_fontaineTheta_z := hθϖ
    ϖ_pow := by rwa [hce] }, rfl, hce⟩

/-- If `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` is surjective and `r < p`, there is a tame chart whose
ramification index is the least common multiple of the `p ^ i - 1` for `1 ≤ i ≤ r`. -/
theorem TameChart.exists_e_eq_lcmPowSubOne {Γ : Type*} [Group Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Function.Surjective j)
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) {r : ℕ} (hr : r < p) :
    ∃ d : TameChart j ε, d.chart.e = Padics.CupOrthogonality.lcmPowSubOne p r := by
  -- Take `f = r !`, which is prime to `p` and divisible by every `i ≤ r`.
  obtain ⟨d, -, hd⟩ := TameChart.exists_f_eq_and_e_eq hj hε (f := r.factorial)
    (fun h ↦ hr.not_ge ((Nat.Prime.dvd_factorial hp.out).mp h))
    (Padics.CupOrthogonality.lcmPowSubOne_dvd_iff.mpr fun i hi ↦ Nat.pow_sub_one_dvd_pow_sub_one p
      (Nat.dvd_factorial (zero_lt_one.trans_le (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2))
  exact ⟨d, hd⟩

end Existence

end TauCeti.PadicComplexInt
