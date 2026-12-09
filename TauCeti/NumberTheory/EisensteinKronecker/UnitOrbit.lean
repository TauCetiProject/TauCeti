/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
import TauCeti.Algebra.Module.Torsion.Free.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units
import TauCeti.Topology.Algebra.InfiniteSum.SubgroupOrbit

/-!
# Eisenstein series over unit orbits

Let `K` be a number field, `Λ ⊆ K` an `𝓞 K`-submodule (an `𝓞 K`-fractional lattice), `t ∈ K` and
`Γ` a group of units of `K`. Units preserve `Λ`, so `Γ` acts on the nonzero elements of the set
`Λ + Γ t`. For an algebraic infinity type `μ` of `K`, with monomial `λ ↦ λ ^ μ = ∏_σ σ(λ) ^ μ(σ)`,
the **Eisenstein series over unit orbits** is

`E^μ(t, s; Λ, Γ) = ∑'_{λ ∈ Γ \ (Λ + Γ t), λ ≠ 0} λ ^ μ / |N(λ)| ^ s`,

a sum over one representative of each `Γ`-orbit. When `μ` is trivial on `Γ` the summand is
constant on `Γ`-orbits, because units have norm `± 1`, so the series does not depend on the
representatives. When `K` is totally imaginary of degree `2d` and `μ = β - α` is critical for a CM
type `Σ`, with `α ≥ 1` on `Σ` and `β ≥ 0` on its complement, the monomial is
`λ ^ μ = conj(λ) ^ β / λ ^ α`
(`TauCeti.GlobalNumberFields.AlgebraicInfinityType.IsCriticalFor.coe_embeddingCharacter_apply`)
and `|N(λ)| = ∏_{σ ∈ Σ} |σ(λ)| ^ 2`, so this is Kings and Sprang's series
`E^{(β, α)}(t, s; Λ, Γ) = ∑' conj(λ) ^ β / (λ ^ α N(λ) ^ s)`. Kings and Sprang write the partial
Hecke `L`-functions of critical algebraic Hecke characters as such series, with `t = 1` and `Γ` the
units congruent to `1` modulo the conductor (Lemma 4.2); that identification is not made here.

## Main definitions

* `TauCeti.EisensteinKronecker.unitOrbitTerm μ s λ`: the summand `λ ^ μ |N(λ)| ^ (-s)` at a
  nonzero `λ`.
* `TauCeti.EisensteinKronecker.unitOrbitSupport Γ Λ t`: the nonzero elements of `Λ + Γ t`.
* `TauCeti.EisensteinKronecker.unitOrbitSeries μ Γ Λ t s`: the sum of the summand over one
  representative of each `Γ`-orbit of nonzero elements of `Λ + Γ t`.

## Main results

* `TauCeti.EisensteinKronecker.unitOrbitTerm_smul`: a unit `u` multiplies the summand by `u ^ μ`.
* `TauCeti.EisensteinKronecker.unitOrbitSeries_eq_tsum`: for `μ` trivial on `Γ`, the series is
  the sum over any choice of orbit representatives.
* `TauCeti.EisensteinKronecker.summable_unitOrbitSeries`: if `Γ` has finite index, `Λ` is
  fractional and `μ` has constant conjugate sum `w`, the series converges absolutely for
  `Re s > 1 + w / 2`.
* `TauCeti.EisensteinKronecker.unitOrbitSeries_add_of_mem`,
  `TauCeti.EisensteinKronecker.unitOrbitSeries_smul_of_mem`: the series depends only on the
  `Γ`-orbit of `t` modulo `Λ`.
* `TauCeti.EisensteinKronecker.unitOrbitSeries_map_mulLeft`: homothety,
  `E^μ(c t, s; c Λ, Γ) = c ^ μ |N(c)| ^ (-s) E^μ(t, s; Λ, Γ)`.
* `TauCeti.EisensteinKronecker.sum_unitOrbitSeries_of_le`: change of unit group. If the `t'_i`
  represent the `Γ'`-orbits of `Γ t` modulo `Λ`, then
  `∑_i E^μ(t'_i, s; Λ, Γ') = [Γ : Γ'] E^μ(t, s; Λ, Γ)`.
* `TauCeti.EisensteinKronecker.unitOrbitSeries_of_le`: if `Γ` fixes `t` modulo `Λ`, then
  `E^μ(t, s; Λ, Γ') = [Γ : Γ'] E^μ(t, s; Λ, Γ)`.

## Implementation notes

The nonzero elements of `K` are the units `Kˣ`, on which `(𝓞 K)ˣ` acts freely by multiplication;
every unit group `Γ` acts through this action, and the series sums the indicator of `Λ + Γ t`
over the `Γ`-orbits of `Kˣ`. Absolute convergence reduces to the convergence of
`∑_I N(I) ^ (-σ)` over the nonzero ideals for `σ > 1`
(`TauCeti.summable_absNorm_rpow_ideal_iff`): after clearing a denominator `d`, the orbit of the
full unit group through `λ` is determined by the ideal `(d λ)`, and each orbit of the full unit
group is the union of `[𝓞ˣ : Γ]` orbits of `Γ`
(`TauCeti.MulAction.hasSum_orbitRelQuotient_of_le`).

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, Definition 3.24 and Lemma 3.25.
-/

public section

noncomputable section

open NumberField NumberField.ComplexEmbedding TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.EisensteinKronecker

variable {K : Type*} [Field K]

/-! ### The support -/

/-- The nonzero elements of `Λ + Γ t ⊆ K`, the points summed over by the Eisenstein series over
unit orbits. -/
def unitOrbitSupport (Γ : Subgroup (𝓞 K)ˣ) (Λ : Submodule (𝓞 K) K) (t : K) : Set Kˣ :=
  {x | ∃ γ ∈ Γ, (x : K) - γ • t ∈ Λ}

variable {Γ : Subgroup (𝓞 K)ˣ} {Λ : Submodule (𝓞 K) K} {t : K}

@[simp]
theorem mem_unitOrbitSupport {x : Kˣ} :
    x ∈ unitOrbitSupport Γ Λ t ↔ ∃ γ ∈ Γ, (x : K) - γ • t ∈ Λ :=
  Iff.rfl

/-- For `t ∈ Λ`, the support is the set of nonzero elements of `Λ`. -/
theorem unitOrbitSupport_of_mem (ht : t ∈ Λ) :
    unitOrbitSupport Γ Λ t = {x : Kˣ | (x : K) ∈ Λ} := by
  ext x
  refine ⟨fun ⟨γ, _, hγ⟩ ↦ ?_, fun hx ↦ ⟨1, Γ.one_mem, by simpa using Λ.sub_mem hx ht⟩⟩
  simpa using Λ.add_mem hγ (Λ.smul_of_tower_mem γ ht)

/-- The support is stable under `Γ`. -/
theorem smul_mem_unitOrbitSupport_iff {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) {x : Kˣ} :
    γ • x ∈ unitOrbitSupport Γ Λ t ↔ x ∈ unitOrbitSupport Γ Λ t := by
  have key {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) {x : Kˣ} (hx : x ∈ unitOrbitSupport Γ Λ t) :
      γ • x ∈ unitOrbitSupport Γ Λ t := by
    obtain ⟨γ', hγ', h⟩ := hx
    refine ⟨γ * γ', Γ.mul_mem hγ hγ', ?_⟩
    simpa [mul_smul, smul_sub, Units.smul_def] using Λ.smul_of_tower_mem γ h
  exact ⟨fun h ↦ by simpa using key (Γ.inv_mem hγ) h, key hγ⟩

/-- Translating `t` by an element of `Λ` does not change the support. -/
theorem unitOrbitSupport_add_of_mem {l : K} (hl : l ∈ Λ) :
    unitOrbitSupport Γ Λ (t + l) = unitOrbitSupport Γ Λ t := by
  ext x
  simp only [mem_unitOrbitSupport]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
  rw [smul_add, ← sub_sub]
  exact Λ.sub_mem_iff_left (Λ.smul_of_tower_mem γ hl)

/-- Moving `t` within its `Γ`-orbit does not change the support. -/
theorem unitOrbitSupport_smul_of_mem {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) :
    unitOrbitSupport Γ Λ (γ • t) = unitOrbitSupport Γ Λ t := by
  ext x
  refine ⟨fun ⟨γ', hγ', h⟩ ↦ ⟨γ' * γ, Γ.mul_mem hγ' hγ, by rwa [mul_smul]⟩,
    fun ⟨γ', hγ', h⟩ ↦ ⟨γ' * γ⁻¹, Γ.mul_mem hγ' (Γ.inv_mem hγ), by simpa [mul_smul] using h⟩⟩

variable [NumberField K]

/-! ### The summand -/

/-- The summand `λ ^ μ |N(λ)| ^ (-s)` of the Eisenstein series over unit orbits at a nonzero
`λ ∈ K`, where `λ ^ μ = ∏_σ σ(λ) ^ μ(σ)` is the monomial of the algebraic infinity type `μ`. -/
def unitOrbitTerm (μ : AlgebraicInfinityType K) (s : ℂ) (x : Kˣ) : ℂ :=
  μ.embeddingCharacter x * ((|(Algebra.norm ℚ (x : K) : ℝ)| : ℝ) : ℂ) ^ (-s)

theorem unitOrbitTerm_def (μ : AlgebraicInfinityType K) (s : ℂ) (x : Kˣ) :
    unitOrbitTerm μ s x =
      μ.embeddingCharacter x * ((|(Algebra.norm ℚ (x : K) : ℝ)| : ℝ) : ℂ) ^ (-s) :=
  (rfl)

/-- **The summand under units.** Multiplying `λ` by a unit `u` multiplies the summand by
`u ^ μ`, since `|N(u)| = 1`. -/
theorem unitOrbitTerm_smul (μ : AlgebraicInfinityType K) (s : ℂ) (u : (𝓞 K)ˣ) (x : Kˣ) :
    unitOrbitTerm μ s (u • x) =
      μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) *
        unitOrbitTerm μ s x := by
  have hux : u • x = Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x :=
    Units.ext (by simp [Units.smul_def, Algebra.smul_def])
  rw [unitOrbitTerm, unitOrbitTerm, hux, map_mul, Units.val_mul, mul_assoc, Units.val_mul,
    map_mul, Rat.cast_mul, abs_mul]
  simp [← Rat.cast_abs, NumberField.Units.norm]

/-- If `μ` is trivial on `Γ`, the summand is constant on `Γ`-orbits. -/
theorem unitOrbitTerm_smul_of_le_ker {μ : AlgebraicInfinityType K} {Γ : Subgroup (𝓞 K)ˣ}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) (x : Kˣ) :
    unitOrbitTerm μ s (γ • x) = unitOrbitTerm μ s x := by
  rw [unitOrbitTerm_smul, show μ.embeddingCharacter _ = 1 from hμ hγ, Units.val_one, one_mul]

/-- **The absolute value of the summand.** If `μ` has constant conjugate sum `w`, the summand at
`λ` has absolute value `|N(λ)| ^ (w / 2 - Re s)`. -/
theorem norm_unitOrbitTerm {μ : AlgebraicInfinityType K} {w : ℤ}
    (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w) (s : ℂ) (x : Kˣ) :
    ‖unitOrbitTerm μ s x‖ = |(Algebra.norm ℚ (x : K) : ℝ)| ^ ((w : ℝ) / 2 - s.re) := by
  have hN : 0 < |(Algebra.norm ℚ (x : K) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr x.ne_zero))
  rw [unitOrbitTerm, norm_mul,
    AlgebraicInfinityType.norm_embeddingCharacter_of_forall_add_apply_conjugate_eq μ hw,
    Complex.norm_cpow_eq_rpow_re_of_pos hN, Complex.neg_re, ← Real.rpow_add hN, sub_eq_add_neg]

/-- If `μ` is trivial on `Γ`, the summand restricted to the support is constant on `Γ`-orbits. -/
theorem indicator_unitOrbitTerm_smul {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) (x : Kˣ) :
    (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) (γ • x) =
      (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) x := by
  by_cases hx : x ∈ unitOrbitSupport Γ Λ t
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((smul_mem_unitOrbitSupport_iff hγ).mpr hx),
      unitOrbitTerm_smul_of_le_ker hμ s hγ]
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (fun h ↦ hx ((smul_mem_unitOrbitSupport_iff hγ).mp h))]

/-! ### The series -/

/-- The **Eisenstein series over unit orbits** `E^μ(t, s; Λ, Γ)`: the sum of
`λ ^ μ |N(λ)| ^ (-s)` over one representative `λ` of each `Γ`-orbit of nonzero elements of
`Λ + Γ t`. The representatives are the chosen `Quotient.out`; when `μ` is trivial on `Γ` the value
does not depend on that choice (`TauCeti.EisensteinKronecker.unitOrbitSeries_eq_tsum`). As a
`tsum`, it is the series' value only where the series converges
(`TauCeti.EisensteinKronecker.summable_unitOrbitSeries`). -/
def unitOrbitSeries (μ : AlgebraicInfinityType K) (Γ : Subgroup (𝓞 K)ˣ) (Λ : Submodule (𝓞 K) K)
    (t : K) (s : ℂ) : ℂ :=
  ∑' q : MulAction.orbitRel.Quotient Γ Kˣ,
    (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out

theorem unitOrbitSeries_def (μ : AlgebraicInfinityType K) (s : ℂ) :
    unitOrbitSeries μ Γ Λ t s = ∑' q : MulAction.orbitRel.Quotient Γ Kˣ,
      (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out :=
  (rfl)

/-- If `μ` is trivial on `Γ`, any point of a `Γ`-orbit may replace the chosen representative. -/
theorem indicator_unitOrbitTerm_out_eq {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) {q : MulAction.orbitRel.Quotient Γ Kˣ} {x : Kˣ} (hx : Quotient.mk'' x = q) :
    (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out =
      (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) x := by
  obtain ⟨γ, rfl⟩ := TauCeti.MulAction.exists_smul_out_eq hx
  exact (indicator_unitOrbitTerm_smul hμ s γ.property _).symm

/-- **Independence of the representatives.** If `μ` is trivial on `Γ`, the series is the sum of
`λ ^ μ |N(λ)| ^ (-s)` over any choice of representatives of the `Γ`-orbits. -/
theorem unitOrbitSeries_eq_tsum {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) (r : MulAction.orbitRel.Quotient Γ Kˣ → Kˣ) (hr : ∀ q, Quotient.mk'' (r q) = q) :
    unitOrbitSeries μ Γ Λ t s =
      ∑' q, (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) (r q) :=
  tsum_congr fun q ↦ indicator_unitOrbitTerm_out_eq hμ s (hr q)

/-- **Changing the representative of `t` modulo `Λ`.** -/
theorem unitOrbitSeries_add_of_mem (μ : AlgebraicInfinityType K) (s : ℂ) {l : K} (hl : l ∈ Λ) :
    unitOrbitSeries μ Γ Λ (t + l) s = unitOrbitSeries μ Γ Λ t s := by
  rw [unitOrbitSeries, unitOrbitSupport_add_of_mem hl, unitOrbitSeries]

/-- **Changing the representative of `t` within its `Γ`-orbit.** -/
theorem unitOrbitSeries_smul_of_mem (μ : AlgebraicInfinityType K) (s : ℂ) {γ : (𝓞 K)ˣ}
    (hγ : γ ∈ Γ) : unitOrbitSeries μ Γ Λ (γ • t) s = unitOrbitSeries μ Γ Λ t s := by
  rw [unitOrbitSeries, unitOrbitSupport_smul_of_mem hγ, unitOrbitSeries]

/-! ### Absolute convergence -/

/-- A common denominator for `Λ + Γ t`: for fractional `Λ` there is a nonzero `d ∈ 𝓞 K` with
`d λ` integral for every `λ ∈ Λ + Γ t`. -/
private theorem exists_isInteger_mul_of_mem_unitOrbitSupport (hΛ : IsFractional (𝓞 K)⁰ Λ) :
    ∃ d : 𝓞 K, d ≠ 0 ∧
      ∀ x ∈ unitOrbitSupport Γ Λ t, IsLocalization.IsInteger (𝓞 K) ((d : K) * x) := by
  obtain ⟨a, ha, hΛa⟩ := hΛ
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.surj (𝓞 K)⁰ t
  refine ⟨a * c, mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero c.property),
    fun x ⟨γ, _, hx⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := hΛa _ hx
  refine ⟨c * r + a * γ * b, ?_⟩
  simp only [Algebra.smul_def, Units.smul_def] at hr hbc
  simp only [map_add, map_mul, hr, ← hbc]
  ring

/-- Over the orbits of the full unit group, `|N(λ)| ^ (-σ)` restricted to the `λ` with `d λ`
integral is summable for `σ > 1`: the orbit through `λ` is determined by the ideal `(d λ)`. -/
private theorem summable_indicator_isInteger_top {d : 𝓞 K} (hd : d ≠ 0) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun ω : MulAction.orbitRel.Quotient (⊤ : Subgroup (𝓞 K)ˣ) Kˣ ↦
      {x : Kˣ | IsLocalization.IsInteger (𝓞 K) ((d : K) * x)}.indicator
        (fun x ↦ |(Algebra.norm ℚ (x : K) : ℝ)| ^ (-σ)) ω.out := by
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd
  set B := {x : Kˣ | IsLocalization.IsInteger (𝓞 K) ((d : K) * x)}
  set T := {ω : MulAction.orbitRel.Quotient (⊤ : Subgroup (𝓞 K)ˣ) Kˣ | ω.out ∈ B}
  have hT : (fun ω : MulAction.orbitRel.Quotient (⊤ : Subgroup (𝓞 K)ˣ) Kˣ ↦
      B.indicator (fun x ↦ |(Algebra.norm ℚ (x : K) : ℝ)| ^ (-σ)) ω.out) =
      T.indicator fun ω ↦ |(Algebra.norm ℚ (ω.out : K) : ℝ)| ^ (-σ) := by
    ext ω
    by_cases h : ω.out ∈ B <;> simp [h, T]
  rw [hT, ← summable_subtype_iff_indicator]
  -- The integral generator `y` of `d λ`, and the nonzero ideal `(y)`.
  let y (ω : T) : 𝓞 K := ω.property.choose
  have hy (ω : T) : algebraMap (𝓞 K) K (y ω) = d * ω.val.out := ω.property.choose_spec
  have hy0 (ω : T) : y ω ≠ 0 := by
    intro h
    have := hy ω
    rw [h, map_zero, eq_comm] at this
    exact mul_ne_zero hdK ω.val.out.ne_zero this
  let I (ω : T) : (Ideal (𝓞 K))⁰ :=
    ⟨Ideal.span {y ω}, mem_nonZeroDivisors_of_ne_zero (by simpa using hy0 ω)⟩
  -- Equal ideals `(d λ) = (d λ')` force `λ' = u λ` for a unit `u`.
  have hinj : Function.Injective I := by
    intro ω ω' h
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (congrArg Subtype.val h)
    have hu' : (ω'.val.out : K) = (u : K) * ω.val.out := by
      have := congrArg (algebraMap (𝓞 K) K) hu
      rw [map_mul, hy, hy] at this
      exact mul_left_cancel₀ hdK (by rw [← this]; ring)
    refine Subtype.ext ?_
    rw [← Quotient.out_eq' ω.val, ← Quotient.out_eq' ω'.val, Quotient.eq'',
      MulAction.orbitRel_apply]
    refine ⟨⟨u⁻¹, Subgroup.mem_top _⟩, Units.ext ?_⟩
    beta_reduce
    rw [Subgroup.smul_def, Units.val_smul, hu', Units.smul_def, Algebra.smul_def, ← mul_assoc,
      ← map_mul, Units.inv_mul, map_one, one_mul]
  -- `|N(λ)| = N((d λ)) / |N(d)|`.
  have hval (ω : T) : |(Algebra.norm ℚ (ω.val.out : K) : ℝ)| ^ (-σ) =
      |(Algebra.norm ℚ (d : K) : ℝ)| ^ σ *
        (Ideal.absNorm ((I ω : Ideal (𝓞 K))) : ℝ) ^ (-σ) := by
    have hd' : 0 < |(Algebra.norm ℚ (d : K) : ℝ)| :=
      abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (by simpa using hd)))
    have hN : (Ideal.absNorm ((I ω : Ideal (𝓞 K))) : ℝ) =
        |(Algebra.norm ℚ (d : K) : ℝ)| * |(Algebra.norm ℚ (ω.val.out : K) : ℝ)| := by
      rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← abs_mul, ← Rat.cast_mul,
        ← map_mul, ← hy, ← Algebra.coe_norm_int, Rat.cast_intCast]
    rw [hN, Real.mul_rpow hd'.le (abs_nonneg _), ← mul_assoc, ← Real.rpow_add hd',
      add_neg_cancel, Real.rpow_zero, one_mul]
  exact (((summable_absNorm_rpow_ideal_iff (K := K)).mpr hσ).comp_injective hinj).mul_left _
    |>.congr fun ω ↦ (hval ω).symm

/-- **Absolute convergence.** Let `Γ` have finite index in the units, `Λ` be fractional and `μ`
have constant conjugate sum `μ(σ) + μ(conj ∘ σ) = w`. Then the Eisenstein series over unit orbits
converges absolutely for `Re s > 1 + w / 2`. -/
theorem summable_unitOrbitSeries [Γ.FiniteIndex] (hΛ : IsFractional (𝓞 K)⁰ Λ)
    {μ : AlgebraicInfinityType K} {w : ℤ} (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w)
    {s : ℂ} (hs : 1 + (w : ℝ) / 2 < s.re) :
    Summable fun q : MulAction.orbitRel.Quotient Γ Kˣ ↦
      ‖(unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out‖ := by
  obtain ⟨d, hd, hdS⟩ := exists_isInteger_mul_of_mem_unitOrbitSupport (Γ := Γ) (t := t) hΛ
  set σ := s.re - (w : ℝ) / 2
  have hσ : 1 < σ := by simp only [σ]; linarith
  set B := {x : Kˣ | IsLocalization.IsInteger (𝓞 K) ((d : K) * x)}
  set g : Kˣ → ℝ := B.indicator fun x ↦ |(Algebra.norm ℚ (x : K) : ℝ)| ^ (-σ)
  -- `g` is invariant under all units, since `B` is and `|N(u)| = 1`.
  have hg (u : (𝓞 K)ˣ) (x : Kˣ) : g (u • x) = g x := by
    have hB : u • x ∈ B ↔ x ∈ B := by
      have hu1 :
          algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * algebraMap (𝓞 K) K (u : 𝓞 K) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨(u⁻¹ : (𝓞 K)ˣ) * z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨u * z, ?_⟩⟩
      · rw [Units.val_smul, Units.smul_def, Algebra.smul_def] at hz
        rw [map_mul, hz]
        linear_combination ((d : K) * x) * hu1
      · rw [map_mul, hz, Units.val_smul, Units.smul_def, Algebra.smul_def, mul_left_comm]
    have hN : |(Algebra.norm ℚ ((u • x : Kˣ) : K) : ℝ)| = |(Algebra.norm ℚ (x : K) : ℝ)| := by
      rw [Units.val_smul, Units.smul_def, Algebra.smul_def, map_mul, Rat.cast_mul, abs_mul,
        ← Rat.cast_abs, NumberField.Units.norm,
        Rat.cast_one, one_mul]
    simp only [g]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hB.mpr hx), hN]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hB.mp hx)]
  have : Γ.IsFiniteRelIndex ⊤ :=
    ⟨by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero⟩
  have hgΓ : Summable fun q : MulAction.orbitRel.Quotient Γ Kˣ ↦ g q.out :=
    (TauCeti.MulAction.hasSum_orbitRelQuotient_of_le le_top (fun u _ x ↦ hg u x)
      ((summable_indicator_isInteger_top hd hσ).congr fun ω ↦
        (Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)).symm)).summable
  refine hgΓ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ ?_
  simp only [g]
  by_cases hq : q.out ∈ unitOrbitSupport Γ Λ t
  · rw [Set.indicator_of_mem hq, norm_unitOrbitTerm hw,
      Set.indicator_of_mem (show q.out ∈ B from hdS _ hq)]
    simp only [σ, neg_sub]
    exact le_of_eq (by ring_nf)
  · rw [Set.indicator_of_notMem hq, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _

/-! ### Homothety -/

/-- **Homothety.** For `c ∈ Kˣ` and `μ` trivial on `Γ`,
`E^μ(c t, s; c Λ, Γ) = c ^ μ |N(c)| ^ (-s) E^μ(t, s; Λ, Γ)`. -/
theorem unitOrbitSeries_map_mulLeft {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) (c : Kˣ) :
    unitOrbitSeries μ Γ (Λ.map (LinearMap.mulLeft (𝓞 K) (c : K))) ((c : K) * t) s =
      μ.embeddingCharacter c * ((|(Algebra.norm ℚ (c : K) : ℝ)| : ℝ) : ℂ) ^ (-s) *
        unitOrbitSeries μ Γ Λ t s := by
  set Λ' := Λ.map (LinearMap.mulLeft (𝓞 K) (c : K))
  -- Multiplication by `c` commutes with the units, so it permutes the `Γ`-orbits.
  have he (γ : Γ) (x : Kˣ) : Equiv.mulLeft c (γ • x) = MulEquiv.refl Γ γ • Equiv.mulLeft c x :=
    Units.ext (by simp [Subgroup.smul_def, Units.smul_def, Algebra.smul_def, mul_left_comm])
  set E := TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl Γ) (Equiv.mulLeft c) he
  have hmem (x : Kˣ) :
      c * x ∈ unitOrbitSupport Γ Λ' ((c : K) * t) ↔ x ∈ unitOrbitSupport Γ Λ t := by
    refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
    have : ((c * x : Kˣ) : K) - γ • ((c : K) * t) = (c : K) * ((x : K) - γ • t) := by
      simp only [Units.val_mul, Units.smul_def, Algebra.smul_def]
      ring
    rw [this, Submodule.mem_map]
    refine ⟨fun ⟨z, hz, hcz⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
    rwa [← mul_left_cancel₀ c.ne_zero hcz]
  have hterm (x : Kˣ) : unitOrbitTerm μ s (c * x) =
      μ.embeddingCharacter c * ((|(Algebra.norm ℚ (c : K) : ℝ)| : ℝ) : ℂ) ^ (-s) *
        unitOrbitTerm μ s x := by
    have h0 : 0 ≤ |(Algebra.norm ℚ (c : K) : ℝ)| := abs_nonneg _
    rw [unitOrbitTerm, unitOrbitTerm, map_mul, Units.val_mul, Units.val_mul, map_mul,
      Rat.cast_mul, abs_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow h0]
    ring
  rw [unitOrbitSeries, ← E.tsum_eq, unitOrbitSeries, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hEq : Quotient.mk'' (c * q.out) = E q := by
    conv_rhs => rw [← Quotient.out_eq' q]
    rw [TauCeti.MulAction.orbitRelQuotientCongr_mk]
    rfl
  rw [indicator_unitOrbitTerm_out_eq hμ s hEq]
  by_cases hq : q.out ∈ unitOrbitSupport Γ Λ t
  · rw [Set.indicator_of_mem ((hmem _).mpr hq), Set.indicator_of_mem hq, hterm]
  · rw [Set.indicator_of_notMem (fun h ↦ hq ((hmem _).mp h)), Set.indicator_of_notMem hq,
      mul_zero]

/-! ### Change of unit group -/

/-- **Change of unit group.** Let `Γ' ≤ Γ` with `Γ` of finite index and `[Γ : Γ']` finite, and
let `t'_i` represent the `Γ'`-orbits of `Γ t` modulo `Λ`: each `t'_i` lies in `Γ t + Λ`, every
point of `Γ t` is congruent modulo `Λ` to a point of some `Γ' t'_i`, and distinct `t'_i` lie in
distinct `Γ'`-orbits modulo `Λ`. If `μ` is trivial on `Γ`, then in the half-plane of absolute
convergence `∑_i E^μ(t'_i, s; Λ, Γ') = [Γ : Γ'] E^μ(t, s; Λ, Γ)`. -/
theorem sum_unitOrbitSeries_of_le {Γ' : Subgroup (𝓞 K)ˣ} (hΓ' : Γ' ≤ Γ) [Γ.FiniteIndex]
    [Γ'.IsFiniteRelIndex Γ] {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (hΛ : IsFractional (𝓞 K)⁰ Λ) {w : ℤ} (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w)
    {s : ℂ} (hs : 1 + (w : ℝ) / 2 < s.re) {ι : Type*} [Fintype ι] (t' : ι → K)
    (h₁ : ∀ i, ∃ γ ∈ Γ, t' i - γ • t ∈ Λ)
    (h₂ : ∀ γ ∈ Γ, ∃ i, ∃ γ' ∈ Γ', γ • t - γ' • t' i ∈ Λ)
    (h₃ : ∀ i j, ∀ γ' ∈ Γ', t' i - γ' • t' j ∈ Λ → i = j) :
    ∑ i, unitOrbitSeries μ Γ' Λ (t' i) s = Γ'.relIndex Γ * unitOrbitSeries μ Γ Λ t s := by
  have : Γ'.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index hΓ']
    exact mul_ne_zero Subgroup.relIndex_ne_zero Subgroup.index_ne_zero⟩
  -- The support of `t` is the disjoint union of the supports of the `t'_i`.
  have hsub (i : ι) : unitOrbitSupport Γ' Λ (t' i) ⊆ unitOrbitSupport Γ Λ t := by
    rintro x ⟨γ', hγ', hx⟩
    obtain ⟨γ, hγ, hi⟩ := h₁ i
    refine ⟨γ' * γ, Γ.mul_mem (hΓ' hγ') hγ, ?_⟩
    simpa [mul_smul, smul_sub] using Λ.add_mem hx (Λ.smul_of_tower_mem γ' hi)
  have hcover (x : Kˣ) (hx : x ∈ unitOrbitSupport Γ Λ t) :
      ∃ i, x ∈ unitOrbitSupport Γ' Λ (t' i) := by
    obtain ⟨γ, hγ, hx⟩ := hx
    obtain ⟨i, γ', hγ', hi⟩ := h₂ γ hγ
    exact ⟨i, γ', hγ', by simpa using Λ.add_mem hx hi⟩
  have hdisj (x : Kˣ) {i j : ι} (hi : x ∈ unitOrbitSupport Γ' Λ (t' i))
      (hj : x ∈ unitOrbitSupport Γ' Λ (t' j)) : i = j := by
    obtain ⟨γ₁, hγ₁, h₁'⟩ := hi
    obtain ⟨γ₂, hγ₂, h₂'⟩ := hj
    refine h₃ i j (γ₁⁻¹ * γ₂) (Γ'.mul_mem (Γ'.inv_mem hγ₁) hγ₂) ?_
    have := Λ.smul_of_tower_mem γ₁⁻¹ (Λ.sub_mem h₂' h₁')
    simpa [mul_smul, smul_sub] using this
  have hpoint (q : MulAction.orbitRel.Quotient Γ' Kˣ) :
      ∑ i, (unitOrbitSupport Γ' Λ (t' i)).indicator (unitOrbitTerm μ s) q.out =
        (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out := by
    by_cases hq : q.out ∈ unitOrbitSupport Γ Λ t
    · obtain ⟨i, hi⟩ := hcover _ hq
      rw [Finset.sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem
        (fun hj ↦ hji (hdisj _ hj hi)) _) (by simp), Set.indicator_of_mem hi,
        Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun h ↦ hq (hsub i h)) _
  rw [Finset.sum_congr rfl fun i _ ↦ unitOrbitSeries_def (Γ := Γ') (t := t' i) μ s,
    ← Summable.tsum_finsetSum fun i _ ↦ (summable_unitOrbitSeries hΛ hw hs).of_norm,
    tsum_congr hpoint, unitOrbitSeries, ← nsmul_eq_mul]
  exact (TauCeti.MulAction.hasSum_orbitRelQuotient_of_le hΓ'
    (fun γ hγ x ↦ indicator_unitOrbitTerm_smul hμ s hγ x)
    (summable_unitOrbitSeries hΛ hw hs)).tsum_eq

/-- **Change of unit group when `Γ` fixes `t` modulo `Λ`.** If `γ t ≡ t` modulo `Λ` for every
`γ ∈ Γ`, then for `Γ' ≤ Γ` of finite index and `μ` trivial on `Γ`, in the half-plane of absolute
convergence `E^μ(t, s; Λ, Γ') = [Γ : Γ'] E^μ(t, s; Λ, Γ)`. -/
theorem unitOrbitSeries_of_le {Γ' : Subgroup (𝓞 K)ˣ} (hΓ' : Γ' ≤ Γ) [Γ.FiniteIndex]
    [Γ'.IsFiniteRelIndex Γ] {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (hΛ : IsFractional (𝓞 K)⁰ Λ) {w : ℤ} (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w)
    {s : ℂ} (hs : 1 + (w : ℝ) / 2 < s.re) (ht : ∀ γ ∈ Γ, γ • t - t ∈ Λ) :
    unitOrbitSeries μ Γ' Λ t s = Γ'.relIndex Γ * unitOrbitSeries μ Γ Λ t s := by
  simpa using sum_unitOrbitSeries_of_le hΓ' hμ hΛ hw hs (fun _ : Unit ↦ t)
    (fun _ ↦ ⟨1, Γ.one_mem, by simp⟩) (fun γ hγ ↦ ⟨(), 1, Γ'.one_mem, by simpa using ht γ hγ⟩)
    (fun _ _ _ _ _ ↦ rfl)

end TauCeti.EisensteinKronecker
