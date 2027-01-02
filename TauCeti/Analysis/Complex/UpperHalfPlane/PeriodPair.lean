/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Map
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Strip

/-!
# The period lattice of a point of the upper half-plane

A point `z` of the upper half-plane determines the period pair `(z, 1)`
(`UpperHalfPlane.periodPair`), whose lattice is `ℤ z + ℤ`. With `q = e^(2π i z)`, the exponential
map `x ↦ e^(2π i x)` identifies `ℂ / (ℤ z + ℤ)` with `ℂˣ / q^ℤ`
(`UpperHalfPlane.latticeQuotientEquivZPowers`).

Under `γ ∈ SL(2, ℤ)` the lattice of `γ z` is `(c z + d)⁻¹ (ℤ z + ℤ)`
(`UpperHalfPlane.div_denom_mem_lattice_periodPair_smul_iff`,
`UpperHalfPlane.lattice_periodPair_smul`), and conversely two lattices `ℤ z + ℤ` and `ℤ z' + ℤ` are
homothetic only if `z` and `z'` lie in the same `SL(2, ℤ)`-orbit
(`UpperHalfPlane.exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq`).

For the real image `g` of `A ∈ GL(2, ℤ)`, the map `z ↦ denom g τ * σ g z` takes the lattice at
`g • τ` onto the lattice at `τ`, with coordinate change `y ↦ y ᵥ* A`. Here `σ g` is complex
conjugation for negative determinant and the identity for positive determinant.

More generally, `ℂˣ` acts on period pairs by rescaling, `c • (ω₁, ω₂) = (c ω₁, c ω₂)`, with
lattice `c Λ`; this multiplies the lattice sums `G n` by `c⁻ⁿ`, `℘(c z)` by `c⁻²`, `℘'(c z)` by
`c⁻³`, `℘''(c z)` by `c⁻⁴`, and `ζ(c z)` and the quasi-periods by `c⁻¹`, and every lattice is a
rescaling of `ℤ τ + ℤ` for some `τ` in the upper half-plane. For `c Λ ⊆ Λ'` the index `[Λ' : c Λ]`
is the absolute value of the determinant of `c` in the two lattice bases, so it is finite.

For the lattice series over integer pairs, row sums, and holomorphicity of division values, see
`TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series`. For homothety classes and complex
multiplier orders, see `TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Homothety`.

## Main definitions

* `UpperHalfPlane.periodPair`: the period pair `(z, 1)`.
* `UpperHalfPlane.latticeQuotientEquivZPowers`: for `q = e^(2π i z)`, the map `x ↦ e^(2π i x)`
  induces `ℂ / (ℤ z + ℤ) ≃ ℂˣ / q^ℤ`.
* `PeriodPair.instMulActionUnitsComplex`: the rescaling action `c • (ω₁, ω₂) = (c ω₁, c ω₂)`.
* `PeriodPair.latticeSMulEquiv`: multiplication by `c` from the lattice of `L` to that of `c • L`.

## Main results

* `UpperHalfPlane.exists_sin_pi_mul_sub_eq_zero_iff_mem_lattice_periodPair` identifies the
  union of the zero sets of `sin(π(z − nτ))` over `n ∈ ℤ` with the period lattice `ℤ + τℤ`.
  In particular, none of these sines vanishes at a half-integer
  (`UpperHalfPlane.sin_pi_mul_intCast_add_half_sub_ne_zero`).
* `UpperHalfPlane.weierstrassP_periodPair_div_eq_val`: the division value
  `℘((b₀ z + b₁) / N; ℤ z + ℤ)` depends only on `b ∈ ℤ²` modulo `N`.
* `UpperHalfPlane.mem_zpowers_iff_mem_lattice_periodPair`,
  `UpperHalfPlane.exists_cexp_eq_zpow_iff_mem_lattice_periodPair`: for `q = e^(2π i z)`, the map
  `x ↦ e^(2π i x)` carries exactly the lattice `ℤ z + ℤ` into `q^ℤ`.
* `UpperHalfPlane.intCast_mul_smul_add_intCast`: the lattice points of `γ z` in terms of those
  of `z`.
* `UpperHalfPlane.div_denom_mem_lattice_periodPair_smul_iff`: the lattice of `γ z` is
  `(c z + d)⁻¹` times that of `z`.
* `UpperHalfPlane.denom_mul_σ_periodMap` gives the coordinate formula for `GL(2, ℤ)`.
* `UpperHalfPlane.mem_lattice_periodPair_smul_iff` gives the corresponding lattice membership
  equivalence.
* `PeriodPair.lattice_smul`: the lattice of `c • L` is `c Λ`.
* `PeriodPair.relIndex_lattice_smul_eq_natAbs`, `PeriodPair.relIndex_lattice_smul_ne_zero`: for
  `c Λ ⊆ Λ'`, the index `[Λ' : c Λ]` is the absolute value of the determinant of the integer
  matrix of `c` in the two lattice bases, and is finite.
* `PeriodPair.relIndex_div_mul_mem_lattice`: with `n = [Λ' : c Λ]`, `(n / c) Λ' ⊆ Λ`.
* `PeriodPair.G_smul`, `PeriodPair.g₂_smul`, `PeriodPair.g₃_smul`,
  `PeriodPair.weierstrassP_smul`, `PeriodPair.derivWeierstrassP_smul`,
  `PeriodPair.deriv_derivWeierstrassP_smul`: rescaling the lattice by `c` rescales `G n` by `c⁻ⁿ`,
  `℘` by `c⁻²`, `℘'` by `c⁻³` and `℘''` by `c⁻⁴`.
* `PeriodPair.exists_smul_g₂_eq_and_g₃_eq`, `PeriodPair.g₂_mul_g₃_div_mul_weierstrassP_smul`: a
  lattice with `g₂ g₃ ≠ 0` is homothetic to one with `g₂ = g₃`, and the Weber function
  `g₂ g₃ / (g₂³ - 27 g₃²) · ℘` is homothety invariant.
* `PeriodPair.weierstrassZeta_smul`, `PeriodPair.quasiPeriod_smul`: rescaling the lattice by `c`
  rescales `ζ` and the quasi-periods by `c⁻¹`.
* `PeriodPair.G_eq_of_lattice_eq`, `PeriodPair.weierstrassP_eq_of_lattice_eq`,
  `PeriodPair.derivWeierstrassP_eq_of_lattice_eq`: the lattice sums, `℘` and `℘'` depend only on
  the lattice.
* `PeriodPair.lattice_smul_eq_self_of_pow_eq_one`: if a primitive `n`-th root of unity preserves a
  lattice, so does every `n`-th root of unity.
* `PeriodPair.exists_lattice_eq_smul_periodPair`: every lattice is homothetic to `ℤ τ + ℤ`.
* `UpperHalfPlane.lattice_periodPair_smul`: the lattice of `γ z` is `(c z + d)⁻¹ (ℤ z + ℤ)`, as a
  rescaled period pair.
* `UpperHalfPlane.intCast_mul_add_intCast_eq_zero_iff`: `z` and `1` are linearly independent
  over `ℤ`.
* `UpperHalfPlane.exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq`: homothetic lattices
  `ℤ z + ℤ` and `ℤ z' + ℤ` are related by `SL(2, ℤ)`.
* `UpperHalfPlane.lattice_I_smul_periodPair_I`, `UpperHalfPlane.lattice_ρ_smul_periodPair_ρ`: the
  lattices `ℤ i + ℤ` and `ℤ ρ + ℤ` are preserved by multiplication by `i` and by `ρ`.
* `TauCeti.contMDiff_periodPair_periodMap_apply`: the periods `m τ(y) + k` of a `C^n` map
  `τ : Y → ℍ` are `C^n`.

## References

* [GenusOneModularMarking] from Lean Low-Dimensional Topology treats determinant one
  ([Apache 2.0 license][reference-license]).

[GenusOneModularMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneModularMarking.lean#L55-L99
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

noncomputable section

open Complex PeriodPair Matrix UpperHalfPlane
open scoped MatrixGroups Real

namespace UpperHalfPlane

/-- The period pair `(z, 1)` of a point `z` of the upper half-plane; its lattice is `ℤ z + ℤ`. -/
def periodPair (z : ℍ) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
    have hs : s = 0 := by
      have him := congrArg Complex.im h
      simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_one, Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_right z.im_pos.ne'
    subst hs
    simpa using h

@[simp]
lemma periodPair_ω₁ (z : ℍ) : z.periodPair.ω₁ = z := (rfl)

@[simp]
lemma periodPair_ω₂ (z : ℍ) : z.periodPair.ω₂ = 1 := (rfl)

/-- The period ratio `1 / τ` of `(τ, 1)` has negative imaginary part. -/
lemma periodPair_im_div_neg (τ : ℍ) : (τ.periodPair.ω₂ / τ.periodPair.ω₁).im < 0 := by
  simpa [one_div] using τ.im_inv_neg_coe_pos

/-- The points `m z + n` with `m n : ℤ` lie in the lattice of `z.periodPair`. -/
lemma intCast_mul_add_intCast_mem_lattice_periodPair (z : ℍ) (m n : ℤ) :
    (m : ℂ) * z + n ∈ z.periodPair.lattice :=
  mem_lattice.mpr ⟨m, n, by simp⟩

/-- The translated sines `sin(π(z − nτ))` vanish for some integer `n` exactly when
`z` belongs to the period lattice `ℤ + τℤ`. -/
lemma exists_sin_pi_mul_sub_eq_zero_iff_mem_lattice_periodPair (τ : ℍ) {z : ℂ} :
    (∃ n : ℤ, sin (π * (z - n * τ)) = 0) ↔ z ∈ τ.periodPair.lattice := by
  rw [Complex.exists_sin_pi_mul_sub_eq_zero_iff, mem_lattice]
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, add_comm _ _⟩
  · rintro ⟨n, m, h⟩
    exact ⟨m, n, h.symm.trans (add_comm _ _)⟩

/-- For every integer `n`, the translated sine `sin(π(z − nτ))` is nonzero at each
half-integer `z = k + 1/2`. -/
lemma sin_pi_mul_intCast_add_half_sub_ne_zero (τ : ℍ) (k n : ℤ) :
    sin (π * ((k + 1 / 2 : ℂ) - n * τ)) ≠ 0 := by
  intro h
  have hz := τ.exists_sin_pi_mul_sub_eq_zero_iff_mem_lattice_periodPair.mp ⟨n, h⟩
  apply τ.periodPair.ω₂_div_two_notMem_lattice
  simpa using τ.periodPair.lattice.sub_mem hz
    (intCast_mul_add_intCast_mem_lattice_periodPair τ 0 k)

/-- **The division values of `℘` depend only on the residue class.** For `b ∈ ℤ²`, the value
`℘((b₀ z + b₁) / N; ℤ z + ℤ)` is the value at the least nonnegative residues of `b` modulo `N`:
the two division points differ by a lattice vector. For `N = 0` both sides are `℘(0)`. -/
theorem weierstrassP_periodPair_div_eq_val {N : ℕ} (b : Fin 2 → ℤ) (z : ℍ) :
    ℘[z.periodPair] (((b 0 : ℂ) * z + b 1) / N) =
      ℘[z.periodPair] (((b 0 : ZMod N).val * (z : ℂ) + (b 1 : ZMod N).val) / N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have : NeZero N := ⟨hN⟩
  have h := z.periodPair.div_mem_lattice_of_intCast_eq_zero (N := N)
    (m := b 0 - (b 0 : ZMod N).val) (n := b 1 - (b 1 : ZMod N).val) (by simp) (by simp)
  rw [← z.periodPair.weierstrassP_sub_coe (((b 0 : ℂ) * z + b 1) / N) ⟨_, h⟩]
  congr 1
  push_cast [periodPair_ω₁, periodPair_ω₂]
  ring

/-- **The lattice `ℤ z + ℤ` and the powers of `q`**: with `q = e^(2π i z)` and `t = e^(2π i x)`,
the unit `t` is an integer power of `q` exactly when `x ∈ ℤ z + ℤ`. -/
theorem mem_zpowers_iff_mem_lattice_periodPair (z : ℍ) {x : ℂ} {q t : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) (ht : (t : ℂ) = cexp (2 * π * Complex.I * x)) :
    t ∈ Subgroup.zpowers q ↔ x ∈ z.periodPair.lattice := by
  rw [Subgroup.mem_zpowers_iff, mem_lattice, periodPair_ω₁, periodPair_ω₂]
  constructor
  · rintro ⟨m, hm⟩
    have h := congrArg Units.val hm
    rw [Units.val_zpow_eq_zpow_val, hq, ht, ← Complex.exp_intCast_mul,
      Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨m, -n, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
    push_cast
    linear_combination hn
  · rintro ⟨m, n, hmn⟩
    refine ⟨m, Units.val_injective ?_⟩
    rw [Units.val_zpow_eq_zpow_val, hq, ht, ← hmn, ← Complex.exp_intCast_mul,
      show 2 * π * Complex.I * (m * (z : ℂ) + n * 1) =
        m * (2 * π * Complex.I * z) + n * (2 * π * Complex.I) by ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `e^(2π i x)` is an integer power of `q = e^(2π i z)` exactly when `x ∈ ℤ z + ℤ`: the form of
`UpperHalfPlane.mem_zpowers_iff_mem_lattice_periodPair` for complex numbers. -/
theorem exists_cexp_eq_zpow_iff_mem_lattice_periodPair (z : ℍ) (x : ℂ) :
    (∃ k : ℤ, cexp (2 * π * I * x) = cexp (2 * π * I * z) ^ k) ↔ x ∈ z.periodPair.lattice := by
  rw [← mem_zpowers_iff_mem_lattice_periodPair z (q := Units.mk0 _ (exp_ne_zero (2 * π * I * z)))
    (t := Units.mk0 _ (exp_ne_zero (2 * π * I * x))) rfl rfl, Subgroup.mem_zpowers_iff]
  exact exists_congr fun k ↦ ⟨fun h ↦ Units.ext (by simp [h]),
    fun h ↦ by simpa using (congrArg Units.val h).symm⟩

/-- Two logarithmic parameters for the same multiplicative shift give the same normalized
period lattice. -/
theorem lattice_periodPair_eq_of_exp_two_pi_I_eq {τ τ' : ℍ}
    (h : cexp (2 * π * I * τ) = cexp (2 * π * I * τ')) :
    τ.periodPair.lattice = τ'.periodPair.lattice := by
  ext x
  let q := Units.mk0 _ (exp_ne_zero (2 * π * I * τ))
  let t := Units.mk0 _ (exp_ne_zero (2 * π * I * x))
  exact (mem_zpowers_iff_mem_lattice_periodPair τ (q := q) (t := t) rfl rfl).symm.trans
    (mem_zpowers_iff_mem_lattice_periodPair τ' (q := q) (t := t) h rfl)

/-- Every class of `ℂˣ / q^ℤ` is represented by an exponential `e^(2π i x)`. -/
private lemma surjective_mk_comp_expTwoPiIMulHom (q : ℂˣ) :
    Function.Surjective ((QuotientGroup.mk' (Subgroup.zpowers q)).toAdditive.comp
      TauCeti.expTwoPiIMulHom) :=
  (QuotientGroup.mk'_surjective _).comp TauCeti.surjective_expTwoPiIMulHom

/-- The exponential `e^(2π i x)` is a power of `q = e^(2π i z)` exactly when `x ∈ ℤ z + ℤ`. -/
private lemma lattice_eq_ker_expTwoPiIMulHom (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) :
    z.periodPair.lattice.toAddSubgroup = ((QuotientGroup.mk' (Subgroup.zpowers q)).toAdditive.comp
      TauCeti.expTwoPiIMulHom).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, TauCeti.expTwoPiIMulHom_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, ofMul_eq_zero, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, mem_zpowers_iff_mem_lattice_periodPair z hq rfl]
  rfl

/-- **The exponential uniformisation `ℂ / (ℤ z + ℤ) ≃ ℂˣ / q^ℤ`.** For `z ∈ ℍ` and
`q = e^(2π i z)`, the map `x ↦ e^(2π i x)` induces an isomorphism from the quotient of `ℂ` by the
lattice `ℤ z + ℤ` onto the quotient of `ℂˣ` by the powers of `q`, written additively. -/
def latticeQuotientEquivZPowers (z : ℍ) {q : ℂˣ} (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) :
    (ℂ ⧸ z.periodPair.lattice.toAddSubgroup) ≃+ Additive (ℂˣ ⧸ Subgroup.zpowers q) :=
  -- naming the codomain lets the additive structure of `Additive (ℂˣ ⧸ q^ℤ)` unify directly
  QuotientAddGroup.liftEquiv (H := Additive (ℂˣ ⧸ Subgroup.zpowers q)) _
    (surjective_mk_comp_expTwoPiIMulHom q)
    (lattice_eq_ker_expTwoPiIMulHom z hq)

/-- `UpperHalfPlane.latticeQuotientEquivZPowers` sends the class of `x` to the class of
`e^(2π i x)`. -/
@[simp]
theorem latticeQuotientEquivZPowers_mk (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) (x : ℂ) :
    latticeQuotientEquivZPowers z hq x =
      .ofMul ↑(Units.mk0 (cexp (2 * π * Complex.I * x)) (Complex.exp_ne_zero _)) := by
  rw [latticeQuotientEquivZPowers, QuotientAddGroup.liftEquiv_mk, AddMonoidHom.comp_apply,
    TauCeti.expTwoPiIMulHom_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    QuotientGroup.mk'_apply]

/-- The inverse of `UpperHalfPlane.latticeQuotientEquivZPowers` sends the class of `e^(2π i x)` to
the class of `x`. -/
@[simp]
theorem latticeQuotientEquivZPowers_symm_ofMul (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) (x : ℂ) :
    (latticeQuotientEquivZPowers z hq).symm
        (.ofMul ↑(Units.mk0 (cexp (2 * π * Complex.I * x)) (Complex.exp_ne_zero _))) = x := by
  rw [AddEquiv.symm_apply_eq, latticeQuotientEquivZPowers_mk]

/-- In the coordinates of `γ z`, the lattice point `y₀ γz + y₁` is `(y γ)₀ z + (y γ)₁` divided by
`c z + d`. -/
lemma intCast_mul_smul_add_intCast (γ : SL(2, ℤ)) (z : ℍ) (y : Fin 2 → ℤ) :
    (y 0 : ℂ) * ↑(γ • z) + y 1 =
      (((y ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℂ) * z +
        (y ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1) / denom γ z := by
  simpa [EisensteinSeries.eisSummand, div_eq_inv_mul] using
    EisensteinSeries.eisSummand_SL2_apply (-1) y γ z

/-- The lattice of `γ z` is `(c z + d)⁻¹` times that of `z`. -/
lemma div_denom_mem_lattice_periodPair_smul_iff (γ : SL(2, ℤ)) (z : ℍ) (x : ℂ) :
    x / denom γ z ∈ (γ • z).periodPair.lattice ↔ x ∈ z.periodPair.lattice := by
  have hD := denom_ne_zero γ z
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
    have h' := intCast_mul_smul_add_intCast γ z ![m, n]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, periodPair_ω₁, periodPair_ω₂,
      mul_one] at h' hmn
    rw [hmn, div_left_inj₀ hD] at h'
    rw [h']
    exact intCast_mul_add_intCast_mem_lattice_periodPair z _ _
  · intro h
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp h
    -- the integer pair `y = (m, n) γ⁻¹` has `y γ = (m, n)`
    set y : Fin 2 → ℤ := ![m, n] ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
    have hy : y ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = ![m, n] := by
      rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
    have h' := intCast_mul_smul_add_intCast γ z y
    rw [hy] at h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, periodPair_ω₁, periodPair_ω₂,
      mul_one] at h' ⊢
    rw [← h']
    exact intCast_mul_add_intCast_mem_lattice_periodPair (γ • z) _ _

/-- For the real image `g` of `A`, multiplication by `denom g τ` after `σ g` changes the row
of integer coordinates `y` in `(g • τ, 1)` to `y ᵥ* A` in `(τ, 1)`. -/
theorem denom_mul_σ_periodMap (A : GL (Fin 2) ℤ) (τ : ℍ) (y : Fin 2 → ℤ) :
    denom (GeneralLinearGroup.map (Int.castRingHom ℝ) A) τ *
        σ (GeneralLinearGroup.map (Int.castRingHom ℝ) A)
          ((GeneralLinearGroup.map (Int.castRingHom ℝ) A • τ).periodPair.periodMap (y 0, y 1)) =
      τ.periodPair.periodMap ((y ᵥ* A.val) 0, (y ᵥ* A.val) 1) := by
  set g := GeneralLinearGroup.map (Int.castRingHom ℝ) A
  have hnum : denom g τ * σ g (↑(g • τ) : ℂ) = num g τ := by
    rw [coe_smul, σ_sq, mul_div_cancel₀ _ (denom_ne_zero g τ)]
  simp only [PeriodPair.periodMap_apply, periodPair_ω₁, periodPair_ω₂, mul_one, map_add, map_mul,
    map_intCast, mul_add, mul_left_comm (denom g τ), hnum]
  simp only [g, num, denom, GeneralLinearGroup.map_apply, Int.coe_castRingHom,
    Complex.ofReal_intCast, vecMul_apply_eq_sum, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  ring

/-- For the real image `g` of `A`, `z` belongs to the normalized lattice at `g • τ`
if and only if `denom g τ * σ g z` belongs to the normalized lattice at `τ`. -/
theorem mem_lattice_periodPair_smul_iff (A : GL (Fin 2) ℤ) (τ : ℍ) (z : ℂ) :
    z ∈ (GeneralLinearGroup.map (Int.castRingHom ℝ) A • τ).periodPair.lattice ↔
      denom (GeneralLinearGroup.map (Int.castRingHom ℝ) A) τ *
        σ (GeneralLinearGroup.map (Int.castRingHom ℝ) A) z ∈ τ.periodPair.lattice := by
  set g := GeneralLinearGroup.map (Int.castRingHom ℝ) A
  rw [← (g • τ).periodPair.range_periodMap, ← τ.periodPair.range_periodMap]
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨_, (denom_mul_σ_periodMap A τ ![m, n]).symm⟩
  · rintro ⟨⟨m, n⟩, hz⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin 2 → ℤ, y ᵥ* A.val = ![m, n] :=
      vecMul_surjective_iff_isUnit.mpr A.isUnit ![m, n]
    refine ⟨(y 0, y 1), EquivLike.injective (σ g) (mul_left_cancel₀ (denom_ne_zero g τ) ?_)⟩
    rw [denom_mul_σ_periodMap A τ y, hy]
    exact hz

end UpperHalfPlane

/-! ### Rescaling a period pair -/

namespace PeriodPair

@[ext]
lemma ext {L L' : PeriodPair} (h₁ : L.ω₁ = L'.ω₁) (h₂ : L.ω₂ = L'.ω₂) : L = L' := by
  cases L
  cases L'
  congr

/-- Multiplying a period pair by a nonzero complex number: `c • (ω₁, ω₂) = (c ω₁, c ω₂)`. Its
lattice is `c Λ` (`PeriodPair.lattice_smul`). -/
instance instSMulUnitsComplex : SMul ℂˣ PeriodPair where
  smul c L :=
    { ω₁ := c * L.ω₁
      ω₂ := c * L.ω₂
      indep := by
        convert L.indep.map' (LinearMap.mulLeft ℝ (c : ℂ))
          (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ c.ne_zero)) using 1
        ext i
        fin_cases i <;> rfl }

variable (L : PeriodPair) (c : ℂˣ)

@[simp]
lemma smul_ω₁ : (c • L).ω₁ = c * L.ω₁ := rfl

@[simp]
lemma smul_ω₂ : (c • L).ω₂ = c * L.ω₂ := rfl

/-- The rescaling action of `ℂˣ` on period pairs. -/
instance instMulActionUnitsComplex : MulAction ℂˣ PeriodPair where
  one_smul L := by ext <;> simp
  mul_smul c d L := by ext <;> simp [mul_assoc]

/-- The lattice of `c • L` is the image of the lattice of `L` under multiplication by `c`. -/
lemma lattice_smul : (c • L).lattice = L.lattice.map (LinearMap.mulLeft ℤ (c : ℂ)) := by
  simp [lattice, Submodule.map_span]

/-- Multiplication by `c` identifies the lattices of `L` and of `c • L`. -/
def latticeSMulEquiv : L.lattice ≃ₗ[ℤ] (c • L).lattice :=
  (Submodule.equivMapOfInjective _ (mul_right_injective₀ c.ne_zero) L.lattice).trans
    (LinearEquiv.ofEq _ _ (L.lattice_smul c).symm)

@[simp]
lemma coe_latticeSMulEquiv (l : L.lattice) : (L.latticeSMulEquiv c l : ℂ) = c * l := by
  simp only [latticeSMulEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact Submodule.coe_equivMapOfInjective_apply ..

@[simp]
lemma mul_mem_lattice_smul_iff {x : ℂ} : (c : ℂ) * x ∈ (c • L).lattice ↔ x ∈ L.lattice := by
  rw [lattice_smul, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ mul_right_injective₀ c.ne_zero hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

/-- The lattice of `c • L` consists of the products `c w` with `w` in the lattice of `L`. -/
lemma mem_lattice_smul_iff {z : ℂ} : z ∈ (c • L).lattice ↔ ∃ w ∈ L.lattice, (c : ℂ) * w = z := by
  simp [lattice_smul]

/-- **The index as a determinant.** If `c ω₁ = a ω₁' + b ω₂'` and `c ω₂ = e ω₁' + f ω₂'`, then
`[Λ' : c Λ] = |a f - b e|`. -/
theorem relIndex_lattice_smul_eq_natAbs {L L' : PeriodPair} (c : ℂˣ) {a b e f : ℤ}
    (hab : (a : ℂ) * L'.ω₁ + b * L'.ω₂ = c * L.ω₁)
    (hef : (e : ℂ) * L'.ω₁ + f * L'.ω₂ = c * L.ω₂) :
    (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup = (a * f - b * e).natAbs := by
  have hle : (c • L).lattice.toAddSubgroup ≤ L'.lattice.toAddSubgroup := by
    intro x hx
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp hx
    refine mem_lattice.mpr ⟨m * a + n * e, m * b + n * f, ?_⟩
    simp only [smul_ω₁, smul_ω₂]
    push_cast
    linear_combination (m : ℂ) * hab + (n : ℂ) * hef
  -- transport the bases `ω₁, ω₂` to the `ℤ`-submodules `toIntSubmodule` used by `relIndex`
  let φ (L : PeriodPair) : L.lattice ≃ₗ[ℤ] AddSubgroup.toIntSubmodule L.lattice.toAddSubgroup :=
    LinearEquiv.ofEq _ _ (Submodule.toAddSubgroup_toIntSubmodule _).symm
  rw [AddSubgroup.relIndex_eq_natAbs_det _ _ hle ((c • L).latticeBasis.map (φ (c • L)))
    (L'.latticeBasis.map (φ L')), Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply,
    LinearEquiv.trans_apply]
  obtain ⟨h₁, h₂⟩ := latticeBasis_repr_eq (L := L') (m := a) (n := b)
    (x := (φ L').symm ⟨_, hle (φ (c • L) ((c • L).latticeBasis 0)).property⟩)
    (by simp only [φ, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]; simpa using hab)
  obtain ⟨h₃, h₄⟩ := latticeBasis_repr_eq (L := L') (m := e) (n := f)
    (x := (φ L').symm ⟨_, hle (φ (c • L) ((c • L).latticeBasis 1)).property⟩)
    (by simp only [φ, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]; simpa using hef)
  rw [h₁, h₂, h₃, h₄, mul_comm e b]

/-- Rescaling both lattices by the same `c` does not change their relative index:
`[c Λ' : c Λ] = [Λ' : Λ]`. -/
@[simp]
theorem relIndex_lattice_smul_lattice_smul (L L' : PeriodPair) (c : ℂˣ) :
    (c • L).lattice.toAddSubgroup.relIndex (c • L').lattice.toAddSubgroup =
      L.lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup := by
  rw [lattice_smul, lattice_smul, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
  exact AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ c.ne_zero)

/-- **The index is finite.** For `c ≠ 0` with `c Λ ⊆ Λ'`, the index `[Λ' : c Λ]` is finite. -/
theorem relIndex_lattice_smul_ne_zero {L L' : PeriodPair} (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup ≠ 0 := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (h _ L.ω₁_mem_lattice)
  obtain ⟨e, f, hef⟩ := mem_lattice.mp (h _ L.ω₂_mem_lattice)
  rw [relIndex_lattice_smul_eq_natAbs c hab hef, Int.natAbs_ne_zero]
  -- the determinant is nonzero since `c ω₁` and `c ω₂` are linearly independent over `ℝ`
  intro hD
  have hD' : (a : ℂ) * f - b * e = 0 := by exact_mod_cast hD
  have hind := LinearIndependent.pair_iff.mp (c • L).indep
  obtain ⟨-, hb⟩ := hind (f : ℝ) (-b : ℝ) (by
    simp only [smul_ω₁, smul_ω₂, Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    linear_combination (-(f : ℂ)) * hab + (b : ℂ) * hef + hD' * L'.ω₁)
  obtain ⟨-, ha⟩ := hind (-e : ℝ) (a : ℝ) (by
    simp only [smul_ω₁, smul_ω₂, Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    linear_combination (e : ℂ) * hab - (a : ℂ) * hef + hD' * L'.ω₂)
  have ha' : (a : ℂ) = 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) = 0 := by simpa using hb
  have hc : (c : ℂ) * L.ω₁ = 0 := by rw [← hab, ha', hb']; ring
  exact mul_ne_zero c.ne_zero (by simpa using L.indep.ne_zero 0) hc

/-- With `n = [Λ' : c Λ]`, multiplication by `n / c` maps `Λ'` into `Λ`. -/
lemma relIndex_div_mul_mem_lattice {L L' : PeriodPair} (c : ℂˣ) {z : ℂ} (hz : z ∈ L'.lattice) :
    ((c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup / (c : ℂ)) * z ∈
      L.lattice := by
  have hn := AddSubgroup.nsmul_relIndex_mem (c • L).lattice.toAddSubgroup
    (K := L'.lattice.toAddSubgroup) (g := z) hz
  have key : ((c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup : ℂ) * z =
      c * ((c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup / (c : ℂ) * z) := by
    field_simp [c.ne_zero]
  rwa [Submodule.mem_toAddSubgroup, nsmul_eq_mul, key, mul_mem_lattice_smul_iff] at hn

/-- With `n = [Λ' : c Λ]`, the scalar `n / c` is nonzero. -/
lemma relIndex_div_ne_zero {L L' : PeriodPair} (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    ((c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup / (c : ℂ)) ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr (relIndex_lattice_smul_ne_zero c h)) c.ne_zero

/-- The lattice sums `G n` are homogeneous of degree `-n` in the lattice. -/
@[simp]
lemma G_smul (n : ℕ) : (c • L).G n = L.G n / (c : ℂ) ^ n := by
  rw [G, G, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq, div_eq_mul_inv, ← tsum_mul_right]
  simp [mul_pow, mul_comm]

@[simp]
lemma g₂_smul : (c • L).g₂ = L.g₂ / (c : ℂ) ^ 4 := by
  rw [g₂, g₂, G_smul, mul_div_assoc]

@[simp]
lemma g₃_smul : (c • L).g₃ = L.g₃ / (c : ℂ) ^ 6 := by
  rw [g₃, g₃, G_smul, mul_div_assoc]

/-- `℘(c z; c Λ) = c⁻² ℘(z; Λ)`. -/
@[simp]
lemma weierstrassP_smul (z : ℂ) : ℘[c • L] (c * z) = ℘[L] z / (c : ℂ) ^ 2 := by
  rw [weierstrassP, weierstrassP, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq, div_eq_mul_inv,
    ← tsum_mul_right]
  congr 1 with l
  simp only [LinearEquiv.coe_toEquiv, coe_latticeSMulEquiv, ← mul_sub, mul_pow, one_div, mul_inv]
  ring

/-- A lattice with `g₂ g₃ ≠ 0` is homothetic to one with `g₂ = g₃ = g₂³ / g₃²`. -/
theorem exists_smul_g₂_eq_and_g₃_eq (hg₂ : L.g₂ ≠ 0) (hg₃ : L.g₃ ≠ 0) :
    ∃ c : ℂˣ, (c • L).g₂ = L.g₂ ^ 3 / L.g₃ ^ 2 ∧ (c • L).g₃ = L.g₂ ^ 3 / L.g₃ ^ 2 := by
  -- rescale by `c` with `c² = g₃ / g₂`
  set c := (L.g₃ / L.g₂) ^ (2⁻¹ : ℂ)
  have hc : c ^ 2 = L.g₃ / L.g₂ := Complex.cpow_ofNat_inv_pow _ 2
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hc
    exact div_ne_zero hg₃ hg₂ hc.symm
  have hc4 : c ^ 4 = (L.g₃ / L.g₂) ^ 2 := by rw [← hc]; ring
  have hc6 : c ^ 6 = (L.g₃ / L.g₂) ^ 3 := by rw [← hc]; ring
  refine ⟨Units.mk0 c hc0, ?_, ?_⟩
  · rw [g₂_smul, Units.val_mk0, hc4]
    field_simp
  · rw [g₃_smul, Units.val_mk0, hc6]
    field_simp

/-- **Homothety invariance of the Weber function.** The function
`g₂ g₃ / (g₂³ - 27 g₃²) · ℘` is unchanged when the lattice and the argument are scaled together. -/
theorem g₂_mul_g₃_div_mul_weierstrassP_smul (z : ℂ) :
    (c • L).g₂ * (c • L).g₃ / ((c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2) * ℘[c • L] (c * z) =
      L.g₂ * L.g₃ / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) * ℘[L] z := by
  have hc := c.ne_zero
  have hΔc : (c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2 = (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / (c : ℂ) ^ 12 := by
    rw [g₂_smul, g₃_smul]
    field_simp
  rw [hΔc, weierstrassP_smul, g₂_smul, g₃_smul, div_div_eq_mul_div]
  field_simp

/-- `℘'(c z; c Λ) = c⁻³ ℘'(z; Λ)`. -/
@[simp]
lemma derivWeierstrassP_smul (z : ℂ) : ℘'[c • L] (c * z) = ℘'[L] z / (c : ℂ) ^ 3 := by
  rw [derivWeierstrassP, derivWeierstrassP, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq,
    neg_div, div_eq_mul_inv, ← tsum_mul_right]
  congr 2 with l
  simp only [LinearEquiv.coe_toEquiv, coe_latticeSMulEquiv, ← mul_sub, mul_pow, div_eq_mul_inv,
    mul_inv]
  ring

/-- `℘''(c z; c Λ) = c⁻⁴ ℘''(z; Λ)`. -/
@[simp]
lemma deriv_derivWeierstrassP_smul (z : ℂ) :
    deriv ℘'[c • L] (c * z) = deriv ℘'[L] z / (c : ℂ) ^ 4 := by
  have h : ℘'[c • L] = fun w ↦ ℘'[L] ((c : ℂ)⁻¹ * w) / (c : ℂ) ^ 3 := by
    ext w
    rw [← derivWeierstrassP_smul, mul_inv_cancel_left₀ c.ne_zero]
  rw [h, deriv_div_const, deriv_comp_mul_left, smul_eq_mul, inv_mul_cancel_left₀ c.ne_zero]
  field_simp

/-- `ζ(c z; c Λ) = c⁻¹ ζ(z; Λ)`. -/
@[simp]
lemma weierstrassZeta_smul (z : ℂ) :
    (c • L).weierstrassZeta (c * z) = L.weierstrassZeta z / c := by
  refine ((c • L).hasSum_weierstrassZeta (c * z)).unique ?_
  rw [← (L.latticeSMulEquiv c).toEquiv.hasSum_iff]
  refine ((L.hasSum_weierstrassZeta z).div_const c).congr_fun fun l ↦ ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, coe_latticeSMulEquiv, ← mul_sub,
    mul_pow]
  field_simp

/-- The quasi-period of `c l` in `c Λ` is `c⁻¹` times that of `l` in `Λ`. -/
@[simp]
lemma quasiPeriod_smul (l : L.lattice) :
    (c • L).quasiPeriod (L.latticeSMulEquiv c l) = L.quasiPeriod l / c := by
  rw [← weierstrassZeta_coe, coe_latticeSMulEquiv, weierstrassZeta_smul, weierstrassZeta_coe]

/-- The lattice sums `G n` depend only on the lattice, not on the chosen basis. -/
lemma G_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) : L.G = L'.G := by
  ext n
  rw [G, G, h]

/-- `℘` depends only on the lattice, not on the chosen basis. -/
lemma weierstrassP_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    ℘[L] = ℘[L'] := by
  ext z
  rw [weierstrassP, weierstrassP, h]

/-- `℘'` depends only on the lattice, not on the chosen basis. -/
lemma derivWeierstrassP_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    ℘'[L] = ℘'[L'] := by
  ext z
  rw [derivWeierstrassP, derivWeierstrassP, h]

/-- Rescaling preserves equality of lattices. -/
lemma lattice_smul_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    (c • L).lattice = (c • L').lattice := by
  rw [lattice_smul, lattice_smul, h]

/-- The invariants `g₂` and `g₃` depend only on the lattice. -/
lemma g₂_eq_and_g₃_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  simp [g₂, g₃, G_eq_of_lattice_eq h]

/-- If `Λ` is homothetic to a lattice preserved by multiplication by `c`, then `Λ` is preserved by
multiplication by `c`. -/
lemma lattice_smul_eq_self_of_lattice_eq_smul {L L₀ : PeriodPair} {c d : ℂˣ}
    (hd : L.lattice = (d • L₀).lattice) (hc : (c • L₀).lattice = L₀.lattice) :
    (c • L).lattice = L.lattice := by
  rw [lattice_smul_eq_of_lattice_eq c hd, ← mul_smul, mul_comm, mul_smul,
    lattice_smul_eq_of_lattice_eq d hc, hd]

section RootsOfUnity

variable {L}

/-- Every lattice is preserved by negation. -/
@[simp]
lemma lattice_neg_one_smul (L : PeriodPair) : ((-1 : ℂˣ) • L).lattice = L.lattice := by
  ext x
  have hx : x = ((-1 : ℂˣ) : ℂ) * -x := by simp
  conv_lhs => rw [hx]
  rw [mul_mem_lattice_smul_iff, neg_mem_iff]

/-- If multiplication by a primitive `n`-th root of unity `ζ` preserves a lattice, then so does
multiplication by every `n`-th root of unity. -/
lemma lattice_smul_eq_self_of_pow_eq_one {ζ c : ℂˣ} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot (ζ : ℂ) n) (hL : (ζ • L).lattice = L.lattice)
    (hc : (c : ℂ) ^ n = 1) : (c • L).lattice = L.lattice := by
  have key (i : ℕ) : (ζ ^ i • L).lattice = L.lattice := by
    induction i with
    | zero => rw [pow_zero, one_smul]
    | succ i ih => rw [pow_succ, mul_smul, lattice_smul_eq_of_lattice_eq _ hL, ih]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hc
  have hi' : c = ζ ^ i := Units.ext (by rw [Units.val_pow_eq_pow_val, hi])
  rw [hi', key]

/-- Every lattice is preserved by multiplication by a square root of unity `c = ±1`. -/
lemma lattice_smul_eq_self_of_sq_eq_one {c : ℂˣ} (hc : (c : ℂ) ^ 2 = 1) :
    (c • L).lattice = L.lattice :=
  lattice_smul_eq_self_of_pow_eq_one (ζ := -1)
    (by simpa using IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) (lattice_neg_one_smul L) hc

end RootsOfUnity

lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

lemma ω₂_ne_zero : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

/-- The ratio of the two periods is not real. -/
lemma im_ω₁_div_ω₂_ne_zero : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro h
  have hr : ((L.ω₁ / L.ω₂).re : ℂ) = L.ω₁ / L.ω₂ := Complex.ext (by simp) (by simp [h])
  obtain ⟨hs, -⟩ := LinearIndependent.pair_iff.mp L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
    rw [one_smul, Complex.real_smul, Complex.ofReal_neg, hr, neg_mul,
      div_mul_cancel₀ _ L.ω₂_ne_zero, add_neg_cancel])
  exact one_ne_zero hs

/-- The ratio of the two periods, taken the other way round, is not real. -/
lemma im_ω₂_div_ω₁_ne_zero : (L.ω₂ / L.ω₁).im ≠ 0 := by
  rw [← inv_div, Complex.inv_im, neg_div, neg_ne_zero]
  exact div_ne_zero L.im_ω₁_div_ω₂_ne_zero
    (Complex.normSq_pos.mpr (div_ne_zero L.ω₁_ne_zero L.ω₂_ne_zero)).ne'

/-- **Every lattice is homothetic to `ℤ τ + ℤ`** for some `τ` in the upper half-plane: take
`τ = ω₁ / ω₂` or `τ = ω₂ / ω₁`, whichever has positive imaginary part. -/
lemma exists_lattice_eq_smul_periodPair :
    ∃ (c : ℂˣ) (τ : ℍ), L.lattice = (c • τ.periodPair).lattice := by
  rcases L.im_ω₁_div_ω₂_ne_zero.lt_or_gt with h | h
  · have h' : 0 < (L.ω₂ / L.ω₁).im := by
      rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr (div_ne_zero L.ω₁_ne_zero L.ω₂_ne_zero))
    refine ⟨Units.mk0 L.ω₁ L.ω₁_ne_zero, .mk _ h', ?_⟩
    simp only [lattice, smul_ω₁, smul_ω₂, periodPair_ω₁, periodPair_ω₂, Units.val_mk0,
      mul_div_cancel₀ _ L.ω₁_ne_zero, mul_one, Set.pair_comm]
  · refine ⟨Units.mk0 L.ω₂ L.ω₂_ne_zero, .mk _ h, ?_⟩
    simp only [lattice, smul_ω₁, smul_ω₂, periodPair_ω₁, periodPair_ω₂, Units.val_mk0,
      mul_div_cancel₀ _ L.ω₂_ne_zero, mul_one]

end PeriodPair

namespace UpperHalfPlane

/-- For `γ ∈ SL(2, ℤ)` the lattice `ℤ γz + ℤ` is `(c z + d)⁻¹ (ℤ z + ℤ)`. -/
lemma lattice_periodPair_smul (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).periodPair.lattice =
      ((Units.mk0 (denom γ z) (denom_ne_zero γ z))⁻¹ • z.periodPair).lattice := by
  ext x
  set u := Units.mk0 (denom γ z) (denom_ne_zero γ z)
  have hx : x = ((u⁻¹ : ℂˣ) : ℂ) * (u * x) := by simp
  rw [hx, PeriodPair.mul_mem_lattice_smul_iff, ← div_denom_mem_lattice_periodPair_smul_iff γ z]
  simp [u, mul_div_cancel_left₀ _ (denom_ne_zero γ z)]

/-- An integer combination `m z + n` of `z ∈ ℍ` and `1` vanishes only if `m = n = 0`. -/
lemma intCast_mul_add_intCast_eq_zero_iff {z : ℍ} {m n : ℤ} :
    (m : ℂ) * z + n = 0 ↔ m = 0 ∧ n = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hn⟩ ↦ by simp [hm, hn]⟩
  have := LinearIndependent.pair_iff.mp z.periodPair.indep m n (by
    simpa [Complex.real_smul] using h)
  exact_mod_cast this

/-- **Homothetic lattices `ℤ z + ℤ` are related by `SL(2, ℤ)`**: if `ℤ z' + ℤ = c (ℤ z + ℤ)`, then
`z = γ z'` for some `γ ∈ SL(2, ℤ)` with `c = c_γ z' + d_γ`. This is the converse of
`UpperHalfPlane.lattice_periodPair_smul`. -/
theorem exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq {z z' : ℍ} {c : ℂˣ}
    (h : z'.periodPair.lattice = (c • z.periodPair).lattice) :
    ∃ γ : SL(2, ℤ), γ • z' = z ∧ denom γ z' = c := by
  have hc₀ : (c : ℂ) ≠ 0 := c.ne_zero
  -- `c z` and `c` lie in `ℤ z' + ℤ`, and `z'` and `1` lie in `c (ℤ z + ℤ)`.
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (h ▸ (c • z.periodPair).ω₁_mem_lattice)
  obtain ⟨c', d, hcd⟩ := mem_lattice.mp (h ▸ (c • z.periodPair).ω₂_mem_lattice)
  obtain ⟨e, f, hef⟩ := mem_lattice.mp (h ▸ z'.periodPair.ω₁_mem_lattice)
  obtain ⟨g, k, hgk⟩ := mem_lattice.mp (h ▸ z'.periodPair.ω₂_mem_lattice)
  simp only [periodPair_ω₁, periodPair_ω₂, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, mul_one]
    at hab hcd hef hgk
  -- The two integer matrices are mutually inverse, so `a d - b c' = ± 1`.
  obtain ⟨h₁, h₂⟩ := (intCast_mul_add_intCast_eq_zero_iff (z := z')
    (m := e * a + f * c' - 1) (n := e * b + f * d)).mp (by
      push_cast; linear_combination e * hab + f * hcd + hef)
  obtain ⟨-, h₄⟩ := (intCast_mul_add_intCast_eq_zero_iff (z := z')
    (m := g * a + k * c') (n := g * b + k * d - 1)).mp (by
      push_cast; linear_combination g * hab + k * hcd + hgk)
  have hdet : (a * d - b * c') * (e * k - f * g) = 1 := by
    linear_combination (g * b + k * d) * h₁ + h₄ - (g * a + k * c') * h₂
  -- Imaginary parts in `c z = a z' + b` and `c = c' z' + d` give `Im z |c|² = (a d - b c') Im z'`.
  have hre₁ := congrArg Complex.re hab
  have him₁ := congrArg Complex.im hab
  have hre₂ := congrArg Complex.re hcd
  have him₂ := congrArg Complex.im hcd
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
    add_zero, coe_re, coe_im] at hre₁ him₁ hre₂ him₂
  have key : z.im * Complex.normSq c = ((a * d - b * c' : ℤ) : ℝ) * z'.im := by
    rw [Complex.normSq_apply]
    push_cast
    linear_combination (a * z'.re + b) * him₂ - (c : ℂ).re * him₁ + (c : ℂ).im * hre₁ -
      (a * z'.im) * hre₂
  have hpos : 0 < a * d - b * c' := by
    have : (0 : ℝ) < ((a * d - b * c' : ℤ) : ℝ) * z'.im := by
      rw [← key]
      exact mul_pos z.im_pos (Complex.normSq_pos.mpr hc₀)
    exact_mod_cast pos_of_mul_pos_left this z'.im_pos.le
  -- `Matrix.SpecialLinearGroup.mk` comes from mathlib4 #45242.
  let γ : SL(2, ℤ) := .mk !![a, b; c', d] (by
    rw [Matrix.det_fin_two_of]; exact Int.eq_one_of_mul_eq_one_right hpos.le hdet)
  have hden : denom γ z' = c := by
    rw [ModularGroup.denom_apply]
    simpa [γ] using hcd
  refine ⟨γ, UpperHalfPlane.ext ?_, hden⟩
  rw [coe_specialLinearGroup_apply]
  simpa [γ, hcd, mul_div_cancel_left₀ _ hc₀] using congrArg (· / (c : ℂ)) hab

/-- The lattice `ℤ i + ℤ` is preserved by multiplication by `i`. -/
lemma lattice_I_smul_periodPair_I :
    (Units.mk0 Complex.I I_ne_zero • UpperHalfPlane.I.periodPair).lattice =
      UpperHalfPlane.I.periodPair.lattice := by
  simp only [lattice, smul_ω₁, smul_ω₂, periodPair_ω₁, periodPair_ω₂, Units.val_mk0, coe_I,
    I_mul_I, mul_one]
  refine Submodule.span_eq_span ?_ ?_ <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Submodule.mem_span_pair]
  · exact ⟨⟨0, -1, by simp⟩, ⟨1, 0, by simp⟩⟩
  · exact ⟨⟨0, 1, by simp⟩, ⟨-1, 0, by simp⟩⟩

/-- The lattice `ℤ ρ + ℤ`, `ρ = (-1 + √-3) / 2`, is preserved by multiplication by `ρ`. -/
lemma lattice_ρ_smul_periodPair_ρ :
    (Units.mk0 (ρ : ℂ) ρ.ne_zero • ρ.periodPair).lattice = ρ.periodPair.lattice := by
  simp only [lattice, smul_ω₁, smul_ω₂, periodPair_ω₁, periodPair_ω₂, Units.val_mk0, mul_one]
  refine Submodule.span_eq_span ?_ ?_ <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Submodule.mem_span_pair, zsmul_eq_mul]
  · exact ⟨⟨-1, -1, by push_cast; linear_combination -ρ_sq⟩, ⟨1, 0, by simp⟩⟩
  · exact ⟨⟨0, 1, by simp⟩, ⟨-1, -1, by push_cast; linear_combination -ρ_sq⟩⟩

end UpperHalfPlane

namespace TauCeti

open scoped Manifold

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ EY H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {n : WithTop ℕ∞}

/-- The periods `m τ(y) + k` of the lattices `ℤ τ(y) + ℤ` of a `C^n` map `τ : Y → ℍ` are `C^n`. -/
theorem contMDiff_periodPair_periodMap_apply {τ : Y → ℍ}
    (hτ : ContMDiff I 𝓘(ℂ) n fun y ↦ (τ y : ℂ)) (l : ℤ × ℤ) :
    ContMDiff I 𝓘(ℂ) n fun y ↦ (τ y).periodPair.periodMap l :=
  contMDiff_periodMap_apply (by simpa using hτ) (by simpa using contMDiff_const) l

end TauCeti
