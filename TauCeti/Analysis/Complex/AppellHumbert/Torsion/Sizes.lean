/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.TorsionPoints
public import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Translation
public import TauCeti.RingTheory.Valuation.Basic
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Valuation sizes of theta functions at torsion points

Let `L` be a `ℤ`-submodule of a complex normed space `V` (for a complex torus `V ⧸ L`, a full
lattice) and let `v : Valuation ℂ ℝ≥0` be a non-archimedean valuation on `ℂ`. This file measures
theta functions (`TauCeti.AppellHumbertData.thetaSpace`) at the torsion points of `V ⧸ L`
(`Submodule.torsionPoints`), i.e., the vectors `x ∈ V` with `n • x ∈ L` for some `n ≠ 0`.

## Main definitions

* `TauCeti.AppellHumbertData.thetaSize`: the valuation size `v (exp (-(B x x / 2)) * f x)` of `f`
  in degree `B` at a torsion point `x`.
* `TauCeti.AppellHumbertData.thetaNorm`: the supremum in `ℝ≥0∞` of `thetaSize` over all torsion
  points; it is homogeneous (`thetaNorm_smul`) and ultrametric (`thetaNorm_add_le_max`).
* `TauCeti.AppellHumbertData.thetaSizes`: the set of size functions of degree `B` coming from
  theta functions of Appell–Humbert data of ample type with form `B`.
* `TauCeti.AppellHumbertData.HasMultiplicativeThetaNorm`: multiplicativity of `iSup` on products
  of sizes.
* `TauCeti.AppellHumbertData.HasGoodReduction`: analytic good reduction of an ample datum at a
  valuation `v` with level `r ≥ 2`.
* `TauCeti.AppellHumbertData.HasShiftBound`: the shift inequality
  `φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for all sizes `φ` of degree `B`.

## Main results

* `TauCeti.AppellHumbertData.factorsThrough_mkQ_of_mem_thetaSizes`: sizes are periodic modulo `L`.
* `TauCeti.AppellHumbertData.thetaSize_pullbackForm`: sizes in a pulled-back degree are sizes
  at the images.
* `TauCeti.AppellHumbertData.hasShiftBound_iff_of_sub_mem`: shift bounds only depend on the shift
  modulo `L`.
* `TauCeti.AppellHumbertData.mul_shift_mem_thetaSizes`: products of sizes with torsion translates
  of sizes are sizes of the sum of degrees.
* `TauCeti.AppellHumbertData.prod_mem_thetaSizes`: nonempty finite products of sizes are sizes of
  the sum of degrees.
* `TauCeti.AppellHumbertData.bddAbove_of_mem_thetaSizes`: every size of a full lattice is bounded
  above.
* `TauCeti.AppellHumbertData.IsAmpleType.thetaNorm_eq_coe_iSup`: for a theta function of an ample
  datum on a full lattice, the theta norm is the finite `ℝ≥0` supremum of its sizes.
* `TauCeti.AppellHumbertData.HasMultiplicativeThetaNorm.thetaNorm_mul`: under a multiplicative
  theta norm, the theta norm of a product of theta functions is the product of their theta norms.
* `TauCeti.AppellHumbertData.HasMultiplicativeThetaNorm.iSup_prod`: under a multiplicative theta
  norm, the supremum of a finite product of sizes is the product of their suprema.
* `TauCeti.AppellHumbertData.thetaNorm_eq_of_le_of_nsmul_mem`: commensurable lattices
  (`L ≤ L₀`, `N • L₀ ≤ L`) induce the same theta norm.
* `TauCeti.AppellHumbertData.thetaNorm_pos`: on a full lattice, a nonzero continuous function has
  positive theta norm.
* `TauCeti.AppellHumbertData.HasGoodReduction.nsmul_pow`: good reduction passes from `D` to
  `r ^ j • D`; the case `j = 1` is `TauCeti.AppellHumbertData.HasGoodReduction.nsmul_level`.
* `TauCeti.AppellHumbertData.HasShiftBound.of_hasPositiveRiemannForm_sub`: a shift bound on
  `D.thetaSpace` passes to any degree `B'` such that `D.form - B'` has positive Riemann form.
* `TauCeti.AppellHumbertData.mul_le_iSup_of_hasShiftBound`: with constant `1` at `y - x - w`,
  `φ x * ψ y ≤ ⨆ z, φ z * ψ (z + w)`.

## Provenance

Adapted from `New.ThetaTori.LatticeForm.sizeAt`, `New.ThetaTori.LatticeForm.thetaNorm`,
`New.ThetaTori.LatticeForm.sizes`, `New.ThetaTori.HasMultiplicativeNorm`,
`New.ThetaTori.HasGoodReduction`, `New.ThetaTori.LatticeForm.HasShiftBound`,
`New.ThetaTori.factorsThrough_mkQ_of_mem_sizes`, `New.ThetaTori.mul_shift_mem_sizes`,
`New.ThetaTori.LatticeForm.HasShiftBound.of_doubling`, `New.ThetaTori.bddAbove_of_mem_sizes`,
`New.ThetaTori.mul_le_iSup_of_hasShiftBound`, `New.ThetaTori.IsAmpleType.thetaNorm_pos` (here
generalised to `TauCeti.AppellHumbertData.thetaNorm_pos` for continuous functions) and
`New.ThetaTori.LatticeForm.HasShiftBound.of_isPosRiemann_sub` (file
`src/Lib/Shimura/GoodReduction/TorsionSizes.lean`) and `New.ThetaTori.HasGoodReduction.pow` (file
`src/Lib/Shimura/ThetaNormality/NormalGeneration.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The statements are restated for `TauCeti.AppellHumbertData` with Riemann form `E = Im H`.
-/

public section

noncomputable section

open Complex Filter Function Module Set Submodule
open scoped ENNReal NNReal Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-! ### Valuation sizes, theta norms, good reduction, and shift bounds -/

variable (L) (v : Valuation ℂ ℝ≥0) (B B' : V →L[ℝ] V →L[ℂ] ℂ)

/-- The **size** of a function `f : V → ℂ` in degree `B` at a torsion point `x` of `V ⧸ L`,
defined as `v (exp (-(B x x / 2)) * f x)`. -/
def thetaSize (f : V → ℂ) (x : L.torsionPoints) : ℝ≥0 :=
  v (exp (-(B x x / 2)) * f x)

/-- The **theta norm** of `f : V → ℂ` in degree `B` at `v`: the supremum in `ℝ≥0∞` of
`thetaSize L v B f` over all torsion points of `V ⧸ L`.

It is `∞` exactly when the sizes are unbounded. For theta functions of ample data on a full lattice
the sizes are bounded (`bddAbove_of_mem_thetaSizes`), and the theta norm is the finite `ℝ≥0`
supremum (`IsAmpleType.thetaNorm_eq_coe_iSup`). -/
def thetaNorm (f : V → ℂ) : ℝ≥0∞ :=
  ⨆ x : L.torsionPoints, (thetaSize L v B f x : ℝ≥0∞)

/-- The set of **sizes of degree `B`** at `v`: the size functions `thetaSize L v B f` for theta
functions `f ∈ D.thetaSpace` of ample Appell–Humbert data `D` with form `B`. -/
def thetaSizes : Set (L.torsionPoints → ℝ≥0) :=
  {φ | ∃ D : AppellHumbertData L, D.form = B ∧ D.IsAmpleType ∧
    ∃ f ∈ D.thetaSpace, φ = thetaSize L v B f}

/-- Multiplicativity of the supremum norm on products of bounded sizes of arbitrary degrees at `v`;
one of the conditions of `HasGoodReduction`. (On a full lattice every size is bounded,
`bddAbove_of_mem_thetaSizes`.) -/
def HasMultiplicativeThetaNorm : Prop :=
  ∀ ⦃B C : V →L[ℝ] V →L[ℂ] ℂ⦄ ⦃φ ψ : L.torsionPoints → ℝ≥0⦄,
    φ ∈ thetaSizes L v B → ψ ∈ thetaSizes L v C → BddAbove (range φ) → BddAbove (range ψ) →
      iSup (φ * ψ) = iSup φ * iSup ψ

/-- The **shift bound** for a torsion point `w` with constant `C` in degree `B`:
`φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for every bounded size `φ` of degree `B` and every torsion
point `y`. (On a full lattice every size is bounded, `bddAbove_of_mem_thetaSizes`.) -/
def HasShiftBound (w : L.torsionPoints) (C : ℝ≥0) : Prop :=
  ∀ φ ∈ thetaSizes L v B, BddAbove (range φ) → ∀ y : L.torsionPoints,
    φ y ^ 2 ≤ C * ⨆ x : L.torsionPoints, φ x * φ (x + w)

variable {L v B B'}

/-- **Good reduction** of an Appell–Humbert datum `D` at a valuation `v` with level `r ≥ 2`: `D` is
ample, some natural number of valuation `1` kills the dual lattice modulo `L`, `v r = 1`, and `L`
has a multiplicative theta norm at `v`. -/
structure HasGoodReduction (D : AppellHumbertData L) (v : Valuation ℂ ℝ≥0) (r : ℕ) : Prop
    extends D.IsAmpleType where
  /-- Some natural number of valuation `1` multiplies the dual lattice of `L` into `L`. -/
  exists_val_eq_one_nsmul_mem :
    ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L
  /-- The level `r` has valuation `1`. -/
  val_level_eq_one : v r = 1
  /-- The level `r` is at least `2`. -/
  one_lt_level : 1 < r
  /-- The theta norm on torsion points is multiplicative. -/
  hasMultiplicativeThetaNorm : HasMultiplicativeThetaNorm L v

/-- Unfolding lemma for `thetaSize`. -/
theorem thetaSize_apply (f : V → ℂ) (x : L.torsionPoints) :
    thetaSize L v B f x = v (exp (-(B x x / 2)) * f x) := (rfl)

/-- The valuation of `f (x)` at a torsion point `x` is `v (exp (B (x, x) / 2))` times the size of
`f` at `x`. -/
theorem valuation_apply_eq_mul_thetaSize (f : V → ℂ) (x : L.torsionPoints) :
    v (f x) = v (exp (B x x / 2)) * thetaSize L v B f x := by
  rw [thetaSize_apply, map_mul, ← mul_assoc, ← map_mul, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, map_one, one_mul]

/-- Unfolding lemma for `thetaNorm`. -/
theorem thetaNorm_def (f : V → ℂ) :
    thetaNorm L v B f = ⨆ x : L.torsionPoints, (thetaSize L v B f x : ℝ≥0∞) := (rfl)

/-- Unfolding lemma for `HasMultiplicativeThetaNorm`. -/
theorem hasMultiplicativeThetaNorm_iff :
    HasMultiplicativeThetaNorm L v ↔
      ∀ ⦃B C : V →L[ℝ] V →L[ℂ] ℂ⦄ ⦃φ ψ : L.torsionPoints → ℝ≥0⦄,
        φ ∈ thetaSizes L v B → ψ ∈ thetaSizes L v C → BddAbove (range φ) → BddAbove (range ψ) →
          iSup (φ * ψ) = iSup φ * iSup ψ := Iff.rfl

/-- Unfolding lemma for `HasShiftBound`. -/
theorem hasShiftBound_iff {w : L.torsionPoints} {C : ℝ≥0} :
    HasShiftBound L v B w C ↔
      ∀ φ ∈ thetaSizes L v B, BddAbove (range φ) → ∀ y : L.torsionPoints,
        φ y ^ 2 ≤ C * ⨆ x : L.torsionPoints, φ x * φ (x + w) := Iff.rfl

/-- The theta size of the zero function is `0`. -/
@[simp]
theorem thetaSize_zero (x : L.torsionPoints) : thetaSize L v B 0 x = 0 := by
  simp [thetaSize_apply]

/-- The theta size at `x` vanishes if and only if `f x = 0`. -/
@[simp]
theorem thetaSize_eq_zero_iff (f : V → ℂ) (x : L.torsionPoints) :
    thetaSize L v B f x = 0 ↔ f x = 0 := by
  simp [thetaSize_apply, exp_ne_zero]

/-- The theta norm of the zero function is `0`. -/
@[simp]
theorem thetaNorm_zero : thetaNorm L v B 0 = 0 := by
  simp [thetaNorm_def]

/-- The theta norm vanishes if and only if `f` vanishes at every torsion point. -/
@[simp]
theorem thetaNorm_eq_zero_iff (f : V → ℂ) :
    thetaNorm L v B f = 0 ↔ ∀ x : L.torsionPoints, f x = 0 := by
  simp [thetaNorm_def]

/-- Scaling `f` by `c : ℂ` scales `thetaSize` by `v c`. -/
@[simp]
theorem thetaSize_smul (c : ℂ) (f : V → ℂ) (x : L.torsionPoints) :
    thetaSize L v B (c • f) x = v c * thetaSize L v B f x := by
  simp only [thetaSize_apply, Pi.smul_apply, smul_eq_mul, ← mul_left_comm c, map_mul]

/-- The size of `t` in the pulled-back degree `g^* B` (`ContinuousLinearMap.pullbackForm`) at `x`
is the size in degree `B` at `g x` of any `s` with `s ∘ g = t`. -/
theorem thetaSize_pullbackForm {g : V →L[ℂ] V} {s t : V → ℂ} (hst : ∀ u, s (g u) = t u)
    {x y : L.torsionPoints} (hxy : (y : V) = g x) :
    thetaSize L v (B.pullbackForm g) t x = thetaSize L v B s y := by
  rw [thetaSize_apply, thetaSize_apply, hxy, hst, ContinuousLinearMap.pullbackForm_apply]

/-- The size of a sum is at most the maximum of the sizes (the ultrametric inequality). -/
theorem thetaSize_add_le_max (f g : V → ℂ) (x : L.torsionPoints) :
    thetaSize L v B (f + g) x ≤ max (thetaSize L v B f x) (thetaSize L v B g x) := by
  simp only [thetaSize_apply, Pi.add_apply, mul_add]
  exact v.map_add _ _

/-- If every summand in a finite sum has theta size at most `C` at `x`, then so does the sum. -/
theorem thetaSize_sum_le {ι : Type*} {s : Finset ι} {g : ι → V → ℂ} {x : L.torsionPoints}
    {C : ℝ≥0} (h : ∀ i ∈ s, thetaSize L v B (g i) x ≤ C) :
    thetaSize L v B (∑ i ∈ s, g i) x ≤ C := by
  rw [thetaSize_apply, Finset.sum_apply, Finset.mul_sum]
  exact v.map_sum_le fun i hi ↦ by
    simpa only [thetaSize_apply] using h i hi

/-- The size of a finite sum at `x` is at most the size at `x` of one of the summands. -/
theorem exists_thetaSize_sum_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → V → ℂ)
    (x : L.torsionPoints) :
    ∃ i ∈ s, thetaSize L v B (∑ j ∈ s, g j) x ≤ thetaSize L v B (g i) x := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i ↦ thetaSize L v B (g i) x) hs
  exact ⟨i, hi, thetaSize_sum_le hmax⟩

/-- Each size is at most the theta norm. -/
theorem thetaSize_le_thetaNorm (f : V → ℂ) (x : L.torsionPoints) :
    (thetaSize L v B f x : ℝ≥0∞) ≤ thetaNorm L v B f :=
  le_iSup (fun y : L.torsionPoints ↦ (thetaSize L v B f y : ℝ≥0∞)) x

/-- The theta norm is at most `c` if and only if every size is. -/
theorem thetaNorm_le_iff {f : V → ℂ} {c : ℝ≥0∞} :
    thetaNorm L v B f ≤ c ↔ ∀ x : L.torsionPoints, (thetaSize L v B f x : ℝ≥0∞) ≤ c :=
  iSup_le_iff

/-- Scaling `f` by `c : ℂ` scales the theta norm by `v c`. -/
@[simp]
theorem thetaNorm_smul (c : ℂ) (f : V → ℂ) :
    thetaNorm L v B (c • f) = v c * thetaNorm L v B f := by
  simp only [thetaNorm_def, thetaSize_smul, ENNReal.coe_mul, ENNReal.mul_iSup]

/-- The theta norm of a sum is at most the maximum of the theta norms. -/
theorem thetaNorm_add_le_max (f g : V → ℂ) :
    thetaNorm L v B (f + g) ≤ max (thetaNorm L v B f) (thetaNorm L v B g) :=
  thetaNorm_le_iff.mpr fun x ↦ (ENNReal.coe_le_coe.mpr (thetaSize_add_le_max f g x)).trans <| by
    rw [ENNReal.coe_max]
    exact max_le_max (thetaSize_le_thetaNorm f x) (thetaSize_le_thetaNorm g x)

/-- Commensurable lattices (`L ≤ L₀` with `N • L₀ ≤ L` for some `N ≠ 0`) have the same torsion
points and hence induce the same theta norm. -/
theorem thetaNorm_eq_of_le_of_nsmul_mem {L₀ : Submodule ℤ V} (h_le : L ≤ L₀) {N : ℕ} (hN : N ≠ 0)
    (hN_le : ∀ x ∈ L₀, N • x ∈ L) (f : V → ℂ) : thetaNorm L v B f = thetaNorm L₀ v B f := by
  have hE := Submodule.torsionPoints_eq_of_le_of_nsmul_mem h_le hN hN_le
  refine le_antisymm (thetaNorm_le_iff.mpr fun ⟨x, hx⟩ ↦ ?_) (thetaNorm_le_iff.mpr fun ⟨x, hx⟩ ↦ ?_)
  · simpa only [thetaSize_apply] using thetaSize_le_thetaNorm (L := L₀) (B := B) f ⟨x, hE ▸ hx⟩
  · simpa only [thetaSize_apply] using thetaSize_le_thetaNorm (L := L) (B := B) f ⟨x, hE.symm ▸ hx⟩

/-- The size of a product in the sum of degrees is the product of the sizes. -/
@[simp]
theorem thetaSize_add_mul (f g : V → ℂ) :
    thetaSize L v (B + B') (f * g) = thetaSize L v B f * thetaSize L v B' g := by
  ext x
  simp only [thetaSize_apply, _root_.add_apply, Pi.mul_apply, add_div, neg_add, exp_add, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The theta norm of a product in the sum of degrees is at most the product of the theta norms. -/
theorem thetaNorm_add_mul_le (f g : V → ℂ) :
    thetaNorm L v (B + B') (f * g) ≤ thetaNorm L v B f * thetaNorm L v B' g :=
  thetaNorm_le_iff.mpr fun x ↦ by
    rw [thetaSize_add_mul, Pi.mul_apply, ENNReal.coe_mul]
    exact mul_le_mul' (thetaSize_le_thetaNorm f x) (thetaSize_le_thetaNorm g x)

/-- The size of `f ^ n` in degree `n • B` is the `n`-th power of the size of `f` in degree `B`. -/
@[simp]
theorem thetaSize_nsmul_pow (n : ℕ) (f : V → ℂ) :
    thetaSize L v (n • B) (f ^ n) = thetaSize L v B f ^ n := by
  ext x
  simp only [thetaSize_apply, _root_.smul_apply, nsmul_eq_mul, Pi.pow_apply, mul_div_assoc,
    ← mul_neg, exp_natCast_mul, ← mul_pow, map_pow]

/-- The theta norm of `f ^ n` in degree `n • B` is the `n`-th power of the theta norm of `f` in
degree `B`. -/
@[simp]
theorem thetaNorm_nsmul_pow (n : ℕ) (f : V → ℂ) :
    thetaNorm L v (n • B) (f ^ n) = thetaNorm L v B f ^ n := by
  simp only [thetaNorm_def, thetaSize_nsmul_pow, Pi.pow_apply, ENNReal.coe_pow, ENNReal.iSup_pow]

/-- Unfolding lemma for membership in `thetaSizes`. -/
theorem mem_thetaSizes_iff {φ : L.torsionPoints → ℝ≥0} :
    φ ∈ thetaSizes L v B ↔
      ∃ D : AppellHumbertData L, D.form = B ∧ D.IsAmpleType ∧
        ∃ f ∈ D.thetaSpace, φ = thetaSize L v B f := Iff.rfl

/-- The size of a theta function of an ample datum `D` lies in `thetaSizes L v D.form`. -/
theorem thetaSize_mem_thetaSizes {D : AppellHumbertData L} (hD : D.IsAmpleType) {f : V → ℂ}
    (hf : f ∈ D.thetaSpace) : thetaSize L v D.form f ∈ thetaSizes L v D.form :=
  ⟨D, rfl, hD, f, hf, rfl⟩

/-- For an Appell–Humbert datum `D`, `thetaSize` at `x` is `v ((D.twistedTranslate x f) 0)`. -/
theorem thetaSize_eq_valuation_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ)
    (x : L.torsionPoints) :
    thetaSize L v D.form f x = v (D.twistedTranslate x f 0) := by
  simp [thetaSize_apply, twistedTranslate_apply]

/-! ### Products, translates, and periodicity of sizes -/

/-- For `n • a ∈ L` and `m • b ∈ L`, the Heisenberg phase `exp (-(π i E(a, b)))` is a
`(2 * n * m)`-th root of unity. -/
theorem exp_neg_pi_mul_I_riemannForm_pow_eq_one (D : AppellHumbertData L)
    {a b : V} {n m : ℕ} (ha : n • a ∈ L) (hb : m • b ∈ L) :
    exp (-(π * I * D.riemannForm a b)) ^ (2 * n * m) = 1 := by
  rw [← exp_natCast_mul]
  have h_eq : ((2 * n * m : ℕ) : ℂ) * -(π * I * D.riemannForm a b) =
      -((2 * π * D.riemannForm (n • a) (m • b) : ℝ) : ℂ) * I := by
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  rw [h_eq, neg_mul, exp_neg, ← Circle.coe_exp,
    D.circleExp_two_pi_mul_riemannForm_eq_one ⟨n • a, ha⟩ ⟨m • b, hb⟩,
    Circle.coe_one, inv_one]

/-- At torsion points `a`, `b`, the phase `exp (-(π i E(a, b)))` is a root of unity, so it has
valuation `1`. -/
theorem valuation_exp_neg_pi_mul_I_riemannForm_eq_one (D : AppellHumbertData L)
    (a b : L.torsionPoints) :
    v (exp (-(π * I * D.riemannForm a b))) = 1 := by
  obtain ⟨n, hn, ha⟩ := Submodule.mem_torsionPoints_iff.mp a.property
  obtain ⟨m, hm, hb⟩ := Submodule.mem_torsionPoints_iff.mp b.property
  exact v.map_eq_one_of_pow_eq_one (by positivity)
    (D.exp_neg_pi_mul_I_riemannForm_pow_eq_one ha hb)

/-- The size at `x` of the twisted translate `D.twistedTranslate w f` is the size of `f` at `x + w`,
for torsion points `w`, `x`. -/
@[simp]
theorem thetaSize_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ)
    (w x : L.torsionPoints) :
    thetaSize L v D.form (D.twistedTranslate w f) x = thetaSize L v D.form f (x + w) := by
  rw [thetaSize_eq_valuation_twistedTranslate, D.twistedTranslate_twistedTranslate,
    Pi.smul_apply, smul_eq_mul, map_mul, valuation_exp_neg_pi_mul_I_riemannForm_eq_one, one_mul,
    ← Submodule.coe_add, ← thetaSize_eq_valuation_twistedTranslate]

/-- The size at `x` of the normalised translate `D.normalizedTranslate b w f` is the size of `f`
at `x + w`, for torsion points `w`, `x` such that `b w` is a torsion point: the multiplier
`χ_b (w) = exp (πi E (w, b w))` is then a root of unity. -/
theorem thetaSize_normalizedTranslate (D : AppellHumbertData L) (b : V →L[ℂ] V) (f : V → ℂ)
    (w x : L.torsionPoints) (hbw : b w ∈ L.torsionPoints) :
    thetaSize L v D.form (D.normalizedTranslate b w f) x = thetaSize L v D.form f (x + w) := by
  have h_mult : v (Circle.exp (π * D.riemannForm w (b w)) : ℂ) = 1 := by
    have h := valuation_exp_neg_pi_mul_I_riemannForm_eq_one (v := v) D w ⟨b w, hbw⟩
    rw [exp_neg, map_inv₀, inv_eq_one] at h
    rw [Circle.coe_exp, ← h]
    congr 2
    push_cast
    ring
  rw [normalizedTranslate_apply, thetaSize_smul, map_inv₀, h_mult, inv_one, one_mul,
    thetaSize_twistedTranslate]

/-- Twisted translation by a torsion point `w` preserves the theta norm. -/
@[simp]
theorem thetaNorm_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ) (w : L.torsionPoints) :
    thetaNorm L v D.form (D.twistedTranslate w f) = thetaNorm L v D.form f := by
  simp only [thetaNorm_def, thetaSize_twistedTranslate]
  exact (Equiv.addRight w).iSup_comp
    (g := fun x : L.torsionPoints ↦ (thetaSize L v D.form f x : ℝ≥0∞))

/-- Sizes are periodic modulo `L`: a size `φ` of degree `B` takes the same value at torsion points
with the same class in `V ⧸ L`. -/
theorem factorsThrough_mkQ_of_mem_thetaSizes {φ : L.torsionPoints → ℝ≥0}
    (hφ : φ ∈ thetaSizes L v B) :
    FactorsThrough φ fun x : L.torsionPoints ↦ L.mkQ x := by
  obtain ⟨D, rfl, hD, f, hf, rfl⟩ := hφ
  obtain ⟨n, hn, hχ⟩ := hD.exists_semichar_pow_eq_one
  intro x y h_mkQ
  have hxy : (x - y : V) ∈ L := by
    simp only [Submodule.mkQ_apply] at h_mkQ
    exact (Submodule.Quotient.eq L).mp h_mkQ
  have hval : v (D.semichar ⟨x - y, hxy⟩ : ℂ) = 1 :=
    v.map_eq_one_of_pow_eq_one hn (by
      rw [← Circle.coe_pow, hχ ⟨x - y, hxy⟩, Circle.coe_one])
  calc thetaSize L v D.form f x
      = thetaSize L v D.form (D.twistedTranslate (x - y : L.torsionPoints) f) y := by
        rw [thetaSize_twistedTranslate, add_sub_cancel]
    _ = thetaSize L v D.form f y := by
        have htr : D.twistedTranslate ((x - y : L.torsionPoints) : V) f =
            (D.semichar ⟨x - y, hxy⟩ : ℂ) • f := by
          rw [Submodule.coe_sub]
          exact twistedTranslate_eq_smul_of_mem_thetaSpace hf ⟨x - y, hxy⟩
        rw [htr, thetaSize_smul, hval, one_mul]

/-- Shift bounds only depend on the class of the shift modulo `L`. -/
theorem hasShiftBound_iff_of_sub_mem {w w' : L.torsionPoints} (hw : (w - w' : V) ∈ L)
    {C : ℝ≥0} : HasShiftBound L v B w C ↔ HasShiftBound L v B w' C := by
  have h_shift {φ : L.torsionPoints → ℝ≥0} (hφ : φ ∈ thetaSizes L v B) (x : L.torsionPoints) :
      φ (x + w) = φ (x + w') := by
    refine factorsThrough_mkQ_of_mem_thetaSizes hφ ?_
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa only [Submodule.coe_add, add_sub_add_left_eq_sub] using hw
  simp only [hasShiftBound_iff]
  exact forall₂_congr fun φ hφ ↦ by simp only [h_shift hφ]

/-- For sizes `φ`, `ψ` of degrees `B`, `B'` and a torsion point `w`, the function
`x ↦ φ x * ψ (x + w)` is a size of degree `B + B'`. -/
theorem mul_shift_mem_thetaSizes {φ ψ : L.torsionPoints → ℝ≥0} (hφ : φ ∈ thetaSizes L v B)
    (hψ : ψ ∈ thetaSizes L v B') (w : L.torsionPoints) :
    (fun x : L.torsionPoints ↦ φ x * ψ (x + w)) ∈ thetaSizes L v (B + B') := by
  obtain ⟨D, rfl, hD, f, hf, rfl⟩ := hφ
  obtain ⟨D', rfl, hD', g, hg, rfl⟩ := hψ
  refine ⟨D + (D' + ofAddChar (D'.riemannChar w)), ?_,
    hD.add (hD'.add_ofAddChar_riemannChar w), f * D'.twistedTranslate w g,
    mul_mem_thetaSpace_add hf (twistedTranslate_mem_thetaSpace hg w), ?_⟩
  · rw [form_add, form_add_ofAddChar]
  · ext x
    rw [thetaSize_add_mul, Pi.mul_apply, thetaSize_twistedTranslate]

/-- For sizes `φ i` of degrees `B i`, `i ∈ s`, `s` nonempty, the product `∏ i ∈ s, φ i` is a size
of degree `∑ i ∈ s, B i`. -/
theorem prod_mem_thetaSizes {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {B : ι → V →L[ℝ] V →L[ℂ] ℂ} {φ : ι → L.torsionPoints → ℝ≥0}
    (hφ : ∀ i ∈ s, φ i ∈ thetaSizes L v (B i)) :
    ∏ i ∈ s, φ i ∈ thetaSizes L v (∑ i ∈ s, B i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hφ a (Finset.mem_singleton_self a)
  | cons a s ha _ ih =>
    rw [Finset.forall_mem_cons] at hφ
    rw [Finset.prod_cons, Finset.sum_cons]
    simpa only [add_zero, ← Pi.mul_def] using mul_shift_mem_thetaSizes hφ.1 (ih hφ.2) 0

/-- Good reduction passes from `D` to `r ^ j • D`, with the same valuation `v` and level `r`. -/
theorem HasGoodReduction.nsmul_pow {D : AppellHumbertData L} {r : ℕ}
    (hG : D.HasGoodReduction v r) (j : ℕ) : (r ^ j • D).HasGoodReduction v r := by
  have hr0 : r ≠ 0 := by have := hG.one_lt_level; omega
  have h_amp : (r ^ j • D).IsAmpleType := hG.toIsAmpleType.nsmul (pow_ne_zero j hr0)
  obtain ⟨N, hN_val, hN_kills⟩ := hG.exists_val_eq_one_nsmul_mem
  have h_dual : ∀ a ∈ (r ^ j • D).riemannForm.dualSubmodule L, (N * r ^ j) • a ∈ L := by
    intro a ha
    have ha' : r ^ j • a ∈ D.riemannForm.dualSubmodule L :=
      (LinearMap.BilinForm.mem_dualSubmodule _).mpr fun l hl ↦ by
        simpa [map_nsmul] using
          (LinearMap.BilinForm.mem_dualSubmodule _).mp ha l hl
    simpa [mul_smul] using hN_kills _ ha'
  exact
    { h_amp, hG with
      exists_val_eq_one_nsmul_mem := ⟨N * r ^ j, by simp [hN_val, hG.val_level_eq_one], h_dual⟩ }

/-- Good reduction passes from `D` to `r • D`, with the same valuation `v` and level `r`. -/
theorem HasGoodReduction.nsmul_level {D : AppellHumbertData L} {r : ℕ}
    (hG : D.HasGoodReduction v r) : (r • D).HasGoodReduction v r := by
  simpa using hG.nsmul_pow 1

/-- A fixed-point doubling argument for `HasShiftBound`: if some constant `D₀` serves every
`(B i, w i)`, and whenever `D` serves every `(B i, w i)` the constant `D * C` serves every
`(B i + B i, w i)`, then `C` serves every `(B i, w i)`. -/
theorem HasShiftBound.of_doubling {ι : Sort*} (B : ι → V →L[ℝ] V →L[ℂ] ℂ)
    (w : ι → L.torsionPoints) {C : ℝ≥0}
    (h_nonempty : ∃ D₀ : ℝ≥0, ∀ i : ι, HasShiftBound L v (B i) (w i) D₀)
    (h_double : ∀ D : ℝ≥0, (∀ i : ι, HasShiftBound L v (B i) (w i) D) →
      ∀ i : ι, HasShiftBound L v (B i + B i) (w i) (D * C)) :
    ∀ i : ι, HasShiftBound L v (B i) (w i) C := by
  let P (D : ℝ≥0) : Prop := ∀ i : ι, HasShiftBound L v (B i) (w i) D
  have h_ne : Nonempty (Subtype P) := nonempty_subtype.mpr h_nonempty
  set D : ℝ≥0 := ⨅ D' : Subtype P, D'.val
  have hD : P D := fun i φ hφ hb y ↦
    NNReal.le_iInf_mul fun D' : Subtype P ↦ D'.property i φ hφ hb y
  have hsqrt : P (NNReal.sqrt (D * C)) := by
    intro i φ hφ hb y
    have h_sq_mem : (fun x ↦ φ x * φ (x + 0)) ∈ thetaSizes L v (B i + B i) :=
      mul_shift_mem_thetaSizes hφ hφ 0
    have h_sq_bdd : BddAbove (range fun x ↦ φ x * φ (x + 0)) := by
      simpa only [add_zero] using hb.range_mul hb
    have hstep := h_double D hD i _ h_sq_mem h_sq_bdd y
    have h1 : (φ y ^ 2) ^ 2 ≤ (D * C) * (⨆ x : L.torsionPoints, φ x * φ (x + w i)) ^ 2 := by
      simpa only [add_zero, ← sq, mul_pow, NNReal.iSup_pow] using hstep
    rw [← NNReal.le_sqrt_iff_sq_le, NNReal.sqrt_mul, NNReal.sqrt_sq] at h1
    exact h1
  have hsq : D ^ 2 ≤ D * C :=
    NNReal.le_sqrt_iff_sq_le.mp (ciInf_le' Subtype.val (⟨_, hsqrt⟩ : Subtype P))
  have hDC : D ≤ C := by
    rcases eq_or_ne D 0 with hD0 | hD0
    · rw [hD0]
      exact zero_le
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) (pos_iff_ne_zero.mpr hD0)
  intro i φ hφ hb y
  calc φ y ^ 2 ≤ D * ⨆ x, φ x * φ (x + w i) := hD i φ hφ hb y
    _ ≤ C * ⨆ x, φ x * φ (x + w i) := by gcongr

/-- The theta size in degree `(4 * n) • B` of `a • (z ↦ g (2 • z) ^ n)` at `y` is
`thetaSize L v B g (2 • y) ^ n * v a`. -/
private theorem thetaSize_nsmul_comp_two_smul (a : ℂ) (g : V → ℂ) (n : ℕ) (y : L.torsionPoints) :
    thetaSize L v ((4 * n) • B) (a • fun z ↦ g ((2 : ℂ) • z) ^ n) y =
      thetaSize L v B g (2 • y) ^ n * v a := by
  have h1 : thetaSize L v (4 • B) (fun z ↦ g ((2 : ℂ) • z)) y = thetaSize L v B g (2 • y) := by
    simp only [thetaSize_apply, _root_.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      AddSubmonoidClass.coe_nsmul, ofNat_smul_eq_nsmul ℂ, B.map_nsmul_nsmul 2 2, Nat.reduceMul]
  have h2 : thetaSize L v ((4 * n) • B) (fun z ↦ g ((2 : ℂ) • z) ^ n) y =
      thetaSize L v B g (2 • y) ^ n := by
    have hB : (4 * n) • B = n • (4 • B) := by
      ext u z
      simp only [_root_.smul_apply, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hpow : (fun z ↦ g ((2 : ℂ) • z) ^ n) = (fun z ↦ g ((2 : ℂ) • z)) ^ n :=
      funext fun _ ↦ (Pi.pow_apply _ _ _).symm
    rw [hB, hpow, thetaSize_nsmul_pow, Pi.pow_apply, h1]
  rw [thetaSize_smul, h2, mul_comm]

/-! ### Boundedness and shift bounds for full lattices -/

section FullLattice

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every size function of a full lattice is bounded above on the torsion points. -/
theorem bddAbove_of_mem_thetaSizes {φ : L.torsionPoints → ℝ≥0} (hφ : φ ∈ thetaSizes L v B) :
    BddAbove (range φ) := by
  obtain ⟨D, rfl, hD, g, hg, rfl⟩ := hφ
  obtain ⟨n, hn, hχn⟩ := hD.exists_semichar_pow_eq_one
  have hpos4 : ((4 * n) • D).IsPositive := hD.isPositive.nsmul (mul_ne_zero (by norm_num) hn)
  obtain ⟨hN, hNL⟩ := ((4 * n) • D).relIndex_ne_zero_and_nsmul_relIndex_mem hpos4.nondegenerate
  set N := L.toAddSubgroup.relIndex (((4 * n) • D).riemannForm.dualSubmodule L).toAddSubgroup
  let g₂ : V → ℂ := fun z ↦ g ((2 : ℂ) • z) ^ n
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp
    (hD.isPositive.pow_mem_span_twistedTranslate_comp_two_smul_pow hn hχn hg)
  refine ⟨1 ⊔ iSup (v ∘ c), forall_mem_range.mpr fun x ↦ ?_⟩
  obtain ⟨m, hm, hx⟩ := Submodule.mem_torsionPoints_iff.mp x.property
  let H : Submodule ℤ L.torsionPoints := L.comap ((N * m) • L.torsionPoints.subtype)
  have hmem_H (z : L.torsionPoints) : z ∈ H ↔ (N * m) • (z : V) ∈ L := by
    simp [H, Submodule.mem_comap]
  have : HasUniqueDiv V := .of_isTorsionFree ℂ V
  have h_fin : (range fun z : H ↦ thetaSize L v D.form g z).Finite :=
    Submodule.finite_range_on_nsmul_torsionPoints_of_factorsThrough_mkQ (mul_ne_zero hN hm)
      (factorsThrough_mkQ_of_mem_thetaSizes (thetaSize_mem_thetaSizes hD hg))
  set M : ℝ≥0 := ⨆ z : H, thetaSize L v D.form g z
  have h_le (z : L.torsionPoints) (hz : z ∈ H) : thetaSize L v D.form g z ≤ M :=
    le_ciSup h_fin.bddAbove ⟨z, hz⟩
  have h_size_pow_le (z : H) :
      thetaSize L v ((4 * n) • D).form (g ^ (4 * n)) z ≤ M ^ n * iSup (v ∘ c) := by
    rw [← hc]
    refine thetaSize_sum_le fun i _ ↦ ?_
    let a : L.torsionPoints :=
      ⟨i, Submodule.le_torsionPoints_of_nsmul_mem hN hNL (ht i.property)⟩
    have ha : a ∈ H := (hmem_H a).mpr (by
      rw [mul_comm, mul_smul]; exact nsmul_mem (hNL _ (ht i.property)) m)
    rw [← map_smul]
    calc thetaSize L v ((4 * n) • D).form (((4 * n) • D).twistedTranslate a (c i • g₂)) z
        = thetaSize L v ((4 * n) • D).form (c i • g₂) (z + a) :=
          thetaSize_twistedTranslate ((4 * n) • D) (c i • g₂) a z
      _ = thetaSize L v D.form g (2 • ((z : L.torsionPoints) + a)) ^ n * v (c i) := by
          rw [form_nsmul]
          exact thetaSize_nsmul_comp_two_smul (c i) g n ((z : L.torsionPoints) + a)
      _ ≤ M ^ n * iSup (v ∘ c) := by
          gcongr
          exacts [h_le _ (nsmul_mem (add_mem z.property ha) 2), Finite.le_ciSup (v ∘ c) i]
  have h_pow : M ^ (4 * n) ≤ M ^ n * iSup (v ∘ c) := by
    rw [NNReal.iSup_pow]
    refine ciSup_le' fun z ↦ ?_
    simpa only [form_nsmul, thetaSize_nsmul_pow, Pi.pow_apply] using h_size_pow_le z
  have hx_H : x ∈ H :=
    (hmem_H x).mpr (by rw [mul_smul]; exact nsmul_mem hx N)
  exact (h_le _ hx_H).trans (TauCeti.le_one_sup_of_pow_le_pow_mul (by omega) h_pow)

/-- Every value of a size function is at most its supremum. -/
theorem le_iSup_of_mem_thetaSizes {φ : L.torsionPoints → ℝ≥0} (hφ : φ ∈ thetaSizes L v B)
    (x : L.torsionPoints) : φ x ≤ iSup φ :=
  le_ciSup (bddAbove_of_mem_thetaSizes hφ) x

/-- For a theta function of an ample datum on a full lattice, the theta norm is the finite `ℝ≥0`
supremum of its sizes. -/
theorem IsAmpleType.thetaNorm_eq_coe_iSup {D : AppellHumbertData L} (hD : D.IsAmpleType) {f : V → ℂ}
    (hf : f ∈ D.thetaSpace) :
    thetaNorm L v D.form f = ↑(⨆ x : L.torsionPoints, thetaSize L v D.form f x) :=
  (ENNReal.coe_iSup (bddAbove_of_mem_thetaSizes (thetaSize_mem_thetaSizes hD hf))).symm

/-- Under `HasMultiplicativeThetaNorm`, the theta norm of a product of theta functions of ample
data `D`, `D'` in the sum of degrees is the product of their theta norms. -/
theorem HasMultiplicativeThetaNorm.thetaNorm_mul (h : HasMultiplicativeThetaNorm L v)
    {D D' : AppellHumbertData L} (hD : D.IsAmpleType) (hD' : D'.IsAmpleType) {f g : V → ℂ}
    (hf : f ∈ D.thetaSpace) (hg : g ∈ D'.thetaSpace) :
    thetaNorm L v (D.form + D'.form) (f * g) =
      thetaNorm L v D.form f * thetaNorm L v D'.form g := by
  have hφ := thetaSize_mem_thetaSizes (v := v) hD hf
  have hψ := thetaSize_mem_thetaSizes (v := v) hD' hg
  have hbφ := bddAbove_of_mem_thetaSizes hφ
  have hbψ := bddAbove_of_mem_thetaSizes hψ
  have hbφψ : BddAbove (range (thetaSize L v D.form f * thetaSize L v D'.form g)) :=
    hbφ.range_mul hbψ
  rw [hD.thetaNorm_eq_coe_iSup hf, hD'.thetaNorm_eq_coe_iSup hg, thetaNorm_def, thetaSize_add_mul,
    ← ENNReal.coe_mul, ← h hφ hψ hbφ hbψ]
  exact (ENNReal.coe_iSup hbφψ).symm

/-- Under `HasMultiplicativeThetaNorm`, the supremum of a finite product of sizes `φ i` is the
product of their suprema. -/
theorem HasMultiplicativeThetaNorm.iSup_prod (h : HasMultiplicativeThetaNorm L v) {ι : Type*}
    {s : Finset ι} {B : ι → V →L[ℝ] V →L[ℂ] ℂ} {φ : ι → L.torsionPoints → ℝ≥0}
    (hφ : ∀ i ∈ s, φ i ∈ thetaSizes L v (B i)) :
    iSup (∏ i ∈ s, φ i) = ∏ i ∈ s, iSup (φ i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [Pi.one_def]
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hφ
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hψ := prod_mem_thetaSizes hs hφ.2
    rw [Finset.prod_cons, Finset.prod_cons, ← ih hφ.2]
    exact h hφ.1 hψ (bddAbove_of_mem_thetaSizes hφ.1) (bddAbove_of_mem_thetaSizes hψ)

/-- On a full lattice, the theta norm of a nonzero continuous function is positive, in any degree:
a nonzero continuous function does not vanish at every torsion point. -/
theorem thetaNorm_pos {f : V → ℂ} (hf : Continuous f) (h_ne : f ≠ 0) :
    0 < thetaNorm L v B f := by
  obtain ⟨x, hx⟩ : ∃ x : L.torsionPoints, f x ≠ 0 := by
    by_contra! h
    exact h_ne (hf.eq_zero_of_vanishes_on_torsionPoints h)
  refine (ENNReal.coe_pos.mpr ?_).trans_le (thetaSize_le_thetaNorm f x)
  rw [thetaSize_apply, map_mul]
  exact mul_pos (v.pos_iff.mpr (exp_ne_zero _)) (v.pos_iff.mpr hx)

/-- If `B + B'` satisfies the shift bound with constant `1` at `y - x - w`, then
`φ x * ψ y ≤ ⨆ z, φ z * ψ (z + w)` for all sizes `φ`, `ψ` of degrees `B`, `B'`. -/
theorem mul_le_iSup_of_hasShiftBound {φ ψ : L.torsionPoints → ℝ≥0}
    (hφ : φ ∈ thetaSizes L v B) (hψ : ψ ∈ thetaSizes L v B') {x y w : L.torsionPoints}
    (h_shift : HasShiftBound L v (B + B') (y - x - w) 1) :
    φ x * ψ y ≤ ⨆ z : L.torsionPoints, φ z * ψ (z + w) := by
  set d : L.torsionPoints := y - x - w with hd
  let ρ (k : ℕ) : ℝ≥0 := ⨆ z : L.torsionPoints, φ z * ψ (z + (w + k • d))
  have h_le (k : ℕ) (z : L.torsionPoints) : φ z * ψ (z + (w + k • d)) ≤ ρ k :=
    le_iSup_of_mem_thetaSizes (mul_shift_mem_thetaSizes hφ hψ _) z
  obtain ⟨n, hn, hnd⟩ := Submodule.mem_torsionPoints_iff.mp d.property
  have hd0 : L.mkQ (n • (d : V)) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hnd
  have h_per : ρ 0 = ρ n := by
    refine iSup_congr fun z ↦ congrArg (φ z * ·) (factorsThrough_mkQ_of_mem_thetaSizes hψ ?_)
    simp only [zero_smul, add_zero, Submodule.coe_add, AddSubmonoidClass.coe_nsmul, map_add, hd0]
  have h_convex (k : ℕ) : ρ (k + 1) * ρ (k + 1) ≤ ρ k * ρ (k + 1 + 1) := by
    let F (z : L.torsionPoints) : ℝ≥0 := φ z * ψ (z + (w + (k + 1) • d))
    calc ρ (k + 1) * ρ (k + 1) = ⨆ z, F z ^ 2 := by rw [← sq, NNReal.iSup_pow]
      _ ≤ 1 * ⨆ z, F z * F (z + d) := ciSup_le' (h_shift _ (mul_shift_mem_thetaSizes hφ hψ _)
          (bddAbove_of_mem_thetaSizes (mul_shift_mem_thetaSizes hφ hψ _)))
      _ = ⨆ z, φ (z + d) * ψ (z + d + (w + k • d)) *
            (φ z * ψ (z + (w + (k + 1 + 1) • d))) := by
          rw [one_mul]
          refine iSup_congr fun z ↦ ?_
          have h1 : z + (w + (k + 1) • d) = z + d + (w + k • d) := by
            rw [succ_nsmul]; abel
          have h2 : z + d + (w + (k + 1) • d) = z + (w + (k + 1 + 1) • d) := by
            rw [add_nsmul d (k + 1) 1, one_smul]; abel
          dsimp only [F]
          rw [h1, h2]
          ring
      _ ≤ ρ k * ρ (k + 1 + 1) :=
          ciSup_le' fun z ↦ mul_le_mul' (h_le k (z + d)) (h_le (k + 1 + 1) z)
  by_contra! h_lt
  have h_step (k : ℕ) : ρ k < ρ (k + 1) := by
    induction k with
    | zero =>
      have hy : x + (w + 1 • d) = y := by
        rw [one_smul, hd]
        abel
      have h0 : ρ 0 < φ x * ψ y := by simpa [ρ] using h_lt
      exact h0.trans_le (hy ▸ h_le 1 x)
    | succ k ih =>
      have hpos : 0 < ρ (k + 1) := (zero_le : 0 ≤ ρ k).trans_lt ih
      have h1 : ρ k * ρ (k + 1) < ρ (k + 1) * ρ (k + 1) := mul_lt_mul_of_pos_right ih hpos
      have h2 : ρ k * ρ (k + 1) < ρ k * ρ (k + 1 + 1) := h1.trans_le (h_convex k)
      exact lt_of_mul_lt_mul_left h2 (zero_le : 0 ≤ ρ k)
  exact (strictMono_nat_of_lt_succ h_step (Nat.pos_of_ne_zero hn)).ne h_per

/-- If `D` is ample, `D.form - B'` has positive Riemann form, and the shift bound for `w` with
constant `C` holds for the sizes of all theta functions of `D`, then `HasShiftBound L v B' w C`
holds. -/
theorem HasShiftBound.of_hasPositiveRiemannForm_sub {D : AppellHumbertData L} (hD : D.IsAmpleType)
    (h_pos : (D.form - B').HasPositiveRiemannForm) {w : L.torsionPoints} {C : ℝ≥0}
    (h_shift : ∀ f ∈ D.thetaSpace, ∀ y : L.torsionPoints,
      thetaSize L v D.form f y ^ 2 ≤
        C * ⨆ x : L.torsionPoints, thetaSize L v D.form f x * thetaSize L v D.form f (x + w)) :
    HasShiftBound L v B' w C := by
  intro φ₀ hφ₀ _ x
  obtain ⟨D', rfl, hD', f, hf, rfl⟩ := hφ₀
  have hφ : thetaSize L v D'.form f ∈ thetaSizes L v D'.form := thetaSize_mem_thetaSizes hD' hf
  have h_ample' : (D - D').IsAmpleType :=
    hD.sub hD' (by simpa only [isPositive_iff_hasPositiveRiemannForm, form_sub] using h_pos)
  obtain ⟨g, hg, hg0⟩ := h_ample'.isPositive.exists_mem_thetaSpace_ne_zero
  have hσ : thetaSize L v (D - D').form g ∈ thetaSizes L v (D - D').form :=
    thetaSize_mem_thetaSizes h_ample' hg
  have hσ_pos : 0 < iSup (thetaSize L v (D - D').form g) := by
    have h := thetaNorm_pos (L := L) (v := v) (B := (D - D').form)
      (differentiable_of_mem_thetaSpace hg).continuous hg0
    rwa [h_ample'.thetaNorm_eq_coe_iSup hg, ENNReal.coe_pos] at h
  set φ : L.torsionPoints → ℝ≥0 := thetaSize L v D'.form f
  set σ : L.torsionPoints → ℝ≥0 := thetaSize L v (D - D').form g
  set S : ℝ≥0 := ⨆ z : L.torsionPoints, φ z * φ (z + w)
  have h_sq_le (s : L.torsionPoints) : φ x ^ 2 * σ s ^ 2 ≤ C * (S * iSup σ ^ 2) := by
    let t : L.torsionPoints := s - x
    obtain ⟨u, hu⟩ := D.exists_torsionPoint_riemannForm_eq hD.isPositive.nondegenerate D' t
    have h_mem : D'.twistedTranslate (u - t : L.torsionPoints) f *
        (D - D').twistedTranslate u g ∈ D.thetaSpace := by
      rw [Submodule.coe_sub]
      exact twistedTranslate_mul_twistedTranslate_sub_mem_thetaSpace hf hg hu
    have h_size (y : L.torsionPoints) :
        thetaSize L v D.form (D'.twistedTranslate (u - t : L.torsionPoints) f *
          (D - D').twistedTranslate u g) y = φ (y + (u - t)) * σ (y + u) := by
      have hform : D.form = D'.form + (D - D').form := by
        ext a b; simp only [form_sub, _root_.add_apply, _root_.sub_apply, add_sub_cancel]
      rw [hform, thetaSize_add_mul, Pi.mul_apply, thetaSize_twistedTranslate,
        thetaSize_twistedTranslate]
    calc φ x ^ 2 * σ s ^ 2
        = (φ (s - u + (u - t)) * σ (s - u + u)) ^ 2 := by
            have hx : s - u + (u - t) = x := by
              simp only [t]
              abel
            rw [hx, sub_add_cancel, mul_pow]
      _ ≤ C * ⨆ z, φ (z + (u - t)) * σ (z + u) * (φ (z + w + (u - t)) * σ (z + w + u)) := by
            simpa only [← h_size] using h_shift _ h_mem (s - u)
      _ ≤ C * (S * iSup σ ^ 2) := by
            gcongr
            refine ciSup_le' fun z ↦ ?_
            rw [mul_mul_mul_comm, add_right_comm z w, sq]
            gcongr
            exacts [le_iSup_of_mem_thetaSizes (mul_shift_mem_thetaSizes hφ hφ w) _,
              le_iSup_of_mem_thetaSizes hσ _, le_iSup_of_mem_thetaSizes hσ _]
  refine le_of_mul_le_mul_right ?_ (pow_pos hσ_pos 2)
  calc φ x ^ 2 * iSup σ ^ 2 = φ x ^ 2 * ⨆ s, σ s ^ 2 := by rw [NNReal.iSup_pow]
    _ ≤ C * (S * iSup σ ^ 2) := NNReal.mul_iSup_le h_sq_le
    _ = C * S * iSup σ ^ 2 := (mul_assoc C S _).symm

end FullLattice

end TauCeti.AppellHumbertData
