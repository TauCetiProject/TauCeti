/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
import Mathlib.RingTheory.Complex

/-!
# Homothety classes and multiplier orders of period pairs

Two period pairs `L` and `L'` are homothetic (`PeriodPair.Homothetic`) when `L'.lattice = c Λ` for
some `c : ℂˣ`. Quotienting `PeriodPair` by homothety yields `TauCeti.PeriodPairHomothetyClass`,
whose elements correspond to `SL(2, ℤ)`-orbits in the upper half-plane `ℍ`.

The complex scalar multiplier order (`Submodule.leftOrder`) of a period lattice is invariant under
rescaling, homothety, and the `SL(2, ℤ)` action on `ℍ`, so it descends to
`TauCeti.PeriodPairHomothetyClass.leftOrder`. Every multiplier `α` satisfies the quadratic
characteristic equation `α² - (2 Re α) α + |α|² = 0` with integer trace and norm, hence is an
algebraic integer; the real multipliers are the integers, and the multiplier order is `ℤ` exactly
when all multipliers are real. Ring endomorphisms of `ℂ` preserve `leftOrder`, and any ring
endomorphism fixing one non-real multiplier fixes the entire multiplier order.

## Main definitions

* `PeriodPair.Homothetic`: homothety `∃ c : ℂˣ, L'.lattice = (c • L).lattice` between period pairs.
* `TauCeti.PeriodPairHomothetyClass`: the quotient of `PeriodPair` by homothety, with universal map
  `TauCeti.PeriodPairHomothetyClass.lift` and multiplier order
  `TauCeti.PeriodPairHomothetyClass.leftOrder`.

## Main results

* `UpperHalfPlane.homothetic_periodPair_iff`: `ℤ τ + ℤ` and `ℤ τ' + ℤ` are homothetic iff `τ'` lies
  in the `SL(2, ℤ)`-orbit of `τ`.
* `PeriodPair.leftOrder_lattice_smul`, `PeriodPair.Homothetic.leftOrder_lattice_eq`,
  `UpperHalfPlane.leftOrder_lattice_periodPair_smul`,
  `UpperHalfPlane.mem_leftOrder_lattice_periodPair_iff`: rescaling, homothety, and `SL(2, ℤ)`
  invariance and generator characterization of the complex scalar multiplier order `leftOrder`.
* `PeriodPair.intCast_mul_sub_mul_eq_normSq`,
  `PeriodPair.exists_sq_sub_intCast_mul_add_intCast_eq_zero`: the integer matrix of a
  multiplier `α` has determinant `|α|²`, and `α² - (2 Re α) α + |α|² = 0` with
  integer trace and norm.
* `PeriodPair.isIntegral_of_mem_leftOrder_lattice`: every multiplier is an algebraic integer.
* `PeriodPair.exists_intCast_eq_of_mem_leftOrder_lattice_of_im_eq_zero`,
  `PeriodPair.leftOrder_lattice_eq_bot_iff`: the real multipliers are the integers, and the
  multiplier order is `ℤ` exactly when all multipliers are real.
* `PeriodPair.map_mem_leftOrder_lattice`,
  `PeriodPair.exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice`,
  `PeriodPair.map_eq_self_of_mem_leftOrder_lattice`: ring endomorphisms of `ℂ` preserve `leftOrder`;
  a nonzero integer multiple of the lattice lies in `(ℤ + ℤ ω) · Ω`; fixing one non-real multiplier
  fixes all of them.
* `PeriodPair.mem_leftOrder_lattice_of_mul_ω`: a complex number carrying both basis periods into
  the lattice is a multiplier.
* `PeriodPair.exists_smul_g₂_eq_and_g₃_eq`, `PeriodPair.g₂_mul_g₃_div_mul_weierstrassP_smul`: a
  lattice with `g₂ g₃ ≠ 0` is homothetic to one with `g₂ = g₃`, and the Weber function
  `g₂ g₃ / (g₂³ - 27 g₃²) · ℘` is homothety invariant.
-/

public section

noncomputable section

open Complex PeriodPair UpperHalfPlane
open scoped MatrixGroups

namespace PeriodPair

/-- Two period pairs `L` and `L'` are **homothetic** when `L'.lattice = (c • L).lattice` for some
nonzero complex number `c ∈ ℂˣ`. -/
def Homothetic (L L' : PeriodPair) : Prop := ∃ c : ℂˣ, L'.lattice = (c • L).lattice

/-- Unfolding `PeriodPair.Homothetic`. -/
theorem homothetic_def {L L' : PeriodPair} :
    L.Homothetic L' ↔ ∃ c : ℂˣ, L'.lattice = (c • L).lattice := Iff.rfl

/-- Period pairs with the same underlying lattice are homothetic. -/
theorem Homothetic.of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.Homothetic L' := ⟨1, by rw [one_smul, h]⟩

/-- Homothety of period pairs is reflexive. -/
@[refl, simp] theorem Homothetic.refl (L : PeriodPair) : L.Homothetic L := .of_lattice_eq rfl

/-- Homothety of period pairs is symmetric. -/
@[symm] theorem Homothetic.symm {L L' : PeriodPair} (h : L.Homothetic L') : L'.Homothetic L :=
  let ⟨c, hc⟩ := h; ⟨c⁻¹, by rw [lattice_smul_eq_of_lattice_eq c⁻¹ hc, inv_smul_smul]⟩

/-- Homothety of period pairs is transitive. -/
@[trans] theorem Homothetic.trans {L₁ L₂ L₃ : PeriodPair}
    (h₁ : L₁.Homothetic L₂) (h₂ : L₂.Homothetic L₃) : L₁.Homothetic L₃ :=
  let ⟨c₁, hc₁⟩ := h₁; let ⟨c₂, hc₂⟩ := h₂
  ⟨c₂ * c₁, by rw [hc₂, lattice_smul_eq_of_lattice_eq c₂ hc₁, mul_smul]⟩

/-- Every period pair is homothetic to any nonzero complex rescaling of itself. -/
@[simp] theorem homothetic_smul_right (c : ℂˣ) (L : PeriodPair) : L.Homothetic (c • L) := ⟨c, rfl⟩

/-- Any nonzero complex rescaling of a period pair is homothetic to the original pair. -/
@[simp] theorem homothetic_smul_left (c : ℂˣ) (L : PeriodPair) : (c • L).Homothetic L :=
  (L.homothetic_smul_right c).symm

open scoped Pointwise in
/-- Rescaling a period pair by `c ∈ ℂˣ` does not change the left order of its lattice. -/
@[simp]
theorem leftOrder_lattice_smul (c : ℂˣ) (L : PeriodPair) :
    (c • L).lattice.leftOrder = L.lattice.leftOrder := by
  rw [lattice_smul]
  exact L.lattice.leftOrder_smul c.isUnit.isRegular.left (by simp)

/-- Homothetic period pairs have the same complex multiplier order. -/
theorem Homothetic.leftOrder_lattice_eq {L L' : PeriodPair} (h : L.Homothetic L') :
    L.lattice.leftOrder = L'.lattice.leftOrder := by
  obtain ⟨c, hc⟩ := homothetic_def.mp h; rw [hc, leftOrder_lattice_smul]

section Multipliers

/-! ### Multipliers are algebraic integers of degree at most two

This follows J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in
Mathematics 106, Springer, 2009, §VI.5: write `α ω₁ = a ω₁ + b ω₂` and
`α ω₂ = e ω₁ + f ω₂` with integers `a, b, e, f`; then `α` is a root of the characteristic
polynomial of this integer matrix, whose determinant is `|α|²`, and a real multiplier is an
integer. -/

open ComplexConjugate

variable {L : PeriodPair}

/-- The integer matrix `[[a, e], [b, f]]` of a multiplier `α` is the matrix of multiplication by
`α` in the `ℝ`-basis `ω₁, ω₂` of `ℂ`. -/
private lemma leftMulMatrix_basis {α : ℂ} {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    Algebra.leftMulMatrix L.basis α = !![(a : ℝ), e; b, f] := by
  have h₁ : α * L.basis 0 = (a : ℝ) • L.basis 0 + (b : ℝ) • L.basis 1 := by
    simp [Complex.real_smul, hab]
  have h₂ : α * L.basis 1 = (e : ℝ) • L.basis 0 + (f : ℝ) • L.basis 1 := by
    simp [Complex.real_smul, hef]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Algebra.leftMulMatrix_eq_repr_mul, Fin.zero_eta, Fin.mk_one, h₁, h₂, map_add,
      map_smul, Module.Basis.repr_self, add_apply, smul_apply] <;> simp

/-- **The determinant is the norm.** If `α ω₁ = a ω₁ + b ω₂` and `α ω₂ = e ω₁ + f ω₂`, the
determinant `a f - b e` of the integer matrix of `α` is its norm `|α|²` over `ℝ`. -/
theorem intCast_mul_sub_mul_eq_normSq {α : ℂ} {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    ((a * f - b * e : ℤ) : ℝ) = Complex.normSq α := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_eq_matrix_det L.basis,
    leftMulMatrix_basis hab hef, Matrix.det_fin_two_of]
  push_cast
  ring

/-- The trace `a + f` of the integer matrix of a multiplier `α` is its trace `2 Re α` over `ℝ`. -/
private lemma intCast_add_eq_two_mul_re {α : ℂ} {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    ((a + f : ℤ) : ℝ) = 2 * α.re := by
  rw [← Algebra.trace_complex_apply, Algebra.trace_eq_matrix_trace L.basis,
    leftMulMatrix_basis hab hef, Matrix.trace_fin_two_of]
  push_cast
  rfl

/-- A real multiplier is the integer `a = f`, with `b = e = 0`. -/
private lemma eq_intCast_of_im_eq_zero {α : ℂ} (him : α.im = 0) {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    α = a ∧ b = 0 ∧ e = 0 ∧ α = f := by
  have hα : α = (α.re : ℂ) := Complex.ext rfl (by simp [him])
  have hind := LinearIndependent.pair_iff.mp L.indep
  obtain ⟨h₁, h₂⟩ := hind (α.re - a) (-b) (by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_intCast]
    rw [← hα]
    linear_combination -hab)
  obtain ⟨h₃, h₄⟩ := hind (-e) (α.re - f) (by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_intCast]
    rw [← hα]
    linear_combination -hef)
  refine ⟨?_, by exact_mod_cast neg_eq_zero.mp h₂, by exact_mod_cast neg_eq_zero.mp h₃, ?_⟩
  · rw [hα, sub_eq_zero.mp h₁, Complex.ofReal_intCast]
  · rw [hα, sub_eq_zero.mp h₄, Complex.ofReal_intCast]

/-- **The characteristic equation of a multiplier.** A multiplier `α` satisfies
`α² - t α + n = 0` with integers `t = 2 Re α` and `n = |α|²`. -/
theorem exists_sq_sub_intCast_mul_add_intCast_eq_zero {α : ℂ} (hα : α ∈ L.lattice.leftOrder) :
    ∃ t n : ℤ, α ^ 2 - t * α + n = 0 ∧ (t : ℝ) = 2 * α.re ∧ (n : ℝ) = Complex.normSq α := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₁_mem_lattice)
  obtain ⟨e, f, hef⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₂_mem_lattice)
  have hn := intCast_mul_sub_mul_eq_normSq hab hef
  have ht := intCast_add_eq_two_mul_re hab hef
  have ht' : ((a + f : ℤ) : ℂ) = α + conj α := by
    rw [Complex.add_conj, ← ht]; norm_cast
  have hn' : ((a * f - b * e : ℤ) : ℂ) = α * conj α := by
    rw [Complex.mul_conj, ← hn]; norm_cast
  exact ⟨a + f, a * f - b * e, by linear_combination hn' - α * ht', ht, hn⟩

/-- Every multiplier is an algebraic integer. -/
theorem isIntegral_of_mem_leftOrder_lattice {α : ℂ} (hα : α ∈ L.lattice.leftOrder) :
    IsIntegral ℤ α :=
  isIntegral_of_smul_mem_submodule L.lattice
    (fun h ↦ L.ω₁_ne_zero ((Submodule.eq_bot_iff _).mp h _ L.ω₁_mem_lattice))
    (Submodule.fg_span (Set.toFinite _)) α (Submodule.mem_leftOrder_iff.mp hα)

variable (L) in
/-- Some half-period is moved out of the lattice by `α`, if `α + conj(α) = 1`: otherwise `α / 2`
would be a multiplier of the lattice, hence an algebraic integer, and so would be
`α / 2 + conj(α) / 2 = 1 / 2`. -/
theorem exists_two_mul_mem_mul_notMem {α : ℂ} (hα : α + (starRingEnd ℂ) α = 1) :
    ∃ x : ℂ, 2 * x ∈ L.lattice ∧ α * x ∉ L.lattice := by
  by_contra! h
  have hmem : α / 2 ∈ L.lattice.leftOrder := by
    rw [Submodule.mem_leftOrder_iff]
    intro l hl
    have := h (l / 2) (by rwa [mul_div_cancel₀ _ two_ne_zero])
    rwa [mul_div_assoc', ← div_mul_eq_mul_div] at this
  have hint := L.isIntegral_of_mem_leftOrder_lattice hmem
  have hhalf : IsIntegral ℤ ((1 / 2 : ℚ) : ℂ) := by
    have heq : α / 2 + (starRingEnd ℂ).toIntAlgHom (α / 2) = ((1 / 2 : ℚ) : ℂ) := by
      rw [RingHom.toIntAlgHom_apply, map_div₀, map_ofNat, ← add_div, hα]
      push_cast
      ring
    exact heq ▸ hint.add (hint.map (starRingEnd ℂ).toIntAlgHom)
  rw [isIntegral_ratCast_iff, IsIntegrallyClosed.isIntegral_iff (R := ℤ)] at hhalf
  obtain ⟨n, hn⟩ := hhalf
  have : (2 * n : ℚ) = 1 := by simp only [eq_intCast] at hn; rw [hn]; norm_num
  norm_cast at this
  omega

/-- The real multipliers are the integers. -/
theorem exists_intCast_eq_of_mem_leftOrder_lattice_of_im_eq_zero {α : ℂ}
    (hα : α ∈ L.lattice.leftOrder) (him : α.im = 0) :
    ∃ m : ℤ, (m : ℂ) = α := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₁_mem_lattice)
  obtain ⟨e, f, hef⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₂_mem_lattice)
  exact ⟨a, (eq_intCast_of_im_eq_zero him hab hef).1.symm⟩

variable (L) in
/-- **No complex multiplication.** The multiplier ring is `ℤ` exactly when every multiplier is
real. -/
theorem leftOrder_lattice_eq_bot_iff :
    L.lattice.leftOrder = ⊥ ↔ ∀ α ∈ L.lattice.leftOrder, α.im = 0 := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Algebra.mem_bot] at hα
    obtain ⟨m, rfl⟩ := hα
    simp
  · refine le_antisymm (fun α hα ↦ ?_) bot_le
    obtain ⟨m, hm⟩ := exists_intCast_eq_of_mem_leftOrder_lattice_of_im_eq_zero hα (h α hα)
    exact Algebra.mem_bot.mpr ⟨m, by simpa using hm⟩

/-- Any ring endomorphism of `ℂ` preserves the multiplier order `L.lattice.leftOrder`. -/
theorem map_mem_leftOrder_lattice {σ : ℂ →+* ℂ} {a : ℂ} (ha : a ∈ L.lattice.leftOrder) :
    σ a ∈ L.lattice.leftOrder := by
  obtain ⟨T, N, hquad, -, -⟩ := L.exists_sq_sub_intCast_mul_add_intCast_eq_zero ha
  have hmap : σ a ^ 2 - (T : ℂ) * σ a + (N : ℂ) = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero] using congrArg σ hquad
  have hfac : (σ a - a) * (σ a - ((T : ℂ) - a)) = 0 := by linear_combination hmap - hquad
  rcases mul_eq_zero.mp hfac with h | h
  · rw [sub_eq_zero.mp h]; exact ha
  · rw [sub_eq_zero.mp h]; exact sub_mem (Subalgebra.intCast_mem _ T) ha

private theorem eq_zero_of_intCast_add_intCast_mul_eq_zero {x y : ℤ} {ω : ℂ}
    (hω : ω.im ≠ 0) (h : (x : ℂ) + (y : ℂ) * ω = 0) : y = 0 := by
  simpa [hω] using congrArg Complex.im h

/-- Given a non-real multiplier `ω ∈ L.lattice.leftOrder` and a nonzero period `Ω ∈ L.lattice`,
there is a nonzero integer `m` such that every `l ∈ L.lattice` satisfies
`((x : ℂ) + (y : ℂ) * ω) * Ω = (m : ℂ) * l` for some integers `x, y : ℤ`. -/
theorem exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice {ω : ℂ}
    (hω : ω ∈ L.lattice.leftOrder) (hω_im : ω.im ≠ 0) {Ω : ℂ} (hΩ : Ω ∈ L.lattice)
    (hΩ_ne : Ω ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ l ∈ L.lattice,
      ∃ x y : ℤ, ((x : ℂ) + (y : ℂ) * ω) * Ω = (m : ℂ) * l := by
  obtain ⟨a, b, hab⟩ := L.mem_lattice.mp hΩ
  obtain ⟨c, e, hce⟩ := L.mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hω _ hΩ)
  have hm_ne : a * e - b * c ≠ 0 := by
    intro h0
    have h1 : ((e : ℂ) + ((-b : ℤ) : ℂ) * ω) * Ω = 0 := by
      have : ((a * e - b * c : ℤ) : ℂ) * L.ω₁ = 0 := by simp [h0]
      push_cast at this ⊢
      linear_combination this - (e : ℂ) * hab + (b : ℂ) * hce
    have h2 : (((-c : ℤ) : ℂ) + (a : ℂ) * ω) * Ω = 0 := by
      have : ((a * e - b * c : ℤ) : ℂ) * L.ω₂ = 0 := by simp [h0]
      push_cast at this ⊢
      linear_combination this + (c : ℂ) * hab - (a : ℂ) * hce
    have hb0 : b = 0 := neg_eq_zero.mp <|
      eq_zero_of_intCast_add_intCast_mul_eq_zero hω_im ((mul_eq_zero.mp h1).resolve_right hΩ_ne)
    have ha0 : a = 0 :=
      eq_zero_of_intCast_add_intCast_mul_eq_zero hω_im ((mul_eq_zero.mp h2).resolve_right hΩ_ne)
    exact hΩ_ne (by simpa [ha0, hb0] using hab.symm)
  refine ⟨a * e - b * c, hm_ne, fun l hl ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := L.mem_lattice.mp hl
  refine ⟨x * e - y * c, y * a - x * b, ?_⟩
  push_cast
  linear_combination (x * e - y * c : ℂ) * hab.symm + (y * a - x * b : ℂ) * hce.symm

/-- A ring endomorphism `σ` of `ℂ` fixing one non-real multiplier `ω ∈ L.lattice.leftOrder` fixes
every multiplier in `L.lattice.leftOrder`. -/
theorem map_eq_self_of_mem_leftOrder_lattice {ω : ℂ} (hω : ω ∈ L.lattice.leftOrder)
    (hω_im : ω.im ≠ 0) {σ : ℂ →+* ℂ} (hσ : σ ω = ω) {a : ℂ} (ha : a ∈ L.lattice.leftOrder) :
    σ a = a := by
  obtain ⟨m, hm_ne, hm⟩ :=
    L.exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice hω hω_im
      L.ω₁_mem_lattice L.ω₁_ne_zero
  obtain ⟨x, y, hxy⟩ := hm _ (Submodule.mem_leftOrder_iff.mp ha _ L.ω₁_mem_lattice)
  have hrel : (m : ℂ) * a = (x : ℂ) + (y : ℂ) * ω := by
    refine mul_right_cancel₀ L.ω₁_ne_zero ?_
    linear_combination -hxy
  refine mul_left_cancel₀ (Int.cast_ne_zero.mpr hm_ne) ?_
  have hmap := congrArg σ hrel
  simp only [map_mul, map_add, map_intCast, hσ] at hmap
  exact hmap.trans hrel.symm

/-- A complex number `α` with `α ω₁, α ω₂ ∈ Λ`, written in the basis `(ω₁, ω₂)` by the rows of an
integer matrix `A`, is a multiplier of `Λ`. -/
theorem mem_leftOrder_lattice_of_mul_ω {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : α * L.ω₁ = A 0 0 * L.ω₁ + A 0 1 * L.ω₂) (h₂ : α * L.ω₂ = A 1 0 * L.ω₁ + A 1 1 * L.ω₂) :
    α ∈ L.lattice.leftOrder := by
  refine Submodule.mem_leftOrder_iff.mpr fun z hz ↦ ?_
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  refine mem_lattice.mpr ⟨m * A 0 0 + n * A 1 0, m * A 0 1 + n * A 1 1, ?_⟩
  push_cast
  linear_combination -(m : ℂ) * h₁ - (n : ℂ) * h₂

end Multipliers

section Invariants

/-! ### Rescaling the invariants -/

variable (L : PeriodPair)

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
theorem g₂_mul_g₃_div_mul_weierstrassP_smul (c : ℂˣ) (z : ℂ) :
    (c • L).g₂ * (c • L).g₃ / ((c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2) * ℘[c • L] (c * z) =
      L.g₂ * L.g₃ / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) * ℘[L] z := by
  have hc := c.ne_zero
  have hΔc : (c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2 = (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / (c : ℂ) ^ 12 := by
    rw [g₂_smul, g₃_smul]
    field_simp
  rw [hΔc, weierstrassP_smul, g₂_smul, g₃_smul, div_div_eq_mul_div]
  field_simp

end Invariants

end PeriodPair

namespace UpperHalfPlane

/-- **Two upper-half-plane lattices `ℤ τ + ℤ` and `ℤ τ' + ℤ` are homothetic if and only if `τ'`
lies in the `SL(2, ℤ)`-orbit of `τ`.** -/
theorem homothetic_periodPair_iff {τ τ' : ℍ} :
    τ.periodPair.Homothetic τ'.periodPair ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ ⟨(Units.mk0 _ (denom_ne_zero γ τ))⁻¹,
    lattice_periodPair_smul γ τ⟩⟩
  obtain ⟨γ, hγ, -⟩ := exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq hc
  exact ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The complex multiplier order of `ℤ τ + ℤ` is invariant under the Möbius action of `SL(2, ℤ)`. -/
theorem leftOrder_lattice_periodPair_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).periodPair.lattice.leftOrder = τ.periodPair.lattice.leftOrder := by
  rw [lattice_periodPair_smul, PeriodPair.leftOrder_lattice_smul]

/-- A complex number `x` preserves `ℤ τ + ℤ` under multiplication if and only if `x` and `x τ` both
lie in `ℤ τ + ℤ`. -/
theorem mem_leftOrder_lattice_periodPair_iff {τ : ℍ} {x : ℂ} :
    x ∈ τ.periodPair.lattice.leftOrder ↔
      x ∈ τ.periodPair.lattice ∧ x * (τ : ℂ) ∈ τ.periodPair.lattice := by
  rw [Submodule.mem_leftOrder_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 1 (periodPair_ω₂ τ ▸ τ.periodPair.ω₂_mem_lattice),
    h (τ : ℂ) (periodPair_ω₁ τ ▸ τ.periodPair.ω₁_mem_lattice)⟩, fun ⟨hx₁, hxτ⟩ m hm ↦ ?_⟩
  obtain ⟨r, s, rfl⟩ := PeriodPair.mem_lattice.mp hm
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
  convert add_mem (τ.periodPair.lattice.smul_mem r hxτ) (τ.periodPair.lattice.smul_mem s hx₁)
    using 1
  simp only [zsmul_eq_mul]; ring

end UpperHalfPlane

namespace TauCeti

/-- The equivalence relation of homothety on `PeriodPair`. -/
private def periodPairHomotheticSetoid : Setoid PeriodPair :=
  ⟨PeriodPair.Homothetic, PeriodPair.Homothetic.refl, PeriodPair.Homothetic.symm,
    PeriodPair.Homothetic.trans⟩

/-- A **homothety class** of complex period lattices: the quotient of `PeriodPair` by
`PeriodPair.Homothetic`. -/
def PeriodPairHomothetyClass : Type := Quotient periodPairHomotheticSetoid

namespace PeriodPairHomothetyClass

/-- The homothety class of a period pair `L`. -/
def mk (L : PeriodPair) : PeriodPairHomothetyClass := Quotient.mk periodPairHomotheticSetoid L

/-- Every homothety class is represented by a period pair. -/
theorem mk_surjective : Function.Surjective mk := Quotient.mk_surjective

/-- Induction principle for `TauCeti.PeriodPairHomothetyClass`. -/
@[elab_as_elim] protected theorem ind {motive : PeriodPairHomothetyClass → Prop}
    (h : ∀ L, motive (mk L)) (x : PeriodPairHomothetyClass) : motive x := Quotient.ind h x

/-- Lift a homothety-invariant function on `PeriodPair` to `TauCeti.PeriodPairHomothetyClass`. -/
def lift {α : Sort*} (f : PeriodPair → α) (hf : ∀ L L', L.Homothetic L' → f L = f L') :
    PeriodPairHomothetyClass → α := Quotient.lift f hf

/-- Evaluating `PeriodPairHomothetyClass.lift` on `mk L` applies the underlying function to `L`. -/
@[simp] theorem lift_mk {α : Sort*} (f : PeriodPair → α)
    (hf : ∀ L L', L.Homothetic L' → f L = f L') (L : PeriodPair) :
    lift f hf (mk L) = f L := (rfl)

/-- Two period pairs determine the same homothety class if and only if they are homothetic. -/
theorem mk_eq_mk_iff {L L' : PeriodPair} : mk L = mk L' ↔ L.Homothetic L' := Quotient.eq

/-- Rescaling a period pair does not change its homothety class. -/
@[simp] theorem mk_smul (c : ℂˣ) (L : PeriodPair) : mk (c • L) = mk L :=
  mk_eq_mk_iff.mpr (PeriodPair.homothetic_smul_left c L)

/-- Period pairs with the same lattice determine the same homothety class. -/
theorem mk_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    mk L = mk L' :=
  mk_eq_mk_iff.mpr (.of_lattice_eq h)

/-- Every homothety class is represented by `ℤ τ + ℤ` for some `τ ∈ ℍ`. -/
theorem mk_periodPair_surjective : Function.Surjective fun τ : ℍ ↦ mk τ.periodPair := fun x ↦ by
  obtain ⟨L, rfl⟩ := mk_surjective x
  obtain ⟨c, τ, hL⟩ := L.exists_lattice_eq_smul_periodPair
  exact ⟨τ, (mk_smul c τ.periodPair).symm.trans (mk_eq_of_lattice_eq hL.symm)⟩

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The Möbius action of `SL(2, ℤ)` preserves the homothety class of `ℤ τ + ℤ`. -/
theorem mk_periodPair_smul (γ : SL(2, ℤ)) (τ : ℍ) : mk (γ • τ).periodPair = mk τ.periodPair :=
  mk_eq_mk_iff.mpr (UpperHalfPlane.homothetic_periodPair_iff.mpr ⟨γ⁻¹, inv_smul_smul γ τ⟩)

/-- Upper-half-plane points have the same lattice homothety class iff they lie in the same
`SL(2, ℤ)`-orbit. -/
theorem mk_periodPair_eq_mk_periodPair_iff {τ τ' : ℍ} :
    mk τ.periodPair = mk τ'.periodPair ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' :=
  mk_eq_mk_iff.trans UpperHalfPlane.homothetic_periodPair_iff

/-- The complex multiplier order (`Submodule.leftOrder`) of a homothety class of period lattices. -/
def leftOrder : PeriodPairHomothetyClass → Subalgebra ℤ ℂ :=
  lift (fun L ↦ L.lattice.leftOrder) fun _ _ h ↦ h.leftOrder_lattice_eq

/-- On the homothety class of `L`, `leftOrder` is the left order of `L.lattice`. -/
@[simp] theorem leftOrder_mk (L : PeriodPair) : (mk L).leftOrder = L.lattice.leftOrder :=
  lift_mk _ _ L

end PeriodPairHomothetyClass

end TauCeti
