/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import TauCeti.Data.Int.DivMod
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.QuadraticOrder.NormOne

/-!
# Complex embeddings of imaginary quadratic orders

For `D ≤ 0` with `D ≡ 0, 1 mod 4`, `QuadraticAlgebra.complexEmbedding` maps the half-integral
generator `(D + ω) / 2` of `ℚ(√D)` to `complexGenerator D = (D + √(-D) · i) / 2` and sends
`TauCeti.QuadraticOrder.toSubalgebra D` to the `ℤ`-subalgebra
`complexOrder D = ℤ[complexGenerator D] ⊆ ℂ` (degenerating to `ℤ` at `D = 0`). Because conjugation
fixes `complexOrder D` setwise, every ring homomorphism `ℚ(√D) →+* ℂ` maps `toSubalgebra D` onto
`complexOrder D` (`map_toSubalgebra_eq_complexOrder`). When `D < 0` with `D ≡ 0, 1 mod 4`,
`complexOrder D` is the imaginary quadratic order of discriminant `D` in `ℂ` with integral basis
`1, (D + √(-D) · i) / 2` (`equivComplexOrder`), and for all `D₁, D₂ ≤ 0` with `D₁, D₂ ≡ 0, 1 mod 4`
the subalgebra `complexOrder D ⊆ ℂ` uniquely determines `D` (`complexOrder_eq_iff`). For `f : ℕ`,
`complexOrder (f² D)` is `ℤ + ℤ · (f · complexGenerator D)` (of index `f` in `complexOrder D` when
`D < 0` and `f > 0`, and the image of `ℤ + f 𝓞 K` under any complex embedding of an imaginary
quadratic field `K` of discriminant `D` when `f > 0`;
see `map_toSubalgebra_intAddMulOrder_eq_complexOrder`).

## Main definitions

* `TauCeti.QuadraticOrder.complexGenerator`: `(D + √(-D) · i) / 2 ∈ ℂ`, totalized for all `D : ℤ`.
* `TauCeti.QuadraticOrder.complexOrder`: the `ℤ`-subalgebra `ℤ[complexGenerator D] ⊆ ℂ` for
  `D ≤ 0` with `D ≡ 0, 1 mod 4`.
* `TauCeti.QuadraticOrder.equivComplexOrder`: `toSubalgebra D ≃ₐ[ℤ] complexOrder D` for `D < 0`.

## Main results

* `TauCeti.QuadraticOrder.complexOrder_eq_bot_iff`, `TauCeti.QuadraticOrder.complexOrder_ne_bot`,
  `TauCeti.QuadraticOrder.complexOrder_eq_iff`: non-triviality and discriminant uniqueness of
  `complexOrder D`.
* `TauCeti.QuadraticOrder.units_complexOrder_eq_one_or_neg_one`,
  `TauCeti.QuadraticOrder.card_units_complexOrder`: for negative discriminant the only units
  are the two signs except at `-3` and `-4`, which have six and four units respectively.
* `TauCeti.QuadraticOrder.map_toSubalgebra_eq_complexOrder`,
  `TauCeti.QuadraticOrder.mem_complexOrder_sq_mul_iff`,
  `TauCeti.QuadraticOrder.complexOrder_sq_mul_eq_adjoin`,
  `TauCeti.QuadraticOrder.map_toSubalgebra_intAddMulOrder_eq_complexOrder`:
  span presentation `ℤ + ℤ · (f · complexGenerator D)` of `complexOrder (f² D)` and comparison with
  `ℤ + f 𝓞 K` for any imaginary quadratic field `K` and complex embedding `K →+* ℂ`.
* `TauCeti.QuadraticOrder.conj_complexGenerator`, `TauCeti.QuadraticOrder.conj_mem_complexOrder`:
  the conjugate of `complexGenerator D` is `D - complexGenerator D`, so `complexOrder D` is stable
  under complex conjugation.
* `RingHom.norm_le_one_of_mem_complexOrder`: a ring homomorphism from `ℂ` to
  an ultrametric seminormed ring with power-multiplicative norm maps `complexOrder D` into the
  closed unit ball.
  Adapted from Tau Ceti PR #53827 by ajirving, following
  `New.mem_normPairClosure_of_pow_eq` in `Lib.General.NumberTheory.PadicLimitsValuation` of
  https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7 and §10.
-/

public noncomputable section

open Complex QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- The complex expression `(D + √(-D) · i) / 2 ∈ ℂ`, totalized for all `D : ℤ`. When `D < 0` with
`D ≡ 0, 1 mod 4`, it is the half-integral generator of the embedded imaginary quadratic order of
discriminant `D`. -/
def complexGenerator (D : ℤ) : ℂ := ((D : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2

/-- Definitional expansion of `complexGenerator`. -/
theorem complexGenerator_def (D : ℤ) :
    complexGenerator D = ((D : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2 := (rfl)

/-- Real part of `complexGenerator D`. -/
@[simp] theorem re_complexGenerator (D : ℤ) : (complexGenerator D).re = (D : ℝ) / 2 := by
  simp [complexGenerator]

/-- Imaginary part of `complexGenerator D`. -/
@[simp] theorem im_complexGenerator (D : ℤ) : (complexGenerator D).im = √(-(D : ℝ)) / 2 := by
  simp [complexGenerator]

/-- The complex conjugate of `complexGenerator D` is `D - complexGenerator D`. -/
@[simp] theorem conj_complexGenerator (D : ℤ) :
    (starRingEnd ℂ) (complexGenerator D) = D - complexGenerator D := by
  simp only [complexGenerator_def, map_div₀, map_add, map_mul, map_intCast, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

/-- For `D < 0`, `complexGenerator D` lies strictly in the upper half-plane. -/
theorem im_complexGenerator_pos {D : ℤ} (hD0 : D < 0) : 0 < (complexGenerator D).im :=
  im_complexGenerator D ▸ half_pos (Real.sqrt_pos.mpr (neg_pos.mpr (Int.cast_lt_zero.mpr hD0)))

/-- `complexEmbedding` sends `generator D = (D + ω) / 2` to `complexGenerator D`. -/
@[simp] theorem complexEmbedding_generator {D : ℤ} (ha : (D : ℚ) ≤ 0) :
    complexEmbedding ha (generator D) = complexGenerator D := by
  rw [complexEmbedding_apply, generator_re, generator_im, complexGenerator_def]; push_cast; ring

/-- For `D ≤ 0` with `D ≡ 0, 1 mod 4`,
`(complexGenerator D)² = (D - D²) / 4 + D · complexGenerator D`. -/
theorem complexGenerator_mul_complexGenerator {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexGenerator D * complexGenerator D =
      (((D - D ^ 2) / 4 : ℤ) : ℂ) + D * complexGenerator D := by
  simpa only [map_mul, map_add, map_zsmul, map_one, map_intCast, complexEmbedding_generator,
    zsmul_eq_mul, mul_one] using congrArg
      (complexEmbedding (a := (D : ℚ)) (Int.cast_nonpos.mpr hD0)) (generator_mul_generator D hD)

/-- **The embedded quadratic `ℤ`-subalgebra `ℤ[complexGenerator D] ⊆ ℂ`** for `D ≤ 0` with
`D ≡ 0, 1 mod 4`: the image of `toSubalgebra D hD` under `QuadraticAlgebra.complexEmbedding`.
When `D < 0`, this is the imaginary quadratic order of discriminant `D` in `ℂ`; at `D = 0` it is
`ℤ` (`⊥`). -/
def complexOrder (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) : Subalgebra ℤ ℂ :=
  (toSubalgebra D hD).map ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ)

/-- Definitional expansion of `complexOrder`. -/
theorem complexOrder_def (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexOrder D hD0 hD =
      (toSubalgebra D hD).map ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ) :=
  (rfl)

/-- `complexOrder D` is finitely generated over `ℤ`. -/
instance instFiniteComplexOrder (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Module.Finite ℤ (complexOrder D hD0 hD) := by
  let f := (complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ
  exact Module.Finite.of_surjective (f.subalgebraMap (toSubalgebra D hD)).toLinearMap
    (f.subalgebraMap_surjective _)

/-- Elements of `complexOrder D` are precisely `m + k · complexGenerator D` for `m, k : ℤ`. -/
theorem mem_complexOrder_iff (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) {z : ℂ} :
    z ∈ complexOrder D hD0 hD ↔ ∃ m k : ℤ, z = m + k * complexGenerator D := by
  rw [complexOrder_def, Subalgebra.mem_map]
  refine ⟨?_, fun ⟨m, k, h⟩ ↦ ⟨m • 1 + k • generator D,
    (mem_toSubalgebra_iff D hD _).mpr ⟨m, k, rfl⟩, by simp [h, zsmul_eq_mul]⟩⟩
  rintro ⟨w, hw, rfl⟩
  obtain ⟨m, k, rfl⟩ := (mem_toSubalgebra_iff D hD w).mp hw
  exact ⟨m, k, by simp [zsmul_eq_mul]⟩

/-- The generator `complexGenerator D` belongs to `complexOrder D`. -/
@[simp] theorem complexGenerator_mem_complexOrder (D : ℤ) (hD0 : D ≤ 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) : complexGenerator D ∈ complexOrder D hD0 hD :=
  (mem_complexOrder_iff D hD0 hD).mpr ⟨0, 1, by simp⟩

/-- Complex conjugation preserves the embedded quadratic order `complexOrder D`. -/
theorem conj_mem_complexOrder {D : ℤ} {hD0 : D ≤ 0} {hD : D % 4 = 0 ∨ D % 4 = 1} {z : ℂ}
    (hz : z ∈ complexOrder D hD0 hD) :
    (starRingEnd ℂ) z ∈ complexOrder D hD0 hD := by
  obtain ⟨m, k, rfl⟩ := (mem_complexOrder_iff D hD0 hD).1 hz
  refine (mem_complexOrder_iff D hD0 hD).2 ⟨m + k * D, -k, ?_⟩
  rw [map_add, map_mul, map_intCast, map_intCast, conj_complexGenerator]
  push_cast
  ring

/-- `complexOrder D` is generated over `ℤ` by `complexGenerator D`. -/
theorem complexOrder_eq_adjoin (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexOrder D hD0 hD = Algebra.adjoin ℤ {complexGenerator D} := by
  rw [complexOrder_def, toSubalgebra_eq_adjoin, AlgHom.map_adjoin, Set.image_singleton,
    AlgHom.restrictScalars_apply, complexEmbedding_generator]

/-- Every ring homomorphism `QuadraticAlgebra ℚ (D : ℚ) 0 →+* ℂ` maps `toSubalgebra D hD` onto
`complexOrder D hD0 hD` (since conjugation fixes `complexOrder D hD0 hD` setwise). -/
theorem map_toSubalgebra_eq_complexOrder {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* ℂ) :
    (toSubalgebra D hD).map φ.toIntAlgHom = complexOrder D hD0 hD := by
  rw [toSubalgebra_eq_adjoin, AlgHom.map_adjoin, Set.image_singleton, complexOrder_eq_adjoin]
  rcases φ.toRatAlgHom.eq_or_eq_comp_starAlgEquiv
      (complexEmbedding (Int.cast_nonpos.mpr hD0)) with h | h
  · have hφ : φ (generator D) = complexGenerator D := by
      simpa using AlgHom.congr_fun h (generator D)
    rw [RingHom.toIntAlgHom_apply, hφ]
  · have hφ : φ (generator D) = (D : ℂ) - complexGenerator D := by
      have := AlgHom.congr_fun h (generator D)
      simp only [RingHom.toRatAlgHom_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        starAlgEquiv_apply, complexEmbedding_star, complexEmbedding_generator] at this
      rw [this, conj_complexGenerator]
    rw [RingHom.toIntAlgHom_apply, hφ]
    refine le_antisymm ?_ ?_ <;> rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    · exact sub_mem (Subalgebra.intCast_mem _ D) (Algebra.self_mem_adjoin_singleton ℤ _)
    · have hmem : (D : ℂ) - ((D : ℂ) - complexGenerator D) ∈
          Algebra.adjoin ℤ {(D : ℂ) - complexGenerator D} :=
        sub_mem (Subalgebra.intCast_mem _ D) (Algebra.self_mem_adjoin_singleton ℤ _)
      simpa using hmem

/-- As a `ℤ`-submodule of `ℂ`, `complexOrder D` is spanned by `1` and `complexGenerator D`. -/
theorem complexOrder_toSubmodule (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Subalgebra.toSubmodule (complexOrder D hD0 hD) =
      Submodule.span ℤ ({1, complexGenerator D} : Set ℂ) := by
  ext z
  rw [Subalgebra.mem_toSubmodule, mem_complexOrder_iff, Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m, k, h.symm⟩, fun ⟨m, k, h⟩ ↦ ⟨m, k, h.symm⟩⟩

/-- For `D < 0`, `complexOrder D` is strictly larger than `ℤ` (`⊥`). -/
theorem complexOrder_ne_bot {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexOrder D hD0.le hD ≠ ⊥ := fun hbot ↦ by
  obtain ⟨m, hm⟩ := Algebra.mem_bot.mp (hbot ▸ complexGenerator_mem_complexOrder D hD0.le hD)
  have him := congrArg Complex.im hm
  simp only [Algebra.algebraMap_eq_smul_one, zsmul_one, intCast_im] at him
  exact (im_complexGenerator_pos hD0).ne him

/-- `complexOrder D` equals `ℤ` (`⊥`) if and only if `D = 0`. -/
@[simp] theorem complexOrder_eq_bot_iff {D : ℤ} {hD0 : D ≤ 0} {hD : D % 4 = 0 ∨ D % 4 = 1} :
    complexOrder D hD0 hD = ⊥ ↔ D = 0 := by
  rcases hD0.lt_or_eq with hlt | rfl
  · exact ⟨fun h ↦ absurd h (complexOrder_ne_bot hlt hD), fun h ↦ absurd h hlt.ne⟩
  · simp [complexOrder_eq_adjoin, complexGenerator]

/-- For `D < 0`, an element of `ℚ(√D)` maps into `complexOrder D` under
`QuadraticAlgebra.complexEmbedding` if and only if it belongs to `toSubalgebra D hD`. -/
@[simp] theorem complexEmbedding_mem_complexOrder_iff {D : ℤ} {ha : (D : ℚ) ≤ 0} {hD_le : D ≤ 0}
    {hD : D % 4 = 0 ∨ D % 4 = 1} (hD0 : D < 0) {z : QuadraticAlgebra ℚ (D : ℚ) 0} :
    complexEmbedding ha z ∈ complexOrder D hD_le hD ↔ z ∈ toSubalgebra D hD := by
  rw [complexOrder_def, Subalgebra.mem_map]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ complexEmbedding_injective (by exact_mod_cast hD0) hwz ▸ hw,
    fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- For `D < 0`, the distinguished complex embedding restricts to a `ℤ`-algebra isomorphism
`toSubalgebra D hD ≃ₐ[ℤ] complexOrder D hD0.le hD`. -/
def equivComplexOrder (D : ℤ) (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    toSubalgebra D hD ≃ₐ[ℤ] complexOrder D hD0.le hD :=
  (toSubalgebra D hD).equivMapOfInjective
    ((complexEmbedding (by exact_mod_cast hD0.le)).restrictScalars ℤ)
    (complexEmbedding_injective (by exact_mod_cast hD0))

/-- Evaluation of `equivComplexOrder` agrees with `QuadraticAlgebra.complexEmbedding`. -/
@[simp] theorem coe_equivComplexOrder_apply (D : ℤ) (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (z : toSubalgebra D hD) :
    (equivComplexOrder D hD0 hD z : ℂ) =
      complexEmbedding (by exact_mod_cast hD0.le) (z : QuadraticAlgebra ℚ (D : ℚ) 0) :=
  Subalgebra.coe_equivMapOfInjective_apply _ _ _ _

/-- Applying `QuadraticAlgebra.complexEmbedding` after `(equivComplexOrder D hD0 hD).symm` recovers
the complex element. -/
@[simp] theorem complexEmbedding_equivComplexOrder_symm (D : ℤ) (hD0 : D < 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (z : complexOrder D hD0.le hD) :
    complexEmbedding (by exact_mod_cast hD0.le)
        ((equivComplexOrder D hD0 hD).symm z : QuadraticAlgebra ℚ (D : ℚ) 0) = z := by
  rw [← coe_equivComplexOrder_apply D hD0 hD, AlgEquiv.apply_symm_apply]

/-- Outside discriminants `-3` and `-4`, every unit of an imaginary quadratic order in `ℂ`
is a sign. -/
theorem units_complexOrder_eq_one_or_neg_one (D : ℤ) (hneg : D < 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h₃ : D ≠ -3) (h₄ : D ≠ -4)
    (u : (complexOrder D hneg.le hD)ˣ) : u = 1 ∨ u = -1 := by
  let e := Units.mapEquiv (equivComplexOrder D hneg hD).symm.toRingEquiv.toMulEquiv
  rcases units_eq_one_or_neg_one_of_neg D hD hneg h₃ h₄ (e u) with h | h
  · exact .inl (e.injective (h.trans (map_one e).symm))
  · exact .inr (e.injective (by rw [h]; apply Units.ext; simp [e]))

/-- The number of units of the complex order of negative discriminant `D`. -/
theorem card_units_complexOrder (D : ℤ) (hneg : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Nat.card (complexOrder D hneg.le hD)ˣ = if D = -3 then 6 else if D = -4 then 4 else 2 := by
  let e := Units.mapEquiv (equivComplexOrder D hneg hD).toRingEquiv.toMulEquiv
  rw [← Nat.card_congr e.toEquiv]
  exact card_units_of_neg D hD hneg

/-- **Discriminant uniqueness for embedded imaginary quadratic orders**: for `D₁, D₂ ≤ 0` with
`D₁, D₂ ≡ 0, 1 mod 4`, `complexOrder D₁ = complexOrder D₂` in `ℂ` if and only if `D₁ = D₂`. -/
@[simp] theorem complexOrder_eq_iff {D₁ D₂ : ℤ} {hD₁0 : D₁ ≤ 0} {hD₁ : D₁ % 4 = 0 ∨ D₁ % 4 = 1}
    {hD₂0 : D₂ ≤ 0} {hD₂ : D₂ % 4 = 0 ∨ D₂ % 4 = 1} :
    complexOrder D₁ hD₁0 hD₁ = complexOrder D₂ hD₂0 hD₂ ↔ D₁ = D₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases hD₁0.lt_or_eq with h₁ | rfl
  · rcases hD₂0.lt_or_eq with h₂ | rfl
    · let e : toSubalgebra D₁ hD₁ ≃ₐ[ℤ] toSubalgebra D₂ hD₂ :=
        (equivComplexOrder D₁ h₁ hD₁).trans
          ((Subalgebra.equivOfEq _ _ heq).trans (equivComplexOrder D₂ h₂ hD₂).symm)
      calc D₁ = Algebra.discr ℤ (basis D₁ hD₁) := (discr_basis D₁ hD₁).symm
        _ = Algebra.discr ℤ ((basis D₁ hD₁).map e.toLinearEquiv) := by
          simpa only [Module.Basis.coe_map, AlgEquiv.coe_toLinearEquiv] using
            Algebra.discr_eq_discr_of_algEquiv (basis D₁ hD₁) e
        _ = Algebra.discr ℤ (basis D₂ hD₂) :=
          Algebra.discr_eq_discr (toSubalgebra D₂ hD₂) _ (basis D₂ hD₂)
        _ = D₂ := discr_basis D₂ hD₂
    · exact absurd (heq.trans (complexOrder_eq_bot_iff.mpr rfl)) (complexOrder_ne_bot h₁ hD₁)
  · exact (complexOrder_eq_bot_iff.mp (heq.symm.trans (complexOrder_eq_bot_iff.mpr rfl))).symm

/-- `complexGenerator (f² D)` differs from `f · complexGenerator D` by `((f² - f) D) / 2`. -/
theorem complexGenerator_sq_mul (D : ℤ) (f : ℕ) :
    complexGenerator ((f : ℤ) ^ 2 * D) =
      (((((f : ℤ) ^ 2 - f) * D) / 2 : ℤ) : ℂ) + (f : ℂ) * complexGenerator D := by
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ((f : ℤ) ^ 2 - f) * D := by
    have hfac : (f : ℤ) ^ 2 - f = f * (f - 1) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (Int.even_mul_pred_self f)) D
  have hsqrt : √(-((((f : ℤ) ^ 2 * D : ℤ) : ℝ))) = (f : ℝ) * √(-(D : ℝ)) := by
    have harg : -((((f : ℤ) ^ 2 * D : ℤ) : ℝ)) = (f : ℝ) ^ 2 * -(D : ℝ) := by push_cast; ring
    rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg f)]
  rw [hq, Int.mul_ediv_cancel_left _ two_ne_zero, complexGenerator_def, complexGenerator_def, hsqrt]
  have hqC : (((f : ℤ) ^ 2 - f) * D : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
  push_cast at hqC ⊢; linear_combination hqC / 2

/-- **Span presentation of `complexOrder (f² D)`**: for `D ≤ 0` with `D ≡ 0, 1 mod 4` and any
`f : ℕ`, the elements of `complexOrder (f² D)` are precisely `m + k · (f · complexGenerator D)` for
`m, k ∈ ℤ` (the suborder of index `f` in `complexOrder D` when `D < 0` and `f > 0`, and the complex
image of the order `ℤ + f 𝓞 K` of conductor `f` when `D` is a negative fundamental discriminant and
`f > 0`). -/
theorem mem_complexOrder_sq_mul_iff {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ)
    {z : ℂ} :
    z ∈ complexOrder ((f : ℤ) ^ 2 * D) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0)
        (Int.sq_mul_emod_four_eq_zero_or_one hD f) ↔
      ∃ m k : ℤ, z = m + k * ((f : ℂ) * complexGenerator D) := by
  rw [mem_complexOrder_iff, complexGenerator_sq_mul D f]
  set q : ℤ := (((f : ℤ) ^ 2 - f) * D) / 2
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m + k * q, k, by rw [h]; push_cast; ring⟩,
    fun ⟨m, k, h⟩ ↦ ⟨m - k * q, k, by rw [h]; push_cast; ring⟩⟩

/-- For `D ≤ 0` with `D ≡ 0, 1 mod 4` and any `f : ℕ`, `complexOrder (f² D)` is generated as a
`ℤ`-algebra by `f · complexGenerator D`. -/
theorem complexOrder_sq_mul_eq_adjoin {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ) :
    complexOrder ((f : ℤ) ^ 2 * D) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0)
        (Int.sq_mul_emod_four_eq_zero_or_one hD f) =
      Algebra.adjoin ℤ {(f : ℂ) * complexGenerator D} := by
  refine le_antisymm ?_ ?_
  · rw [complexOrder_eq_adjoin, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
      complexGenerator_sq_mul D f]
    exact add_mem (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin rfl)
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_complexOrder_sq_mul_iff hD0 hD f]
    exact ⟨0, 1, by simp⟩

/-- **Inclusion of embedded quadratic orders**: `complexOrder D₁ ⊆ complexOrder D₂` exactly when
`D₁ = f² D₂` for some `f : ℕ`. -/
theorem complexOrder_le_iff {D₁ D₂ : ℤ} {hD₁0 : D₁ ≤ 0} {hD₁ : D₁ % 4 = 0 ∨ D₁ % 4 = 1}
    {hD₂0 : D₂ ≤ 0} {hD₂ : D₂ % 4 = 0 ∨ D₂ % 4 = 1} :
    complexOrder D₁ hD₁0 hD₁ ≤ complexOrder D₂ hD₂0 hD₂ ↔ ∃ f : ℕ, D₁ = (f : ℤ) ^ 2 * D₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  -- Comparing imaginary parts in `complexGenerator D₁ = m + k · complexGenerator D₂` gives
  -- `√(-D₁) = k √(-D₂)`.
  · obtain ⟨m, k, hmk⟩ := (mem_complexOrder_iff D₂ hD₂0 hD₂).mp
      (h (complexGenerator_mem_complexOrder D₁ hD₁0 hD₁))
    have him := congrArg Complex.im hmk
    simp only [im_complexGenerator, add_im, intCast_im, mul_im, intCast_re, zero_mul,
      add_zero, zero_add] at him
    have hsq := congrArg (· ^ 2) him
    simp only [div_pow, mul_pow, Real.sq_sqrt (neg_nonneg.mpr (Int.cast_nonpos.mpr hD₁0)),
      Real.sq_sqrt (neg_nonneg.mpr (Int.cast_nonpos.mpr hD₂0))] at hsq
    refine ⟨k.natAbs, ?_⟩
    rw [Int.natCast_natAbs, sq_abs]
    exact_mod_cast (by linarith : (D₁ : ℝ) = (k : ℝ) ^ 2 * D₂)
  -- Conversely, `complexOrder (f² D₂)` is generated by `f · complexGenerator D₂`.
  · rintro ⟨f, rfl⟩
    rw [complexOrder_sq_mul_eq_adjoin hD₂0 hD₂ f]
    exact Algebra.adjoin_singleton_le
      (mul_mem (Subalgebra.natCast_mem _ f) (complexGenerator_mem_complexOrder D₂ hD₂0 hD₂))

/-- **The order `ℤ + f 𝓞 K` embeds onto `complexOrder (f² · discr K)`**: for any imaginary quadratic
number field `K` (`finrank ℚ K = 2`, `discr K ≤ 0`), any positive conductor `f`, and any complex
embedding `φ : K →+* ℂ`, the image of `intAddMulOrder K f` under `φ` is
`complexOrder (f² · discr K)`. -/
theorem map_toSubalgebra_intAddMulOrder_eq_complexOrder {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD0 : NumberField.discr K ≤ 0) (f : ℕ) [NeZero f]
    (φ : K →+* ℂ) :
    ((GlobalNumberFields.intAddMulOrder K f).toSubalgebra).map φ.toIntAlgHom =
      complexOrder ((f : ℤ) ^ 2 * NumberField.discr K)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0)
        (Int.sq_mul_emod_four_eq_zero_or_one
          (NumberField.discr_emod_four_eq_zero_or_one K) f) := by
  set D := (f : ℤ) ^ 2 * NumberField.discr K
  have hDlt : D < 0 := mul_neg_of_pos_of_neg
    (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos f)))
    (lt_of_le_of_ne hD0 (NumberField.discr_ne_zero K))
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  have hD4 := Int.sq_mul_emod_four_eq_zero_or_one
    (NumberField.discr_emod_four_eq_zero_or_one K) f
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨δ, hδ⟩ := NumberField.QuadraticField.exists_sq_eq_discr K
  have hfδ : ((f : K) * δ) ^ 2 = (D : K) := by rw [mul_pow, hδ]; push_cast [D]; ring
  rw [← numberFieldOrderOfSqrt_eq_intAddMulOrder hK hD4 rfl ((f : K) * δ) hfδ,
    numberFieldOrderOfSqrt_toSubalgebra, Subalgebra.map_map]
  have hcomp :
      φ.toIntAlgHom.comp ((algEquivOfSqrt D ((f : K) * δ) hfδ hK).toAlgHom.restrictScalars ℤ) =
        (φ.comp (algEquivOfSqrt D ((f : K) * δ) hfδ hK).toRingHom).toIntAlgHom := by
    ext x; rfl
  rw [hcomp]
  exact map_toSubalgebra_eq_complexOrder _ hD4 _

/-- **The ring of integers embeds into `complexOrder (discr K)`**: for an imaginary quadratic
number field `K` and any complex embedding `φ : K →+* ℂ`, the image of an algebraic integer
`x : 𝓞 K` lies in the embedded maximal order `complexOrder (discr K)`. -/
theorem apply_coe_mem_complexOrder {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD0 : NumberField.discr K ≤ 0) (φ : K →+* ℂ)
    (x : NumberField.RingOfIntegers K) :
    φ x ∈ complexOrder (NumberField.discr K) hD0
      (NumberField.discr_emod_four_eq_zero_or_one K) := by
  have hx : φ x ∈ ((GlobalNumberFields.intAddMulOrder K 1).toSubalgebra).map φ.toIntAlgHom :=
    ⟨x, by
      simp only [GlobalNumberFields.NumberFieldOrder.intAddMulOrder_one,
        GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra, Subalgebra.coe_toSubsemiring,
        SetLike.mem_coe]
      exact x.isIntegral_coe, rfl⟩
  rw [map_toSubalgebra_intAddMulOrder_eq_complexOrder hK hD0] at hx
  convert hx using 2
  simp

/-- **Integrality bound for `complexOrder D`.** A ring homomorphism from `ℂ` to an ultrametric
seminormed ring with power-multiplicative norm maps every element of `complexOrder D` into the
closed unit ball, since it is integral over `ℤ`. -/
theorem _root_.RingHom.norm_le_one_of_mem_complexOrder {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] {D : ℤ} {hD0 : D ≤ 0} {hD : D % 4 = 0 ∨ D % 4 = 1} (ι : ℂ →+* R)
    (hR : IsPowMul (‖·‖ : R → ℝ)) {α : ℂ} (hα : α ∈ complexOrder D hD0 hD) : ‖ι α‖ ≤ 1 :=
  IsUltrametricDist.norm_le_one_of_isIntegral hR
    (((Algebra.IsIntegral.isIntegral (⟨α, hα⟩ : complexOrder D hD0 hD)).map
      (complexOrder D hD0 hD).val).map ι.toIntAlgHom)

end TauCeti.QuadraticOrder
