/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Regular.SMul

import Mathlib.Algebra.GroupWithZero.Regular
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Divisibility.PowCancel

/-!
# Left-multiplication centralizer of an endomorphism family

For an algebra `B` over a commutative semiring `R` and a family `ℱ : Set (Module.End R B)`,
`Subalgebra.lmulCentralizer R ℱ` is the subalgebra of `y : B` whose left multiplication commutes
with every `G ∈ ℱ` (`G (y * x) = y * G x`).

## Main definitions

* `Subalgebra.lmulCentralizer R ℱ`: the `R`-subalgebra of `B` whose left multiplications
  centralize `ℱ`.
* `Subalgebra.lmulCentralizerEnd`: an endomorphism `G ∈ ℱ` upgraded to a
  `(Subalgebra.lmulCentralizer R ℱ)`-linear endomorphism of `B`.

## Main results

* `Subalgebra.mem_lmulCentralizer_iff`, `Subalgebra.lmulCentralizer_anti`: characterization and
  antitonicity in `ℱ`.
* `Subalgebra.apply_eq_mul_apply_one_of_mem_lmulCentralizer`,
  `Subalgebra.apply_eq_self_of_mem_lmulCentralizer`: `G ∈ ℱ` acts on `lmulCentralizer R ℱ` by
  right multiplication by `G 1`, fixing it when `G 1 = 1`.
* `Subalgebra.mem_lmulCentralizer_of_isLeftRegular_mul`, `Subalgebra.inv_mem_lmulCentralizer`,
  `Subalgebra.isUnit_lmulCentralizer_iff`: closure under left cancellation of left-regular elements
  and under inverses of units of `B`.
* `Subalgebra.mem_lmulCentralizer_of_forall_smul_mem`,
  `Subalgebra.map_mem_lmulCentralizer_of_mapsTo_eq_zero`: regular-multiple and density criteria for
  membership in `lmulCentralizer R ℱ`.
* `Subalgebra.exists_pow_mul_eq_pow_mul_mem_lmulCentralizer_iff`: characterizes
  `E ^ h * a = τ ^ m * y` (`y ∈ lmulCentralizer S ℱ`) as `a = τ ^ m * s` (`s ∈ S`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.bicommutant`,
`New.Lift.Chart.mem_bicommutant_iff`, `New.Lift.Chart.extendToBPlus_mul`,
`New.Lift.Chart.mem_bicommutant_of_mul`, `New.Lift.Chart.exists_bicommutant_mul_eq_one`,
`New.Lift.Chart.extendedCoord_oneIndex_eq_self`,
`New.Lift.Chart.smul_extendToBPlus_mem_bicommutant`), and
`src/Lib/PadicHodge/RadiusLemma.lean` (`New.Lift.Chart.tau_pow_dvd_of_dvd_E_pow_mul`),
generalized to arbitrary algebras and endomorphism families.
-/

public section

namespace Subalgebra

section Semiring

variable (R : Type*) {B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  {ℱ : Set (Module.End R B)}

/-- The `R`-subalgebra of `B` consisting of elements whose left multiplication commutes with every
`R`-linear endomorphism in `ℱ`. -/
def lmulCentralizer (ℱ : Set (Module.End R B)) : Subalgebra R B :=
  (centralizer R ℱ).comap (Algebra.lmul R B)

/-- The left-multiplication centralizer is the preimage of the endomorphism centralizer. -/
theorem lmulCentralizer_def (ℱ : Set (Module.End R B)) :
    lmulCentralizer R ℱ = (centralizer R ℱ).comap (Algebra.lmul R B) :=
  (rfl)

/-- An element `y : B` lies in `lmulCentralizer R ℱ` if and only if `G (y * x) = y * G x` for
every `G ∈ ℱ` and `x : B`. -/
theorem mem_lmulCentralizer_iff {y : B} :
    y ∈ lmulCentralizer R ℱ ↔ ∀ G ∈ ℱ, ∀ x : B, G (y * x) = y * G x := by
  simp only [lmulCentralizer, mem_comap, mem_centralizer_iff, LinearMap.ext_iff,
    mul_apply_eq_comp, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']

/-- Larger families of endomorphisms have smaller left-multiplication centralizers. -/
theorem lmulCentralizer_anti : Antitone (lmulCentralizer R (B := B)) :=
  fun _ _ h _ hy ↦ centralizer_le R _ _ h hy

/-- Every `G ∈ ℱ` acts on `lmulCentralizer R ℱ` by right multiplication by `G 1`. -/
theorem apply_eq_mul_apply_one_of_mem_lmulCentralizer {y : B} (hy : y ∈ lmulCentralizer R ℱ)
    {G : Module.End R B} (hG : G ∈ ℱ) : G y = y * G 1 := by
  simpa only [mul_one] using (mem_lmulCentralizer_iff R).mp hy G hG 1

/-- Every `G ∈ ℱ` fixing `1` fixes `lmulCentralizer R ℱ` pointwise. -/
theorem apply_eq_self_of_mem_lmulCentralizer {y : B} (hy : y ∈ lmulCentralizer R ℱ)
    {G : Module.End R B} (hG : G ∈ ℱ) (hG1 : G 1 = 1) : G y = y := by
  rw [apply_eq_mul_apply_one_of_mem_lmulCentralizer R hy hG, hG1, mul_one]

/-- An endomorphism `G ∈ ℱ` upgraded to a `(lmulCentralizer R ℱ)`-linear endomorphism of `B`. -/
def lmulCentralizerEnd {G : Module.End R B} (hG : G ∈ ℱ) :
    Module.End (lmulCentralizer R ℱ) B where
  toFun := G
  map_add' := G.map_add
  map_smul' y x := (mem_lmulCentralizer_iff R).mp y.property G hG x

/-- Evaluating `lmulCentralizerEnd R hG` agrees with `G`. -/
@[simp]
theorem lmulCentralizerEnd_apply {G : Module.End R B} (hG : G ∈ ℱ) (x : B) :
    lmulCentralizerEnd R hG x = G x :=
  (rfl)

/-- If `v ∈ lmulCentralizer R ℱ` is left-regular and `v * u ∈ lmulCentralizer R ℱ`, then
`u ∈ lmulCentralizer R ℱ`. -/
theorem mem_lmulCentralizer_of_isLeftRegular_mul {u v : B} (hv : v ∈ lmulCentralizer R ℱ)
    (hv_reg : IsLeftRegular v) (hvu : v * u ∈ lmulCentralizer R ℱ) :
    u ∈ lmulCentralizer R ℱ := by
  rw [mem_lmulCentralizer_iff] at hv hvu ⊢
  intro G hG x
  refine hv_reg ?_
  dsimp only
  rw [← hv G hG (u * x), ← mul_assoc, hvu G hG x, mul_assoc]

/-- If a unit `u : Bˣ` lies in `lmulCentralizer R ℱ`, then so does its inverse `u⁻¹`. -/
theorem inv_mem_lmulCentralizer {u : Bˣ} (hu : (u : B) ∈ lmulCentralizer R ℱ) :
    (↑u⁻¹ : B) ∈ lmulCentralizer R ℱ :=
  mem_lmulCentralizer_of_isLeftRegular_mul R hu u.isUnit.isRegular.left
    (by simpa only [Units.mul_inv] using one_mem (lmulCentralizer R ℱ))

/-- An element of `lmulCentralizer R ℱ` is a unit of `lmulCentralizer R ℱ` if and only if it is a
unit of `B`. -/
theorem isUnit_lmulCentralizer_iff {y : lmulCentralizer R ℱ} : IsUnit y ↔ IsUnit (y : B) := by
  refine ⟨IsUnit.map (lmulCentralizer R ℱ).val, fun ⟨u, hu⟩ ↦ ?_⟩
  refine ⟨⟨y, ⟨↑u⁻¹, inv_mem_lmulCentralizer R (hu ▸ y.property)⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, ← hu] using u.mul_inv
  · simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, ← hu] using u.inv_mul

/-- If every `x : B` has an `R`-regular scalar multiple in `A`, then `y ∈ lmulCentralizer R ℱ`
follows from checking `G (y * w) = y * G w` for all `G ∈ ℱ` and `w ∈ A`. -/
theorem mem_lmulCentralizer_of_forall_smul_mem {A : Set B}
    (hA : ∀ x : B, ∃ r : R, IsSMulRegular B r ∧ r • x ∈ A) {y : B}
    (hy : ∀ G ∈ ℱ, ∀ w ∈ A, G (y * w) = y * G w) : y ∈ lmulCentralizer R ℱ := by
  rw [mem_lmulCentralizer_iff]
  intro G hG x
  obtain ⟨r, hr, hrx⟩ := hA x
  refine hr ?_
  dsimp only
  rw [← G.map_smul, ← mul_smul_comm, hy G hG _ hrx, G.map_smul, mul_smul_comm]

end Semiring

/-- In a commutative algebra, left multiplications centralizing a family also centralize
any additional set of left multiplications. -/
theorem map_lmulCentralizer_le_centralizer_union {R B : Type*} [CommSemiring R]
    [CommSemiring B] [Algebra R B] {ℱ s : Set (Module.End R B)}
    (hs : s ⊆ Set.range (Algebra.lmul R B)) :
    (lmulCentralizer R ℱ).map (Algebra.lmul R B) ≤ centralizer R (s ∪ ℱ) := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hf
  rw [lmulCentralizer_def, mem_comap, mem_centralizer_iff] at hp
  rw [mem_centralizer_iff]
  intro G hG
  rcases hG with hG | hG
  · exact (mem_centralizer_iff R).mp (apply_mem_centralizer_range R (Algebra.lmul R B) p) G (hs hG)
  · exact hp G hG

section Ring

variable (R : Type*) {B S : Type*} [CommSemiring R] [Ring B] [Algebra R B]
  [SetLike S B] [MulMemClass S B] [AddSubgroupClass S B]

/-- Density criterion for `lmulCentralizer R ℱ`: let `A` be a subset of `B` closed under
multiplication and subtraction such that every element of `B` has an `R`-regular scalar multiple in
`A`, and let `ℱ` consist of `A`-preserving endomorphisms. If an `A`-preserving additive map
`T : B →+ B` sends a subset `A₀` into `lmulCentralizer R ℱ` and every `A`-preserving additive map
vanishing on `A₀` vanishes everywhere, then `T` takes all its values in `lmulCentralizer R ℱ`. -/
theorem map_mem_lmulCentralizer_of_mapsTo_eq_zero {ℱ : Set (Module.End R B)} {A : S}
    (hA : ∀ x : B, ∃ r : R, IsSMulRegular B r ∧ r • x ∈ A)
    (hℱ : ∀ G ∈ ℱ, Set.MapsTo G (A : Set B) (A : Set B))
    {T : B →+ B} (hT : Set.MapsTo T (A : Set B) (A : Set B))
    {A₀ : Set B} (hT₀ : ∀ a ∈ A₀, T a ∈ lmulCentralizer R ℱ)
    (hdense : ∀ H : B →+ B, Set.MapsTo H (A : Set B) (A : Set B) →
      (∀ a ∈ A₀, H a = 0) → ∀ y : B, H y = 0) (y : B) :
    T y ∈ lmulCentralizer R ℱ := by
  refine mem_lmulCentralizer_of_forall_smul_mem R (A := (A : Set B)) hA fun G hG w hw ↦ ?_
  let H : B →+ B :=
    { toFun z := G (T z * w) - T z * G w
      map_zero' := by simp
      map_add' z₁ z₂ := by simp [add_mul, map_add, sub_add_sub_comm] }
  have hH_maps : Set.MapsTo H (A : Set B) (A : Set B) := fun z hz ↦
    sub_mem (hℱ G hG (mul_mem (hT hz) hw)) (mul_mem (hT hz) (hℱ G hG hw))
  have hH_zero : ∀ a ∈ A₀, H a = 0 := fun a ha ↦
    sub_eq_zero.mpr ((mem_lmulCentralizer_iff R).mp (hT₀ a ha) G hG w)
  exact sub_eq_zero.mp (hdense H hH_maps hH_zero y)

end Ring

/-- Factorization criterion for `lmulCentralizer S ℱ` in a scalar tower `S → R → B` with `R → B`
injective (`hinj`), `E ∈ S` and `τ ∈ R` left-regular in `B` (`hE`, `hτ`), single-step divisibility
descent `τ ∣ E ^ h * x` in `B` implies `τ ∣ x` in `R` (`hdvd_step`), and an endomorphism `P ∈ ℱ`
(`hP`) fixing `1` (`hP1`) that sends `R` into `S` via `r : R → S` (`hPr`): there exist `h : ℕ` and
`y ∈ lmulCentralizer S ℱ` with `E ^ h * a = τ ^ m * y` in `B` if and only if `a = τ ^ m * s` in `R`
for some `s : S`. -/
theorem exists_pow_mul_eq_pow_mul_mem_lmulCentralizer_iff
    {S R B : Type*} [CommSemiring S] [CommSemiring R] [CommSemiring B]
    [Algebra S R] [Algebra S B] [Algebra R B] [IsScalarTower S R B]
    {ℱ : Set (Module.End S B)} (hinj : Function.Injective (algebraMap R B))
    {E : S} (hE : IsLeftRegular (algebraMap S B E))
    {τ : R} (hτ : IsLeftRegular (algebraMap R B τ))
    (hdvd_step : ∀ {h : ℕ} {x : R},
      algebraMap R B τ ∣ algebraMap R B (algebraMap S R E ^ h * x) → τ ∣ x)
    {P : Module.End S B} (hP : P ∈ ℱ) (hP1 : P 1 = 1)
    {r : R → S} (hPr : ∀ x : R, P (algebraMap R B x) = algebraMap S B (r x))
    {m : ℕ} {a : R} :
    (∃ (h : ℕ) (y : B), y ∈ lmulCentralizer S ℱ ∧
      algebraMap S B E ^ h * algebraMap R B a = algebraMap R B τ ^ m * y) ↔
      ∃ s : S, a = τ ^ m * algebraMap S R s := by
  constructor
  · rintro ⟨h, y, hy, hEq⟩
    have hτ_dvd : algebraMap R B (τ ^ m) ∣ algebraMap R B (algebraMap S R E ^ h * a) :=
      ⟨y, by simpa only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply S R B] using hEq⟩
    obtain ⟨b, rfl⟩ := (algebraMap R B).toMonoidHom.pow_dvd_of_map_dvd_pow_mul hτ
      hdvd_step hτ_dvd
    have hy_eq : algebraMap S B E ^ h * algebraMap R B b = y :=
      (hτ.pow m) <| by dsimp only; rw [← hEq, map_mul, map_pow, mul_left_comm]
    have hPy : algebraMap S B E ^ h * algebraMap S B (r b) =
        algebraMap S B E ^ h * algebraMap R B b := by
      calc algebraMap S B E ^ h * algebraMap S B (r b)
          = algebraMap S B (E ^ h) * P (algebraMap R B b) := by rw [map_pow, hPr]
        _ = P ((E ^ h) • algebraMap R B b) := by rw [← Algebra.smul_def, P.map_smul]
        _ = P y := by rw [Algebra.smul_def, map_pow, hy_eq]
        _ = algebraMap S B E ^ h * algebraMap R B b := by
            rw [apply_eq_self_of_mem_lmulCentralizer S hy hP hP1, hy_eq]
    have hb : algebraMap R B (algebraMap S R (r b)) = algebraMap R B b := by
      rw [← IsScalarTower.algebraMap_apply S R B]; exact (hE.pow h) hPy
    exact ⟨r b, by rw [hinj hb]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨0, algebraMap S B s, algebraMap_mem (lmulCentralizer S ℱ) s, ?_⟩
    simp only [pow_zero, one_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply S R B]

end Subalgebra
