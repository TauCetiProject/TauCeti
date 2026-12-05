/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# The dominant diagonal torus submonoid for a valuation

Given a valuation `v : Valuation R Γ₀` and a preordered index type `m`, the dominant diagonal
torus `TauCeti.dominantTorus m v` is the submonoid of `m → Rˣ` consisting of diagonal tuples `t`
whose entry valuations are monotone (`i ≤ j → v (t i) ≤ v (t j)`). This submonoid `T⁺` is the
domain of the multiplicative `U_t` operator homomorphism on pro-`p` Iwahori invariants.

* `TauCeti.dominantTorus`: the submonoid `{t : m → Rˣ | Monotone fun i ↦ v (t i : R)}`.
* `TauCeti.mem_dominantTorus_iff`: membership characterization.
* `TauCeti.comp_swap_mem_dominantTorus_of_valuation_eq`: invariance under swapping equal-valuation
  entries.
* `Valuation.IsEquiv.map_mem_dominantTorus_iff` and
  `Valuation.IsEquiv.strictMono_valuation_comp_map_iff`: invariance of `dominantTorus` and
  strict monotonicity of valuations under equivalent valuations.

## References

* W. Casselman, *Introduction to admissible representations of p-adic groups: `GL_n`*, notes.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` (`New.dominantTorus`).
-/

public section

namespace TauCeti

section

variable (m : Type*) [Preorder m] {R Γ₀ : Type*} [Ring R]
  [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The submonoid of diagonal tuples `t : m → Rˣ` whose valuations are monotone in the index:
`i ≤ j → v (t i : R) ≤ v (t j : R)`. -/
def dominantTorus : Submonoid (m → Rˣ) where
  carrier := {t | Monotone fun i ↦ v (t i : R)}
  one_mem' _ _ _ := le_rfl
  mul_mem' ht ht' _ _ hij := by
    simpa [map_mul] using mul_le_mul' (ht hij) (ht' hij)

@[simp]
theorem mem_dominantTorus_iff {t : m → Rˣ} :
    t ∈ dominantTorus m v ↔ Monotone fun i ↦ v (t i : R) :=
  Iff.rfl

end

/-- Swapping two equal-valuation entries preserves membership in `dominantTorus m v`. -/
theorem comp_swap_mem_dominantTorus_of_valuation_eq {m R Γ₀ : Type*} [Preorder m] [DecidableEq m]
    [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation R Γ₀} {t : m → Rˣ}
    (ht : t ∈ dominantTorus m v) {i j : m} (hv : v (t i : R) = v (t j : R)) :
    t ∘ Equiv.swap i j ∈ dominantTorus m v := by
  have hval (a : m) : v (t (Equiv.swap i j a) : R) = v (t a : R) := by
    rcases eq_or_ne a i with rfl | hai
    · simp [hv]
    · rcases eq_or_ne a j with rfl | haj
      · simp [hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
  rw [mem_dominantTorus_iff] at ht ⊢
  exact fun a b hab ↦ by simpa [Function.comp_apply, hval] using ht hab

end TauCeti

namespace Valuation.IsEquiv

variable {R S Γ₀ Γ₀' m : Type*} [Ring R] [Ring S]
  [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₀'] [Preorder m]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀'} {ι : R →+* S}

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `t : m → Rˣ` maps into
`TauCeti.dominantTorus m w` iff `t ∈ TauCeti.dominantTorus m v`. -/
theorem map_mem_dominantTorus_iff (hι : (w.comap ι).IsEquiv v) {t : m → Rˣ} :
    (fun i ↦ Units.map ι.toMonoidHom (t i)) ∈ TauCeti.dominantTorus m w ↔
      t ∈ TauCeti.dominantTorus m v := by
  simp only [TauCeti.mem_dominantTorus_iff, Monotone]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Valuation.comap_apply] using hι (t i : R) (t j : R)

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `i ↦ w (ι (t i))` is strictly increasing
iff `i ↦ v (t i)` is strictly increasing. -/
theorem strictMono_valuation_comp_map_iff (hι : (w.comap ι).IsEquiv v) {t : m → R} :
    (StrictMono fun i ↦ w (ι (t i))) ↔ StrictMono fun i ↦ v (t i) := by
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simpa only [Valuation.comap_apply] using hι.lt_iff_lt (x := t i) (y := t j)

end Valuation.IsEquiv
