/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Saturation of a submodule by a submonoid

For a commutative semiring `R`, an `R`-module `X`, a submodule `P : Submodule R X`, and a
submonoid `M : Submonoid R`, the saturation `P.saturation M` consists of all `x : X` such that
`r • x ∈ P` for some `r ∈ M`.

## Main definitions

* `Submodule.saturation`: the submodule `{x : X | ∃ r ∈ M, r • x ∈ P}`.

## Main results

* `Submodule.mem_saturation_iff`: `x ∈ P.saturation M ↔ ∃ r ∈ M, r • x ∈ P`.
* `Submodule.le_saturation`: `P ≤ P.saturation M`.
* `Submodule.saturation_le`, `Submodule.saturation_eq_self_iff`: universal property characterizing
  `P.saturation M` as the least `M`-saturated submodule containing `P`.
* `Submodule.saturation_mono`, `Submodule.saturation_mono_right`: monotonicity in `P` and in `M`.
* `Submodule.saturation_saturation`: idempotence `(P.saturation M).saturation M = P.saturation M`.
* `Submodule.saturation_bot_submonoid`, `Submodule.top_saturation`, `Submodule.bot_saturation`,
  `Submodule.comap_saturation`: interaction with `⊥`, `⊤`, `torsion'`, and `Submodule.comap`.
* `Submodule.mem_saturation_of_smul_mem`: if `r ∣ s` with `s ∈ M` and `r • x ∈ P.saturation M`,
  then `x ∈ P.saturation M`.
* `Submodule.saturation_induction`: induction principle for saturation by a submonoid `closure s`.
* `Submodule.saturation_eq_comap_torsion'`: over a commutative ring and additive commutative group,
  `P.saturation M = (torsion' R (X ⧸ P) M).comap P.mkQ`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Kisin/Modules.lean`
(`saturateBy`, `mem_saturateBy_of_mem`, `mem_saturateBy_of_smul`, `saturateBy_induction`).
-/

public section

namespace Submodule

section CommSemiring

variable {R X : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]

/-- The saturation of a submodule `P` of `X` by a submonoid `M : Submonoid R`: the submodule of
elements `x : X` such that `r • x ∈ P` for some `r ∈ M`. -/
def saturation (P : Submodule R X) (M : Submonoid R) : Submodule R X where
  carrier := {x : X | ∃ r ∈ M, r • x ∈ P}
  zero_mem' := ⟨1, M.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨r, hr, hrx⟩ ⟨s, hs, hsy⟩
    refine ⟨r * s, M.mul_mem hr hs, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm r s x]
    exact P.add_mem (P.smul_mem s hrx) (P.smul_mem r hsy)
  smul_mem' := by
    rintro c x ⟨r, hr, hrx⟩
    exact ⟨r, hr, by rw [smul_comm]; exact P.smul_mem c hrx⟩

@[simp]
theorem mem_saturation_iff {P : Submodule R X} {M : Submonoid R} {x : X} :
    x ∈ P.saturation M ↔ ∃ r ∈ M, r • x ∈ P := by
  rfl

theorem le_saturation (P : Submodule R X) (M : Submonoid R) : P ≤ P.saturation M :=
  fun _ hx ↦ ⟨1, M.one_mem, by simpa using hx⟩

theorem mem_saturation_of_mem {P : Submodule R X} {M : Submonoid R} {x : X} (hx : x ∈ P) :
    x ∈ P.saturation M :=
  le_saturation P M hx

/-- Universal property of `P.saturation M`: if `Q` contains `P` and is closed under cancelling
scalar multiplication by elements of `M`, then `P.saturation M ≤ Q`. -/
theorem saturation_le {P Q : Submodule R X} {M : Submonoid R} (hPQ : P ≤ Q)
    (hQ : ∀ r ∈ M, ∀ x : X, r • x ∈ Q → x ∈ Q) : P.saturation M ≤ Q := by
  rintro x ⟨r, hr, hrx⟩
  exact hQ r hr x (hPQ hrx)

/-- A submodule `P` equals its `M`-saturation if and only if it is closed under cancelling scalar
multiplication by elements of `M`. -/
theorem saturation_eq_self_iff {P : Submodule R X} {M : Submonoid R} :
    P.saturation M = P ↔ ∀ r ∈ M, ∀ x : X, r • x ∈ P → x ∈ P :=
  ⟨fun h r hr _ hrx ↦ h ▸ ⟨r, hr, hrx⟩,
    fun h ↦ le_antisymm (saturation_le le_rfl h) (le_saturation P M)⟩

theorem saturation_mono {P Q : Submodule R X} (M : Submonoid R) (h : P ≤ Q) :
    P.saturation M ≤ Q.saturation M :=
  fun _ ⟨r, hr, hrx⟩ ↦ ⟨r, hr, h hrx⟩

theorem saturation_mono_right (P : Submodule R X) {M N : Submonoid R} (h : M ≤ N) :
    P.saturation M ≤ P.saturation N :=
  fun _ ⟨r, hr, hrx⟩ ↦ ⟨r, h hr, hrx⟩

@[simp]
theorem saturation_saturation (P : Submodule R X) (M : Submonoid R) :
    (P.saturation M).saturation M = P.saturation M := by
  refine le_antisymm ?_ (le_saturation _ M)
  rintro x ⟨r, hr, s, hs, hsrx⟩
  exact ⟨s * r, M.mul_mem hs hr, by rwa [mul_smul]⟩

@[simp]
theorem saturation_bot_submonoid (P : Submodule R X) : P.saturation ⊥ = P := by
  ext x
  simp

@[simp]
theorem top_saturation (M : Submonoid R) : (⊤ : Submodule R X).saturation M = ⊤ :=
  eq_top_iff.mpr (le_saturation ⊤ M)

@[simp]
theorem bot_saturation (M : Submonoid R) : (⊥ : Submodule R X).saturation M = torsion' R X M := by
  ext x
  simp

theorem comap_saturation {Y : Type*} [AddCommMonoid Y] [Module R Y] (f : Y →ₗ[R] X)
    (P : Submodule R X) (M : Submonoid R) :
    (P.saturation M).comap f = (P.comap f).saturation M := by
  ext y
  simp [map_smul]

/-- If `r` divides an element `s ∈ M` and `r • x ∈ P.saturation M`, then `x ∈ P.saturation M`. -/
theorem mem_saturation_of_smul_mem {P : Submodule R X} {M : Submonoid R} {r s : R} {x : X}
    (hrs : r ∣ s) (hs : s ∈ M) (hx : r • x ∈ P.saturation M) :
    x ∈ P.saturation M := by
  obtain ⟨c, rfl⟩ := hrs
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a * (r * c), M.mul_mem ha hs,
    by simpa [mul_smul, smul_comm c] using P.smul_mem c hax⟩

/-- Induction principle on the saturation of `P` by the submonoid generated by a set `s : Set R`:
a property holding on `P` and closed under cancelling scalar multiplication by any `r ∈ s` holds on
the entire saturation. -/
@[elab_as_elim]
theorem saturation_induction {P : Submodule R X} {s : Set R} {motive : X → Prop}
    (h₀ : ∀ x ∈ P, motive x) (h₁ : ∀ r ∈ s, ∀ x, motive (r • x) → motive x)
    {x : X} (hx : x ∈ P.saturation (Submonoid.closure s)) : motive x := by
  obtain ⟨r, hr, hrx⟩ := hx
  induction hr using Submonoid.closure_induction_right generalizing x with
  | one => exact h₀ x (by simpa using hrx)
  | mul_right _ _ t ht ih => exact h₁ t ht x (ih (by simpa [mul_smul] using hrx))

end CommSemiring

section CommRing

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- Over a commutative ring, `P.saturation M` is the preimage of the `M`-torsion submodule of
`X ⧸ P` under the quotient map. -/
theorem saturation_eq_comap_torsion' (P : Submodule R X) (M : Submonoid R) :
    P.saturation M = (torsion' R (X ⧸ P) M).comap P.mkQ := by
  ext x
  simp [Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_smul]

end CommRing

end Submodule

end
