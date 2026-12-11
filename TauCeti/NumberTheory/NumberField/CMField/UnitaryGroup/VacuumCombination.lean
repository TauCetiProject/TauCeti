/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.BoundedCombination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData

/-!
# The integral vacuum and vacuum combinations

Let `W` be Weil data for a CM type of a CM field `E`, `s : n → ℤˣ` a signature of rank
`#n`, and `vac ∈ 𝒮(V)` the vacuum of the space of data (`TauCeti.WeilData.dataVacuum`). For a
scale `c : ℂ`, the *integral vacuum* is `vac° := c ^ #n • vac`. A datum `F ∈ 𝒮(V)` is a *vacuum
combination of size `B`* if `F = Σ_x r_x ϱ_f(x) vac°` for finitely many finite adelic vectors `x`
(`ϱ_f` is `TauCeti.WeilData.finHeisenbergOp`), with `Σ_x |σ(r_x)| ≤ B` for every automorphism `σ`
of `ℂ`.

The scale is an explicit parameter. It is meant to be the vacuum scale `c₀ ≠ 0` of the integral
vacuum of rank one (a nonzero multiple of the vacuum of rank one whose values at the finite points
are integral at every prime, with conjugates bounded independently of the level); every statement
here holds for an arbitrary `c`, and specializes to `c₀` once that scale is available.

Vacuum combinations are bounded combinations in the sense of `TauCeti.IsBoundedCombination`, with
integrality condition `⊤` (no denominator) and the seminorms `x ↦ ‖σ x‖`, so the calculus of
bounded combinations applies to them.

## Main definitions

* `TauCeti.autSeminorm σ`: the ring seminorm `x ↦ ‖σ x‖` on `ℂ` of an automorphism `σ` of `ℂ`.
* `TauCeti.WeilData.integralVacuum c s`: the integral vacuum `c ^ #n • vac`.
* `TauCeti.WeilData.IsVacuumCombination c s B F`: `F` is a vacuum combination of size `B`.

## Main results

* `TauCeti.WeilData.IsVacuumCombination.finHeisenbergOp_integralVacuum`: each translate
  `ϱ_f(x) vac°` is a vacuum combination of size `1`.
* `TauCeti.WeilData.IsVacuumCombination.add`, `TauCeti.WeilData.IsVacuumCombination.mono`: sums of
  vacuum combinations are vacuum combinations, with the sizes added; the size can be raised.
* `TauCeti.WeilData.IsVacuumCombination.mem_finitePart`: a vacuum combination lies in the finite
  part `𝒮_f(V)` of the space of data, for any scale `c`.

## Provenance

The definition follows `New.Parameters.IsVacuumCombination` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Adapted, not copied: there the scale is the fixed
vacuum scale; here it is a parameter, and the size condition is phrased through
`TauCeti.IsBoundedCombination`.
-/

public section

open NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

/-- The ring seminorm `x ↦ ‖σ x‖` on `ℂ` attached to an automorphism `σ` of `ℂ`. -/
noncomputable def autSeminorm (σ : ℂ ≃+* ℂ) : RingSeminorm ℂ where
  toFun x := ‖σ x‖
  map_zero' := by simp
  add_le' x y := by simpa only [map_add] using norm_add_le (σ x) (σ y)
  neg' x := by simp
  mul_le' x y := by simp only [map_mul, norm_mul, le_refl]

@[simp]
theorem autSeminorm_apply (σ : ℂ ≃+* ℂ) (x : ℂ) : autSeminorm σ x = ‖σ x‖ :=
  (rfl)

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

/-- The **integral vacuum** `vac° = c ^ #n • vac` of scale `c`. It is meant for `c` the vacuum
scale `c₀ ≠ 0` of the integral vacuum of rank one; nothing here depends on that choice. -/
noncomputable def integralVacuum (c : ℂ) (s : n → ℤˣ) : W.spaceOfData s :=
  c ^ Fintype.card n • W.dataVacuum s

theorem integralVacuum_def (c : ℂ) (s : n → ℤˣ) :
    W.integralVacuum c s = c ^ Fintype.card n • W.dataVacuum s :=
  (rfl)

/-- **Vacuum combinations of size `B`.** `F = Σ_x r_x ϱ_f(x) vac°` for a finitely supported
`r : (n → 𝔸_f) →₀ ℂ` with `Σ_x ‖σ (r x)‖ ≤ B` for every automorphism `σ` of `ℂ`, where `vac°` is
the integral vacuum of scale `c` (`TauCeti.WeilData.integralVacuum`). -/
def IsVacuumCombination (c : ℂ) (s : n → ℤˣ) (B : ℝ) (F : W.spaceOfData s) : Prop :=
  IsBoundedCombination (⊤ : Subring ℂ) autSeminorm
    (fun x : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s x (W.integralVacuum c s)) Set.univ 1 B F

theorem isVacuumCombination_iff {c : ℂ} {s : n → ℤˣ} {B : ℝ} {F : W.spaceOfData s} :
    W.IsVacuumCombination c s B F ↔
      ∃ r : (n → 𝔸ᶠ[E]) →₀ ℂ, (∀ σ : ℂ ≃+* ℂ, r.sum (fun _ a ↦ ‖σ a‖) ≤ B) ∧
        F = Finsupp.linearCombination ℂ
          (fun x : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s x (W.integralVacuum c s)) r := by
  rw [IsVacuumCombination, isBoundedCombination_iff]
  refine ⟨fun ⟨r, hr, hF⟩ ↦ ⟨r, fun σ ↦ by simpa using hr.sum_le σ, hF⟩,
    fun ⟨r, hr, hF⟩ ↦ ⟨r, ⟨by simp, fun _ ↦ Subring.mem_top _, fun σ ↦ by simpa using hr σ⟩, hF⟩⟩

namespace IsVacuumCombination

variable {W} {c : ℂ} {s : n → ℤˣ} {B B' : ℝ} {F F' : W.spaceOfData s}

/-- Each translate `ϱ_f(x) vac°` of the integral vacuum is a vacuum combination of size `1`. -/
theorem finHeisenbergOp_integralVacuum (x : n → 𝔸ᶠ[E]) :
    W.IsVacuumCombination c s 1 (W.finHeisenbergOp s x (W.integralVacuum c s)) :=
  IsBoundedCombination.of_mem (Set.mem_univ x) (Subring.mem_top _) fun σ ↦ by simp

/-- The sum of two vacuum combinations is a vacuum combination, with the sizes added. -/
theorem add (hF : W.IsVacuumCombination c s B F) (hF' : W.IsVacuumCombination c s B' F') :
    W.IsVacuumCombination c s (B + B') (F + F') :=
  IsBoundedCombination.add hF hF'

/-- The size of a vacuum combination can be raised. -/
theorem mono (hF : W.IsVacuumCombination c s B F) (hB : B ≤ B') :
    W.IsVacuumCombination c s B' F := by
  have h := IsBoundedCombination.mono hF subset_rfl (Subring.mem_top (1 : ℂ)) hB
  rwa [mul_one] at h

/-- **Vacuum combinations lie in the finite part** `𝒮_f(V)` of the space of data, whatever the
scale `c`: each translate `ϱ_f(x) vac° = c ^ #n • ϱ_f(x) vac` does. -/
theorem mem_finitePart (hF : W.IsVacuumCombination c s B F) : F ∈ W.finitePart s := by
  obtain ⟨r, -, rfl⟩ := isBoundedCombination_iff.mp hF
  have hr : Finsupp.linearCombination ℂ
      (fun x : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s x (W.integralVacuum c s)) r ∈
        Submodule.span ℂ (Set.range fun x : n → 𝔸ᶠ[E] ↦
          W.finHeisenbergOp s x (W.integralVacuum c s)) := by
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ r
  refine Submodule.span_le.mpr ?_ hr
  rintro _ ⟨x, rfl⟩
  simp only [integralVacuum_def, map_smul]
  exact Submodule.smul_mem _ _ (W.finHeisenbergOp_vacuum_mem_finitePart s x)

end IsVacuumCombination

end WeilData

end TauCeti
