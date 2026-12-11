/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AutSeminorm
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

The scale is an explicit parameter. It is meant to be the vacuum scale `c₀ ≠ 0`: the nonzero
scalar making the vacuum of rank one integral at the finite places. Every statement here holds for
an arbitrary `c`, so in particular for `c₀`.

Vacuum combinations are bounded combinations in the sense of `TauCeti.IsBoundedCombination`, with
denominator `1`, the subring `⊤ : Subring ℂ` (so every complex coefficient is allowed: there is no
integrality condition) and the seminorms `x ↦ ‖σ x‖`, so the calculus of bounded combinations
applies to them. `TauCeti.WeilData.isVacuumCombination_iff` states the definition directly in
terms of a coefficient family.

## Main definitions

* `Complex.autSeminorm σ` (from `TauCeti.Analysis.Complex.AutSeminorm`): the ring seminorm
  `x ↦ ‖σ x‖` on `ℂ` of an automorphism `σ` of `ℂ`, used for the size condition.
* `TauCeti.WeilData.integralVacuum c s`: the integral vacuum `c ^ #n • vac`.
* `TauCeti.WeilData.IsVacuumCombination c s B F`: `F` is a vacuum combination of size `B`.

## Main results

* `TauCeti.WeilData.IsVacuumCombination.finHeisenbergOp_integralVacuum`: each translate
  `ϱ_f(x) vac°` is a vacuum combination of size `1`.
* `TauCeti.WeilData.IsVacuumCombination.zero`, `TauCeti.WeilData.IsVacuumCombination.add`,
  `TauCeti.WeilData.IsVacuumCombination.sum`, `TauCeti.WeilData.IsVacuumCombination.mono`,
  `TauCeti.WeilData.IsVacuumCombination.smul`: `0` and sums of vacuum combinations are vacuum
  combinations, with the sizes added; the size can be raised; scaling by a number all of whose
  conjugates have absolute value at most `1` keeps the size.
* `TauCeti.WeilData.IsVacuumCombination.smul_of_le`,
  `TauCeti.WeilData.IsVacuumCombination.smul_finHeisenbergOp_integralVacuum`: scaling by a number
  all of whose conjugates have absolute value at most `C` multiplies the size by `C`.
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

/-- The integral vacuum of scale `1` is the vacuum. -/
@[simp]
theorem integralVacuum_one (s : n → ℤˣ) : W.integralVacuum 1 s = W.dataVacuum s := by
  simp [integralVacuum_def]

/-- **Vacuum combinations of size `B`.** `F = Σ_x r_x ϱ_f(x) vac°` for a finitely supported
`r : (n → 𝔸_f) →₀ ℂ` with `Σ_x ‖σ (r x)‖ ≤ B` for every automorphism `σ` of `ℂ`, where `vac°` is
the integral vacuum of scale `c` (`TauCeti.WeilData.integralVacuum`). -/
def IsVacuumCombination (c : ℂ) (s : n → ℤˣ) (B : ℝ) (F : W.spaceOfData s) : Prop :=
  IsBoundedCombination (⊤ : Subring ℂ) Complex.autSeminorm
    (fun x : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s x (W.integralVacuum c s)) Set.univ 1 B F

/-- A datum is a vacuum combination of size `B` if and only if it is the linear combination
`Σ_x r_x ϱ_f(x) vac°` of a finitely supported family `r` of complex coefficients with
`Σ_x ‖σ (r x)‖ ≤ B` for every automorphism `σ` of `ℂ`. -/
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

/-- `0` is a vacuum combination of every size `B ≥ 0`. -/
theorem zero (hB : 0 ≤ B) : W.IsVacuumCombination c s B 0 :=
  IsBoundedCombination.zero fun _ ↦ hB

/-- The sum of two vacuum combinations is a vacuum combination, with the sizes added. -/
theorem add (hF : W.IsVacuumCombination c s B F) (hF' : W.IsVacuumCombination c s B' F') :
    W.IsVacuumCombination c s (B + B') (F + F') :=
  IsBoundedCombination.add hF hF'

/-- A finite sum of vacuum combinations is a vacuum combination, with the sizes added. -/
theorem sum {β : Type*} {t : Finset β} {f : β → W.spaceOfData s} {C : β → ℝ}
    (hf : ∀ j ∈ t, W.IsVacuumCombination c s (C j) (f j)) :
    W.IsVacuumCombination c s (∑ j ∈ t, C j) (∑ j ∈ t, f j) :=
  IsBoundedCombination.sum hf

/-- Scaling a vacuum combination by a number all of whose conjugates have absolute value at most
`1` (such as a root of unity) keeps its size. -/
theorem smul (hF : W.IsVacuumCombination c s B F) {a : ℂ} (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ a‖ ≤ 1) :
    W.IsVacuumCombination c s B (a • F) :=
  IsBoundedCombination.smul hF (Subring.mem_top a) fun σ ↦ by simpa using ha σ

/-- Scaling a vacuum combination of size `B` by a number all of whose conjugates have absolute
value at most `C` gives a vacuum combination of size `C * B`. -/
theorem smul_of_le (hF : W.IsVacuumCombination c s B F) {a : ℂ} {C : ℝ}
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ a‖ ≤ C) : W.IsVacuumCombination c s (C * B) (a • F) := by
  have h := (IsBoundedCombination.mono hF subset_rfl (Subring.mem_top a) le_rfl).denominator_smul
    (C := C) fun σ ↦ by simpa using ha σ
  rwa [mul_one] at h

/-- A multiple `a • ϱ_f(x) vac°` of a translate of the integral vacuum, by a number all of whose
conjugates have absolute value at most `C`, is a vacuum combination of size `C`. -/
theorem smul_finHeisenbergOp_integralVacuum (x : n → 𝔸ᶠ[E]) {a : ℂ} {C : ℝ}
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ a‖ ≤ C) :
    W.IsVacuumCombination c s C (a • W.finHeisenbergOp s x (W.integralVacuum c s)) := by
  simpa using (finHeisenbergOp_integralVacuum (W := W) (c := c) x).smul_of_le ha

/-- The size of a vacuum combination can be raised. -/
theorem mono (hF : W.IsVacuumCombination c s B F) (hB : B ≤ B') :
    W.IsVacuumCombination c s B' F := by
  have h := IsBoundedCombination.mono hF subset_rfl (Subring.mem_top (1 : ℂ)) hB
  rwa [mul_one] at h

/-- **Vacuum combinations lie in the finite part** `𝒮_f(V)` of the space of data, whatever the
scale `c`: each translate `ϱ_f(x) vac° = c ^ #n • ϱ_f(x) vac` does. -/
theorem mem_finitePart (hF : W.IsVacuumCombination c s B F) : F ∈ W.finitePart s := by
  simpa using hF.smul_mem (M := (W.finitePart s).restrictScalars (⊤ : Subring ℂ)) fun x _ ↦ by
    simpa only [integralVacuum_def, map_smul, Submodule.restrictScalars_mem] using
      (W.finitePart s).smul_mem _ (W.finHeisenbergOp_vacuum_mem_finitePart s x)

end IsVacuumCombination

end WeilData

end TauCeti
