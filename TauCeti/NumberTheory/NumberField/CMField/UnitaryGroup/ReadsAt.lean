/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# Ring maps reading a set of places, and the character they induce

Let `𝔸_f` be the finite adeles of a Dedekind domain, `Ô` its integral finite adeles, and `e_A`
the indicator of a set `A` of finite places. Let `O` be a subring of a topological ring `F`, such
as the integers of a finite product of non-archimedean local fields. A ring homomorphism
`π : 𝔸_f → F` **reads `A`** (`TauCeti.ReadsAt`) if `π x ∈ O` exactly when `e_A x ∈ Ô`, and `π` is
continuous with a continuous additive section `σ` such that `σ (π x) = e_A x`. The model case is
the projection onto the completions at a finite set `A`, with extension by zero as section.

For a CM field `E` with Weil data, let `ψ₀` be the character of `𝔸_f` for which `Ô` is self-dual
(`TauCeti.WeilData.selfDualAddChar`). The character `ψ_F = ψ₀ ∘ σ` of `F`
(`TauCeti.ReadsAt.addChar`) satisfies `ψ_F (π z) = ψ₀ (e_A z)` and has conductor `O`:
`ψ_F (t s) = 1` for all `s ∈ O` exactly when `t ∈ O`. Writing `t = π x`, this is the
self-duality of `Ô` for `ψ₀` at `e_A x`.

## Main definitions

* `TauCeti.ReadsAt O A π`: `π` reads the components at `A`.
* `TauCeti.ReadsAt.lift`: a chosen continuous additive section `σ` with `σ (π x) = e_A x`.
* `TauCeti.ReadsAt.addChar`: the character `ψ_F = ψ₀ ∘ σ` of `F`.

## Main results

* `TauCeti.ReadsAt.addChar_apply_map`: `ψ_F (π z) = ψ₀ (e_A z)`.
* `TauCeti.ReadsAt.continuous_addChar`: `ψ_F` is continuous.
* `TauCeti.ReadsAt.forall_addChar_mul_eq_one_iff`: `ψ_F` has conductor `O`.

## Attribution

`TauCeti.ReadsAt` is adapted from `New.ReadsAt` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean`, and `TauCeti.ReadsAt.lift`, its
lemmas, `TauCeti.ReadsAt.addChar`, `TauCeti.ReadsAt.addChar_apply_map` and
`TauCeti.ReadsAt.forall_addChar_mul_eq_one_iff` from `New.Exchange.ReadsAt.lift`,
`New.Exchange.ReadsAt.ψ`, `New.Exchange.ReadsAt.psi_apply` and
`New.Exchange.ReadsAt.hasIntegralConductor_psi` in `src/Lib/Weil/MixedModel/Slices.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). Here `ReadsAt` is stated for any Dedekind domain and any subring `O` of any
topological ring, and does not include the condition that `A` is disjoint from its conjugate.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti

variable {R K F : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring F] [TopologicalSpace F]

/-- A ring homomorphism `π : 𝔸_f → F` **reads the components at** a set `A` of finite places:
`π x` lies in `O` exactly when `e_A x` is integral, and `π` is continuous with a continuous
additive section `σ` such that `σ (π x) = e_A x`, where `e_A` is the indicator of `A`. -/
structure ReadsAt (O : Subring F) (A : Set (HeightOneSpectrum R))
    (π : FiniteAdeleRing R K →+* F) : Prop where
  /-- `π x ∈ O` exactly when `e_A x` is integral. -/
  mem_iff (x : FiniteAdeleRing R K) : π x ∈ O ↔ indicatorOne A * x ∈ integralAdeles R K
  /-- `π` is continuous. -/
  continuous : Continuous π
  /-- `π` has a continuous additive section `σ` with `σ (π x) = e_A x`. -/
  exists_section : ∃ σ : F →+ FiniteAdeleRing R K,
    Continuous σ ∧ (∀ y, π (σ y) = y) ∧ ∀ x, σ (π x) = indicatorOne A * x

namespace ReadsAt

section Lift

variable {O : Subring F} {A : Set (HeightOneSpectrum R)} {π : FiniteAdeleRing R K →+* F}
  (h : ReadsAt O A π)

/-- A chosen continuous additive section `σ` of `π` with `σ (π x) = e_A x`. -/
noncomputable def lift : F →+ FiniteAdeleRing R K := h.exists_section.choose

theorem continuous_lift : Continuous h.lift := h.exists_section.choose_spec.1

@[simp]
theorem apply_lift (y : F) : π (h.lift y) = y := h.exists_section.choose_spec.2.1 y

@[simp]
theorem lift_apply (x : FiniteAdeleRing R K) : h.lift (π x) = indicatorOne A * x :=
  h.exists_section.choose_spec.2.2 x

include h in
/-- A map reading a set of places is surjective, since it has a section. -/
theorem surjective : Function.Surjective π := fun y ↦ ⟨h.lift y, h.apply_lift y⟩

end Lift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  (W : WeilData Φ) {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : FiniteAdeleRing (𝓞 E) E →+* F} (h : ReadsAt O A π)

/-- The character `ψ_F = ψ₀ ∘ σ` of `F`, where `ψ₀` is the self-dual character of the finite
adeles and `σ = h.lift` the chosen section of `π`. -/
noncomputable def addChar : AddChar F Circle := W.selfDualAddChar.compAddMonoidHom h.lift

/-- `ψ_F (π z) = ψ₀ (e_A z)`; in particular `ψ_F` does not depend on the chosen section. -/
theorem addChar_apply_map (z : FiniteAdeleRing (𝓞 E) E) :
    h.addChar W (π z) = W.selfDualAddChar (indicatorOne A * z) :=
  congrArg W.selfDualAddChar (h.lift_apply z)

/-- `ψ_F` is continuous. -/
theorem continuous_addChar : Continuous (h.addChar W) :=
  W.continuous_selfDualAddChar.comp h.continuous_lift

/-- **`ψ_F` has conductor `O`**: `ψ_F (t s) = 1` for every `s ∈ O` exactly when `t ∈ O`. -/
theorem forall_addChar_mul_eq_one_iff (t : F) :
    (∀ s ∈ O, h.addChar W (t * s) = 1) ↔ t ∈ O := by
  -- write `t = π x`: the claim is the self-duality of `Ô` for `ψ₀` at `e_A x`
  obtain ⟨x, rfl⟩ := h.surjective t
  rw [h.mem_iff, ← W.forall_selfDualAddChar_mul_eq_one_iff]
  refine ⟨fun h_triv u hu ↦ ?_, fun h_triv s hs ↦ ?_⟩
  · have hu_mem : π u ∈ O :=
      (h.mem_iff u).2 (mul_mem (indicatorOne_mem_integralAdeles A) hu)
    simpa [← map_mul, h.addChar_apply_map, mul_assoc] using h_triv (π u) hu_mem
  · obtain ⟨u, rfl⟩ := h.surjective s
    rw [← map_mul, h.addChar_apply_map, ← (isIdempotentElem_indicatorOne A).eq,
      mul_mul_mul_comm]
    exact h_triv _ ((h.mem_iff u).1 hs)

end ReadsAt

end TauCeti
