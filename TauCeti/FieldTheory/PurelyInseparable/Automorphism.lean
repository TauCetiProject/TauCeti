/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Automorphisms of perfect purely inseparable extensions

Let `E / F` be a purely inseparable extension with `E` perfect, for instance a perfect closure of
`F`, and let `K` be a ring over which both are algebras compatibly. `K`-algebra maps from `E` to
a perfect field are determined by, and exist for, their restrictions to `F`
(`IsPurelyInseparable.bijective_restrictDomain`). So every `K`-isomorphism from `F` to a field
`F'` extends, uniquely, to a `K`-isomorphism from `E` to a perfect purely inseparable extension
`E'` of `F'`; in particular every `K`-automorphism of `F` extends to one of `E`.

Consequently, if `K` is perfect and the `K`-automorphisms of `F` fix only `K`, then the
`K`-automorphisms of `E` fix only `K`: an element `u` of `E` fixed by them has a `q ^ n`-th power
in `F`, `q` the exponential characteristic, which is fixed by the automorphisms of `F`, hence lies
in `K`, and so does its `q ^ n`-th root `u`, as `K` is perfect. Perfectness of `K` cannot be
dropped: over the imperfect `K = 𝔽_p(t)`, the field `F = K` has fixed field `K`, while its perfect
closure has no automorphisms other than the identity.

This is the form in which a fixed-field hypothesis, such as the one in Rosenlicht's lemma
`TauCeti.linearIndependent_pow_of_fixedField_eq_bot`, passes to a perfect closure.

## Main results

* `AlgEquiv.exists_apply_algebraMap_eq`: a `K`-isomorphism `F ≃ₐ[K] F'` extends to a
  `K`-isomorphism `E ≃ₐ[K] E'` of perfect purely inseparable extensions.
* `TauCeti.fixedField_top_eq_bot_of_isPurelyInseparable`: over a perfect field `K`, if the
  `K`-automorphisms of `F` fix only `K`, so do the `K`-automorphisms of `E`.
-/

public section

open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsPurelyInseparable F E] [PerfectField E]

namespace AlgEquiv

/-- **Isomorphisms extend to perfect purely inseparable extensions.** If `E / F` and `E' / F'` are
purely inseparable with `E` and `E'` perfect, for instance perfect closures of `F` and `F'`, then
every `K`-isomorphism `σ : F ≃ₐ[K] F'` extends to a `K`-isomorphism `E ≃ₐ[K] E'`. The extension is
unique, by `IsPurelyInseparable.injective_restrictDomain`. -/
theorem exists_apply_algebraMap_eq {K F' E' : Type*} [CommSemiring K] [Field F'] [Field E']
    [Algebra F' E'] [IsPurelyInseparable F' E'] [PerfectField E'] [Algebra K F] [Algebra K E]
    [IsScalarTower K F E] [Algebra K F'] [Algebra K E'] [IsScalarTower K F' E']
    (σ : F ≃ₐ[K] F') :
    ∃ τ : E ≃ₐ[K] E', ∀ x : F, τ (algebraMap F E x) = algebraMap F' E' (σ x) := by
  have hb := IsPurelyInseparable.bijective_restrictDomain F E K E'
  have hb' := IsPurelyInseparable.bijective_restrictDomain F' E' K E
  -- Extend `σ` and `σ⁻¹` to `K`-algebra maps `φ` and `ψ`; they are mutually inverse.
  obtain ⟨φ, hφ⟩ := hb.2 ((IsScalarTower.toAlgHom K F' E').comp σ.toAlgHom)
  obtain ⟨ψ, hψ⟩ := hb'.2 ((IsScalarTower.toAlgHom K F E).comp σ.symm.toAlgHom)
  have hφx (x : F) : φ (algebraMap F E x) = algebraMap F' E' (σ x) := congr($hφ x)
  have hψx (x : F') : ψ (algebraMap F' E' x) = algebraMap F E (σ.symm x) := congr($hψ x)
  refine ⟨AlgEquiv.ofAlgHom φ ψ
    (IsPurelyInseparable.injective_restrictDomain F' E' K E' <| AlgHom.ext fun x ↦ ?_)
    (IsPurelyInseparable.injective_restrictDomain F E K E <| AlgHom.ext fun x ↦ ?_), hφx⟩ <;>
    simp [AlgHom.domRestrict, hφx, hψx]

end AlgEquiv

namespace TauCeti

/-- **The fixed field passes to a perfect purely inseparable extension.** Let `E / F` be purely
inseparable with `E` perfect, for instance a perfect closure of `F`, and let `K` be a perfect
subfield of `F`. If the `K`-automorphisms of `F` fix only `K`, then so do the `K`-automorphisms of
`E`. -/
theorem fixedField_top_eq_bot_of_isPurelyInseparable {K : Type*} [Field K] [PerfectField K]
    [Algebra K F] [Algebra K E] [IsScalarTower K F E]
    (h : fixedField (⊤ : Subgroup (F ≃ₐ[K] F)) = ⊥) :
    fixedField (⊤ : Subgroup (E ≃ₐ[K] E)) = ⊥ := by
  refine eq_bot_iff.2 fun u hu ↦ ?_
  have hu' (τ : E ≃ₐ[K] E) : τ u = u := (mem_fixedField_iff _ _).1 hu τ (Subgroup.mem_top τ)
  let q := ringExpChar K
  have : ExpChar F q := expChar_of_injective_algebraMap (algebraMap K F).injective q
  have : ExpChar E q := expChar_of_injective_algebraMap (algebraMap K E).injective q
  -- Some `q ^ n`-th power of `u` is an element `f` of `F`, fixed by every automorphism of `F`.
  obtain ⟨n, f, hf⟩ := IsPurelyInseparable.pow_mem F q u
  have hfix : f ∈ fixedField (⊤ : Subgroup (F ≃ₐ[K] F)) := by
    refine (mem_fixedField_iff _ _).2 fun σ _ ↦ (algebraMap F E).injective ?_
    obtain ⟨τ, hτ⟩ := σ.exists_apply_algebraMap_eq (E := E) (E' := E)
    rw [← hτ, hf, map_pow, hu']
  -- So `f` is a constant `c`, and `u` is the `q ^ n`-th root of `c` in the perfect field `K`.
  rw [h, mem_bot] at hfix
  obtain ⟨c, rfl⟩ := hfix
  obtain ⟨d, rfl⟩ := (iterateFrobeniusEquiv K q n).surjective c
  refine mem_bot.2 ⟨d, iterateFrobenius_inj E q n ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hf,
    IsScalarTower.algebraMap_apply K F E, iterateFrobeniusEquiv_apply, iterateFrobenius_def]

end TauCeti
