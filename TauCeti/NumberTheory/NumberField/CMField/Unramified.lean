/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.Unramified.Locus
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.RingTheory.Ideal.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.RingTheory.Ideal.Maps

/-!
# Ramification of a CM field over its maximal real subfield

Let `K` be a CM field with maximal real subfield `K⁺` and complex conjugation `x ↦ conj x`. The
Galois group of `K / K⁺` is `{1, conj}`, so `K / K⁺` is unramified at a prime `w` of `𝓞 K` exactly
when `conj` is not in the inertia group of `w`, that is when `conj x - x ∉ w` for some `x ∈ 𝓞 K`
(`NumberField.IsCMField.isUnramifiedAt_iff_exists_sub_notMem`). This holds at every prime not fixed
by conjugation (`Ideal.exists_sub_notMem_of_map_ne`), since the inertia group lies
in the decomposition group.

When `K` contains a primitive fourth and a primitive seventh root of unity, for instance a
primitive `5040`-th root of unity, conjugation acts nontrivially on the residue field of every
prime it fixes (`NumberField.IsCMField.two_notMem_and_exists_sub_notMem_of_isPrimitiveRoot`).
So then `K / K⁺` is unramified at every finite place
(`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`). This is what makes every unit of a
completion of `K⁺` a local norm from `K`.

For a cyclotomic field `K = ℚ(ζ)` it suffices to test `ζ`, since `ζ` generates `𝓞 K`
(`NumberField.IsCMField.isUnramifiedAt_iff_sub_notMem_of_isPrimitiveRoot`). In particular a
prime-power cyclotomic field ramifies over `K⁺` at the prime `(ζ - 1)` above `p`
(`NumberField.IsCMField.not_isUnramifiedAt_span_zeta_sub_one`).

## Main results

* `NumberField.IsCMField.isUnramifiedAt_iff_exists_sub_notMem`: `K / K⁺` is unramified at `w`
  exactly when conjugation moves some integer modulo `w`.
* `NumberField.IsCMField.isUnramifiedAt_iff_sub_notMem_of_isPrimitiveRoot`: for `K = ℚ(ζ)` it is
  enough to test `x = ζ`.
* `NumberField.IsCMField.not_isUnramifiedAt_span_zeta_sub_one`: `ℚ(ζ_{p^(k+1)})` ramifies over its
  maximal real subfield at `(ζ - 1)`.
* `NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`: a CM field containing a primitive
  fourth and a primitive seventh root of unity is unramified over `K⁺` at every finite place.
-/

public section

open NumberField

namespace NumberField.IsCMField

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

/-- **Unramifiedness of a CM field over `K⁺`.** A CM field `K` is unramified over its maximal real
subfield at a prime `w` of `𝓞 K` exactly when complex conjugation moves some integer modulo `w`:
`conj x - x ∉ w` for some `x ∈ 𝓞 K`. -/
theorem isUnramifiedAt_iff_exists_sub_notMem (w : Ideal (𝓞 K)) [w.IsPrime] :
    Algebra.IsUnramifiedAt (𝓞 K⁺) w ↔ ∃ x, ringOfIntegersComplexConj K x - x ∉ w := by
  -- conjugation acts on `𝓞 K` by `ringOfIntegersComplexConj`
  have hconj (x : 𝓞 K) : complexConj K • x = ringOfIntegersComplexConj K x :=
    RingOfIntegers.ext (by simp)
  have hmem : complexConj K ∈ w.inertia (K ≃ₐ[K⁺] K) ↔
      ∀ x, ringOfIntegersComplexConj K x - x ∈ w := by
    simp only [Ideal.mem_inertia, hconj]
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K⁺), Subgroup.eq_bot_iff_forall]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ σ hσ ↦ ?_⟩
  · by_contra! hall
    exact complexConj_ne_one K (h _ (hmem.2 hall))
  · refine (eq_one_or_eq_complexConj σ).resolve_right ?_
    rintro rfl
    exact hx (hmem.1 hσ x)

/-- **A CM field with fourth and seventh roots of unity is unramified over `K⁺`.** If the CM field
`K` contains a primitive fourth and a primitive seventh root of unity, for instance a primitive
`5040`-th root of unity, then `K / K⁺` is unramified at every prime of `𝓞 K`. -/
theorem isUnramifiedAt_of_isPrimitiveRoot {ζ₄ ζ₇ : K} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (w : Ideal (𝓞 K)) [w.IsPrime] :
    Algebra.IsUnramifiedAt (𝓞 K⁺) w := by
  rw [isUnramifiedAt_iff_exists_sub_notMem]
  by_cases hw : w.map (ringOfIntegersComplexConj K) = w
  · exact (two_notMem_and_exists_sub_notMem_of_isPrimitiveRoot h₄ h₇ w hw).2
  · exact Ideal.exists_sub_notMem_of_map_ne (σ := (ringOfIntegersComplexConj K).toRingEquiv) hw

/-- **Unramifiedness of a cyclotomic CM field over `K⁺`.** If `K = ℚ(ζ)` for a primitive `n`-th
root of unity `ζ`, then `K / K⁺` is unramified at a prime `w` of `𝓞 K` exactly when
`conj ζ - ζ ∉ w`. -/
theorem isUnramifiedAt_iff_sub_notMem_of_isPrimitiveRoot {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (w : Ideal (𝓞 K))
    [w.IsPrime] :
    Algebra.IsUnramifiedAt (𝓞 K⁺) w ↔
      ringOfIntegersComplexConj K hζ.toInteger - hζ.toInteger ∉ w := by
  have hconj (x : 𝓞 K) : complexConj K • x = ringOfIntegersComplexConj K x :=
    RingOfIntegers.ext (by simp)
  -- `Gal(K/K⁺)` acts on `𝓞 K` by ring automorphisms, which commute with integer multiples.
  have : SMulCommClass (K ≃ₐ[K⁺] K) ℤ (𝓞 K) :=
    ⟨fun σ n x ↦ map_zsmul (MulSemiringAction.toRingHom _ _ σ) n x⟩
  -- `ζ` generates `𝓞 K`, so conjugation is in the inertia group exactly when it fixes `ζ` mod `w`.
  have hmem : complexConj K ∈ w.inertia (K ≃ₐ[K⁺] K) ↔
      ringOfIntegersComplexConj K hζ.toInteger - hζ.toInteger ∈ w := by
    rw [TauCeti.Ideal.mem_inertia_iff_of_adjoin_singleton_eq_top (R := ℤ)
      (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ), hconj]
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K⁺), Subgroup.eq_bot_iff_forall, ← hmem]
  refine ⟨fun h hσ ↦ complexConj_ne_one K (h _ hσ), fun h σ hσ ↦ ?_⟩
  refine (eq_one_or_eq_complexConj σ).resolve_right ?_
  rintro rfl
  exact h hσ

/-- **A prime-power cyclotomic field ramifies over `K⁺` above `p`.** For a primitive
`p ^ (k + 1)`-th root of unity `ζ` generating `K`, the prime `(ζ - 1)` of `𝓞 K` is ramified over
`K⁺`. -/
theorem not_isUnramifiedAt_span_zeta_sub_one {p k : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    ¬ Algebra.IsUnramifiedAt (𝓞 K⁺) (Ideal.span {hζ.toInteger - 1}) := by
  rw [isUnramifiedAt_iff_sub_notMem_of_isPrimitiveRoot hζ, not_not, Ideal.mem_span_singleton']
  -- `conj ζ - ζ = -conj ζ (ζ + 1) (ζ - 1)`, as `ζ conj ζ = 1`.
  have hz := mul_ringOfIntegersComplexConj_eq_one_of_pow_eq_one (NeZero.ne _)
    hζ.toInteger_isPrimitiveRoot.pow_eq_one
  exact ⟨-(ringOfIntegersComplexConj K hζ.toInteger * (hζ.toInteger + 1)),
    by linear_combination (-hζ.toInteger) * hz⟩

end NumberField.IsCMField
