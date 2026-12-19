/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RingTheory.Cyclotomic.ComplexField
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Cyclotomic.CoprimeCompositum
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Conductor
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The real degree after adjoining two quadratic fields

For a subfield of a cyclotomic field, adjoining two quadratic fields of coprime conductors,
prime to the ambient cyclotomic level, multiplies the degree by four. If one of the quadratic
fields is imaginary, the compositum is CM. Thus its maximal real subfield has twice the
original degree, even if the original field is not totally real.
-/

public section

open IntermediateField Module NumberField
open TauCeti.Cyclotomic

namespace TauCeti.Multiquadratic

/-- Suppose the absolute values of two fundamental discriminants are coprime to each other
and to the cyclotomic level of an ambient field containing `B`. Adjoining their square roots
to `B` gives a maximal real subfield of twice the degree of `B`, provided the first quadratic
field is nontrivial and the second is imaginary. -/
theorem finrank_maximalRealSubfield_adjoin_two_quadratic {m : ℕ}
    {B : IntermediateField ℚ ℂ} (hB : B ≤ complexField m)
    {D₁ D₂ : ℤ} (hD₁ : D₁.IsFundamentalDiscr) (hD₂ : D₂.IsFundamentalDiscr)
    (h₁ : D₁ ≠ 1) (h₂ : D₂ < 0) (hcop : m.Coprime (D₁.natAbs * D₂.natAbs))
    (hcop' : D₁.natAbs.Coprime D₂.natAbs) {x y : ℂ}
    (hx : x ^ 2 = (D₁ : ℂ)) (hy : y ^ 2 = (D₂ : ℂ)) :
    finrank ℚ (maximalRealSubfield ↥(B ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯)) = 2 * finrank ℚ B := by
  obtain ⟨hm₁, hm₂⟩ := Nat.coprime_mul_iff_right.mp hcop
  have hm₁₂ := hm₂.mul_left hcop'
  have : NeZero m := ⟨fun hm ↦ by
    have heq := hD₂.natAbs_eq_one_iff.mp ((Nat.coprime_zero_left _).mp (hm ▸ hm₂))
    omega⟩
  have : NeZero D₁.natAbs := ⟨by simpa using hD₁.ne_zero⟩
  have : NeZero D₂.natAbs := ⟨by simpa using hD₂.ne_zero⟩
  have hle {D : ℤ} [NeZero D.natAbs] (hD : D.IsFundamentalDiscr) {u : ℂ}
      (hu : u ^ 2 = (D : ℂ)) : ℚ⟮u⟯ ≤ complexField D.natAbs := by
    rw [adjoin_simple_le_iff, complexField_def]
    exact (mem_adjoin_simple_iff_natAbs_dvd (NeZero.pos _) isPrimitiveRoot_complexRoot hD hu).mpr
      dvd_rfl
  have hlx := hle hD₁ hx
  have hly := hle hD₂ hy
  have hxr : x ^ 2 = algebraMap ℚ ℂ (D₁ : ℚ) := by simpa using hx
  have hyr : y ^ 2 = algebraMap ℚ ℂ (D₂ : ℚ) := by simpa using hy
  have hd := finrank_sup_sup_of_le_cyclotomic_of_coprime hB hlx hly hm₁ hm₁₂
  rw [TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxr
    (hD₁.not_isSquare_rat h₁),
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hyr
    (not_isSquare_of_neg (by exact_mod_cast h₂ : (D₂ : ℚ) < 0))] at hd
  let E := B ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let u : E := ⟨y, (le_sup_right : ℚ⟮y⟯ ≤ E) (mem_adjoin_simple_self ℚ y)⟩
  have hu : u ^ 2 = algebraMap ℚ E (D₂ : ℚ) := Subtype.ext (by simpa [u] using hyr)
  have : IsTotallyComplex E :=
    isTotallyComplex_of_sq_ratCast_of_neg hu (by exact_mod_cast h₂)
  have hE : E ≤ complexField (m * D₁.natAbs * D₂.natAbs) := by
    rw [← complexField_sup_eq hm₁₂, ← complexField_sup_eq hm₁]
    exact sup_le_sup (sup_le_sup hB hlx) hly
  have := _root_.IsCyclotomicExtension.isAbelianGalois {m * D₁.natAbs * D₂.natAbs} ℚ
    (complexField (m * D₁.natAbs * D₂.natAbs))
  have : IsAbelianGalois ℚ E := .of_algHom (inclusion hE)
  have : IsCMField E := IsCMField.of_isAbelianGalois E
  #adaptation_note /-- Between Mathlib 31ce06ea and 9a422c5b (upstream PR not yet identified),
  synthesizing `Module.Free (maximalRealSubfield E) E` inside `finrank_mul_finrank` started to
  exceed the instance-synthesis heartbeat budget, so the instance is supplied explicitly. The
  original proof had no such line before
  ```
  have hf := finrank_mul_finrank ℚ (maximalRealSubfield E) E
  ```
  -/
  have : Module.Free (maximalRealSubfield E) E := Module.Free.of_divisionRing _ _
  have hf := finrank_mul_finrank ℚ (maximalRealSubfield E) E
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E] at hf
  dsimp only [E] at hf
  omega

end TauCeti.Multiquadratic
