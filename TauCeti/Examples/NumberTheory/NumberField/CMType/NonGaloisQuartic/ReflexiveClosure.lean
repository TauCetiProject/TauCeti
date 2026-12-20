/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.NonGaloisQuartic.DoubleReflex
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Closure
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# The reflexive closure of a non-Galois quartic field

For `E = ℚ(a)`, where `a = i √(3 + √2)` and `b = i √(3 - √2)`, the four CM types have
exactly two reflex fields: `ℚ(a + b)` and `ℚ(a - b)`. Their intersection is `ℚ(√7)`.
Consequently the reflexive closure, defined using the intersection of *all* reflex fields,
is `E ⋅ ℚ(√7) = ℚ(a,b)`, the degree-eight normal closure of `E`.
Its real elements form the biquadratic field `ℚ(√2,√7)`.

The second type `Ψ` chooses the images `a` and `-b` of the generator. Classifying all four
types ensures that intersecting these two reflex fields really computes the intersection
over every CM type. This explicit field computation permits splitting tests in the
reflexive closure, rather than only in an individual reflex field.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definition 3.3.2 and Remark 3.3.3.
* J. S. Milne, *Complex Multiplication*, §1, Examples 1.19 and 1.28.
-/

public section

open IntermediateField Complex ComplexConjugate Module

namespace TauCeti.NonGaloisQuarticCMType

private theorem ringHom_eq_four (ψ : E →+* ℂ) :
    ψ = E.val ∨ ψ = star (E.val : E →+* ℂ) ∨ ψ = ιb ∨ ψ = star (ιb : E →+* ℂ) := by
  have h := apply_gen_mem ψ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h
  · exact .inl (ringHom_ext (by simpa using h))
  · exact .inr (.inl (ringHom_ext (by simpa [RingHom.star_apply, conj_a] using h)))
  · exact .inr (.inr (.inl (ringHom_ext (by simpa using h))))
  · exact .inr (.inr (.inr (ringHom_ext (by simpa [RingHom.star_apply, conj_b] using h))))

/-- The CM type selecting `a` and `-b`, obtained by reversing the choice at `b` in `Φ`. -/
noncomputable def Ψ : CMType E :=
  Φ.equivSet.symm {⟨E.val, by simp⟩}

private theorem mem_Ψ_val : (E.val : E →+* ℂ) ∈ Ψ :=
  CMType.mem_equivSet_symm.mpr (Set.mem_singleton _)

private theorem not_mem_Ψ_ιb : (ιb : E →+* ℂ) ∉ Ψ := by
  have h := CMType.mem_equivSet_symm (Φ₀ := Φ)
    (s := {⟨E.val, by simp⟩}) (x := ⟨ιb, by simp⟩)
  intro hm
  exact val_ne_ιb (congrArg Subtype.val (h.mp hm)).symm

/-- The second CM type consists of the inclusion and the conjugate of `ιb`. -/
theorem coe_Ψ : (Ψ : Set (E →+* ℂ)) = {(E.val : E →+* ℂ), star (ιb : E →+* ℂ)} := by
  have hcross : (E.val : E →+* ℂ) ≠ star (ιb : E →+* ℂ) := by
    intro he
    have hm : star (ιb : E →+* ℂ) ∈ Φ := he ▸ (by simp)
    simp at hm
  ext ψ
  rcases ringHom_eq_four ψ with rfl | rfl | rfl | rfl <;>
    simp [mem_Ψ_val, not_mem_Ψ_ιb, val_ne_ιb, val_ne_ιb.symm,
      hcross, hcross.symm, Φ.ringHom_star_ne_self,
      (Φ.ringHom_star_ne_self (ιb : E →+* ℂ)).symm]

/-- Every CM type is one of the two choices containing the inclusion, or its complement. -/
theorem cmType_eq_four (Ω : CMType E) : Ω = Φ ∨ Ω = star Φ ∨ Ω = Ψ ∨ Ω = star Ψ := by
  have ext_choices {Ω₁ Ω₂ : CMType E}
      (hv : (E.val : E →+* ℂ) ∈ Ω₁ ↔ (E.val : E →+* ℂ) ∈ Ω₂)
      (hb : (ιb : E →+* ℂ) ∈ Ω₁ ↔ (ιb : E →+* ℂ) ∈ Ω₂) : Ω₁ = Ω₂ := by
    ext ψ
    rcases ringHom_eq_four ψ with rfl | rfl | rfl | rfl <;> simp_all
  by_cases hv : (E.val : E →+* ℂ) ∈ Ω <;>
    by_cases hb : (ιb : E →+* ℂ) ∈ Ω
  · exact .inl (ext_choices (by simp [hv]) (by simp [hb]))
  · exact .inr (.inr (.inl (ext_choices (by simp [hv, mem_Ψ_val])
      (by simp [hb, not_mem_Ψ_ιb]))))
  · exact .inr (.inr (.inr (ext_choices (by simp [hv, mem_Ψ_val])
      (by simp [hb, not_mem_Ψ_ιb]))))
  · exact .inr (.inl (ext_choices (by simp [hv]) (by simp [hb])))

/-- The type trace for `Ψ` sums the inclusion and the conjugate of `ιb`. -/
@[simp]
theorem typeTrace_Ψ (x : E) : Ψ.typeTrace x = x + conj (ιb x) := by
  have hne : (E.val : E →+* ℂ) ≠ star (ιb : E →+* ℂ) := by
    intro h
    have he := congrArg im (RingHom.congr_fun h gen)
    simp only [AlgHom.coe_toRingHom, coe_val, AdjoinSimple.coe_gen, RingHom.star_apply,
      ιb_gen, Complex.star_def, conj_im] at he
    linarith [a_im_pos, b_im_pos]
  rw [CMType.typeTrace_apply, coe_Ψ, finsum_mem_pair hne]
  rfl

/-- The generator has type trace `a - b` for the second CM type. -/
theorem typeTrace_Ψ_gen : Ψ.typeTrace gen = a - b := by
  simp [conj_b, sub_eq_add_neg]

private theorem sqrt_seven_mem_adjoin_sub :
    ((Real.sqrt 7 : ℝ) : ℂ) ∈ ℚ⟮a - b⟯ := by
  have hs : (a - b) ^ 2 = -6 + 2 * (Real.sqrt 7 : ℝ) := by
    linear_combination a_sq + b_sq - 2 * a_mul_b
  have he : ((Real.sqrt 7 : ℝ) : ℂ) = ((a - b) ^ 2 + 6) / 2 := by
    linear_combination -hs / 2
  rw [he]
  exact div_mem (add_mem (pow_mem (mem_adjoin_simple_self ℚ _) 2) (by simp)) (by simp)

/-- The reflex field of the second type is `ℚ(a - b)`. -/
theorem reflexField_Ψ : Ψ.reflexField = ℚ⟮a - b⟯ := by
  refine le_antisymm ?_ (adjoin_simple_le_iff.mpr ?_)
  · let B := adjoin.powerBasis isIntegral_a
    rw [Ψ.reflexField_eq_adjoin_of_span_eq_top B.basis.span_eq]
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [B.basis_eq_pow, adjoin.powerBasis_gen]
    have hi : i.val < 4 := by
      have hd : B.dim = 4 := by rw [← B.finrank, finrank_E]
      simpa only [hd] using i.isLt
    have hs := mem_adjoin_simple_self ℚ (a - b)
    have hp := sqrt_seven_mem_adjoin_sub
    have hab : a * -b ∈ ℚ⟮a - b⟯ := a_mul_neg_b.symm ▸ hp
    have ht (n : ℕ) : Ψ.typeTrace (gen ^ n) = a ^ n + (-b) ^ n := by
      simp [conj_b]
    rw [ht]
    interval_cases i.val
    · norm_num
    · simpa [sub_eq_add_neg] using hs
    · rw [show a ^ 2 + (-b) ^ 2 = (a - b) ^ 2 - 2 * (a * -b) by ring]
      exact sub_mem (pow_mem hs 2) (mul_mem (by simp) hab)
    · rw [show a ^ 3 + (-b) ^ 3 = (a - b) ^ 3 - 3 * (a * -b) * (a - b) by ring]
      exact sub_mem (pow_mem hs 3) (mul_mem (mul_mem (by simp) hab) hs)
  · rw [← typeTrace_Ψ_gen]
    exact Ψ.typeTrace_mem_reflexField gen

/-- The second reflex field also has degree four. -/
theorem finrank_reflexField_Ψ : finrank ℚ Ψ.reflexField = 4 := by
  have hr : ιSub.fieldRange = ℚ⟮a - b⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← adjoin_adjoinSimple_gen_eq_top (F := ℚ) (a + b),
      adjoin_map, Set.image_singleton, ιSub_genStar]
  rw [reflexField_Ψ, ← hr, ← ιSub.equivFieldRange.toLinearEquiv.finrank_eq, finrank_Estar]

/-- The two reflex fields are distinct. -/
theorem reflexField_Φ_ne_reflexField_Ψ : Φ.reflexField ≠ Ψ.reflexField := by
  rw [reflexField_Φ, reflexField_Ψ]
  intro h
  have hd : a - b ∈ Estar := h ▸ mem_adjoin_simple_self ℚ (a - b)
  have ha : a ∈ Estar := by
    rw [show a = ((a + b) + (a - b)) / 2 by ring]
    exact div_mem (add_mem (mem_adjoin_simple_self ℚ (a + b)) hd) (by simp)
  exact Estar_ne_E (eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr ha)
    (finrank_E.trans finrank_Estar.symm)).symm

/-- The intersection of the two distinct reflex fields is the real quadratic field `ℚ(√7)`. -/
theorem inf_reflexField_Φ_reflexField_Ψ :
    Φ.reflexField ⊓ Ψ.reflexField = ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ := by
  have hle : ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ ≤ Φ.reflexField ⊓ Ψ.reflexField := by
    rw [reflexField_Φ, reflexField_Ψ]
    exact adjoin_simple_le_iff.mpr ⟨sqrt_seven_mem_Estar, sqrt_seven_mem_adjoin_sub⟩
  have h2 := finrank_adjoin_sqrt_seven
  have h4 : finrank ℚ Φ.reflexField = 4 := finrank_reflexField_Φ
  have hdiv := finrank_dvd_of_le_right (inf_le_left : Φ.reflexField ⊓ Ψ.reflexField ≤ _)
  have hdiv2 := finrank_dvd_of_le_right hle
  rw [h4] at hdiv
  rw [h2] at hdiv2
  have hne : finrank ℚ ↥(Φ.reflexField ⊓ Ψ.reflexField) ≠ 4 := by
    intro he
    have heq := eq_of_le_of_finrank_eq
      (inf_le_left : Φ.reflexField ⊓ Ψ.reflexField ≤ _) (he.trans h4.symm)
    exact reflexField_Φ_ne_reflexField_Ψ (eq_of_le_of_finrank_eq
      (heq ▸ inf_le_right) (h4.trans finrank_reflexField_Ψ.symm))
  have hdeg : finrank ℚ ↥(Φ.reflexField ⊓ Ψ.reflexField) = 2 := by
    have := Nat.le_of_dvd (by norm_num : 0 < 4) hdiv
    have := Nat.pos_of_dvd_of_pos hdiv (by norm_num : 0 < 4)
    omega
  exact (eq_of_le_of_finrank_eq hle (h2.trans hdeg.symm)).symm

/-- Intersecting the reflex fields of all four CM types gives `ℚ(√7)`. -/
theorem reflexIntersection_E :
    NumberField.reflexIntersection E = ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ := by
  rw [← inf_reflexField_Φ_reflexField_Ψ]
  refine le_antisymm (le_inf (NumberField.reflexIntersection_le_reflexField Φ)
    (NumberField.reflexIntersection_le_reflexField Ψ)) ?_
  rw [NumberField.le_reflexIntersection_iff]
  intro Ω
  rcases cmType_eq_four Ω with rfl | rfl | rfl | rfl
  · exact inf_le_left
  · simpa only [CMType.reflexField_star] using
      (inf_le_left : Φ.reflexField ⊓ Ψ.reflexField ≤ Φ.reflexField)
  · exact inf_le_right
  · simpa only [CMType.reflexField_star] using
      (inf_le_right : Φ.reflexField ⊓ Ψ.reflexField ≤ Ψ.reflexField)

/-- The reflexive closure of this quartic field is its degree-eight normal closure. -/
theorem reflexiveClosure_E_eq_normalClosure :
    NumberField.reflexiveClosure E (E.val : E →+* ℂ) = normalClosure ℚ E ℂ := by
  rw [NumberField.reflexiveClosure_def, AlgHom.toRingHom_toRatAlgHom, fieldRange_val,
    reflexIntersection_E, normalClosure_E]
  have ha := mem_adjoin_simple_self ℚ a
  have hb := mem_adjoin_simple_self ℚ b
  have h7 := mem_adjoin_simple_self ℚ ((Real.sqrt 7 : ℝ) : ℂ)
  refine le_antisymm (sup_le le_sup_left (adjoin_simple_le_iff.mpr ?_))
    (sup_le le_sup_left (adjoin_simple_le_iff.mpr ?_))
  · rw [show ((Real.sqrt 7 : ℝ) : ℂ) = -(a * b) by rw [a_mul_b, neg_neg]]
    exact neg_mem (mul_mem ((le_sup_left : E ≤ E ⊔ ℚ⟮b⟯) ha)
      ((le_sup_right : ℚ⟮b⟯ ≤ E ⊔ ℚ⟮b⟯) hb))
  · have ha0 : a ≠ 0 := fun he ↦ a_im_pos.ne' (by rw [he, zero_im])
    rw [show b = -(Real.sqrt 7 : ℝ) / a from
      (eq_div_iff ha0).mpr (by rw [mul_comm, a_mul_b])]
    exact div_mem (neg_mem ((le_sup_right : ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ ≤ _) h7))
      ((le_sup_left : E ≤ E ⊔ ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯) ha)

/-- The real biquadratic field `ℚ(√2,√7)` has degree four. -/
theorem finrank_adjoin_sqrt_two_sqrt_seven :
    finrank ℚ ↥(ℚ⟮((Real.sqrt 2 : ℝ) : ℂ)⟯ ⊔ ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯) = 4 := by
  have : FiniteDimensional ℚ ℚ⟮((Real.sqrt 2 : ℝ) : ℂ)⟯ :=
    .of_finrank_pos (finrank_adjoin_sqrt_two.symm ▸ two_pos)
  have hs : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 ∈ ℚ⟮((Real.sqrt 2 : ℝ) : ℂ)⟯ := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [IntermediateField.finrank_sup_adjoin_simple_eq_mul_two _ hs
    sqrt_seven_notMem_adjoin_sqrt_two, finrank_adjoin_sqrt_two]

/-- The real elements of the reflexive closure form `ℚ(√2,√7)`. -/
theorem mem_reflexiveClosure_and_im_eq_zero_iff {x : ℂ} :
    x ∈ NumberField.reflexiveClosure E (E.val : E →+* ℂ) ∧ x.im = 0 ↔
      x ∈ ℚ⟮((Real.sqrt 2 : ℝ) : ℂ)⟯ ⊔ ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ := by
  let R := (ofRealAm.restrictScalars ℚ).fieldRange
  let K := ℚ⟮((Real.sqrt 2 : ℝ) : ℂ)⟯ ⊔ ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯
  let L := normalClosure ℚ E ℂ
  have hR {z : ℂ} : z ∈ R ↔ z.im = 0 := by
    refine ⟨?_, fun h ↦ ⟨z.re, Complex.ext (by simp) (by simp [h])⟩⟩
    rintro ⟨r, rfl⟩
    simp
  have hKL : K ≤ L := by
    dsimp only [K, L]
    rw [normalClosure_E]
    refine sup_le ((adjoin_simple_le_iff.mpr sqrt_two_mem_E).trans le_sup_left)
      (adjoin_simple_le_iff.mpr ?_)
    rw [show ((Real.sqrt 7 : ℝ) : ℂ) = -(a * b) by rw [a_mul_b, neg_neg]]
    exact neg_mem (mul_mem ((le_sup_left : E ≤ E ⊔ ℚ⟮b⟯) (mem_adjoin_simple_self ℚ a))
      ((le_sup_right : ℚ⟮b⟯ ≤ E ⊔ ℚ⟮b⟯) (mem_adjoin_simple_self ℚ b)))
  have hKR : K ≤ R := sup_le (adjoin_simple_le_iff.mpr (hR.mpr (ofReal_im _)))
    (adjoin_simple_le_iff.mpr (hR.mpr (ofReal_im _)))
  have hK : finrank ℚ K = 4 := finrank_adjoin_sqrt_two_sqrt_seven
  have h8 : finrank ℚ L = 8 := finrank_normalClosure_E
  have hdiv := finrank_dvd_of_le_right (inf_le_left : L ⊓ R ≤ L)
  have hdiv4 := finrank_dvd_of_le_right (le_inf hKL hKR)
  rw [h8] at hdiv
  rw [hK] at hdiv4
  have hne : finrank ℚ ↥(L ⊓ R) ≠ 8 := by
    intro he
    have heq := eq_of_le_of_finrank_eq (inf_le_left : L ⊓ R ≤ L) (he.trans h8.symm)
    have haR : a ∈ R := (heq ▸ inf_le_right) ((le_normalClosure E)
      (mem_adjoin_simple_self ℚ a))
    exact a_im_pos.ne' (hR.mp haR)
  have hdeg : finrank ℚ ↥(L ⊓ R) = 4 := by
    have := Nat.le_of_dvd (by norm_num : 0 < 8) hdiv
    have := Nat.pos_of_dvd_of_pos hdiv (by norm_num : 0 < 8)
    omega
  have heq : L ⊓ R = K :=
    (eq_of_le_of_finrank_eq (le_inf hKL hKR) (hK.trans hdeg.symm)).symm
  rw [reflexiveClosure_E_eq_normalClosure, ← hR, ← mem_inf, heq]

end TauCeti.NonGaloisQuarticCMType
