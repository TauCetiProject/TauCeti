/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.NonGaloisQuartic.DoubleReflex
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Closure
import TauCeti.NumberTheory.LucasSequence.Specializations
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.PrimeDegree
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# The reflexive closure of a non-Galois quartic field

For `E = ℚ(a)`, where `a = i √(3 + √2)` and `b = i √(3 - √2)`, the four CM types have
exactly two reflex fields: `ℚ(a + b)` and `ℚ(a - b)`. Their intersection is `ℚ(√7)`.
Consequently the reflexive closure, defined using the intersection of *all* reflex fields,
is `E ⋅ ℚ(√7) = ℚ(a,b)`, the degree-eight normal closure of `E`.
Its real elements form the biquadratic field `ℚ(√2,√7)`
(`mem_reflexiveClosure_and_im_eq_zero_iff`), the maximal real subfield `E⁺_rflx` of the reflexive
closure, of degree four over `ℚ` (`finrank_rat_maximalRealSubfield_reflexiveClosure`) and two over
the maximal real subfield `E⁺ = ℚ(√2)` of `E`
(`finrank_maximalRealSubfield_E_maximalRealSubfield_reflexiveClosure`).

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

private theorem val_ne_star_ιb : (E.val : E →+* ℂ) ≠ star (ιb : E →+* ℂ) := fun h ↦ by
  have hm : star (ιb : E →+* ℂ) ∈ Φ := h ▸ (by simp)
  simp at hm

/-- The second CM type consists of the inclusion and the conjugate of `ιb`. -/
theorem coe_Ψ : (Ψ : Set (E →+* ℂ)) = {(E.val : E →+* ℂ), star (ιb : E →+* ℂ)} := by
  ext ψ
  rcases ringHom_eq_four ψ with rfl | rfl | rfl | rfl <;>
    simp [mem_Ψ_val, not_mem_Ψ_ιb, val_ne_ιb, val_ne_ιb.symm,
      val_ne_star_ιb, val_ne_star_ιb.symm, Φ.ringHom_star_ne_self,
      (Φ.ringHom_star_ne_self (ιb : E →+* ℂ)).symm]

/-- The second CM type consists of the embeddings sending the generator to `a` or to `-b`. -/
@[simp]
theorem mem_Ψ_iff {ψ : E →+* ℂ} : ψ ∈ Ψ ↔ ψ gen = a ∨ ψ gen = -b := by
  rw [← SetLike.mem_coe, coe_Ψ, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨Or.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h, RingHom.star_apply]),
    Or.imp (fun h ↦ ringHom_ext (by simpa using h))
      (fun h ↦ ringHom_ext (by simpa [RingHom.star_apply] using h))⟩

/-- Every CM type is one of the two choices containing the inclusion, or its complement. -/
theorem cmType_eq_Φ_or_star_Φ_or_Ψ_or_star_Ψ (Ω : CMType E) :
    Ω = Φ ∨ Ω = star Φ ∨ Ω = Ψ ∨ Ω = star Ψ := by
  have ext_choices {Ω₁ Ω₂ : CMType E}
      (hv : (E.val : E →+* ℂ) ∈ Ω₁ ↔ (E.val : E →+* ℂ) ∈ Ω₂)
      (hb : (ιb : E →+* ℂ) ∈ Ω₁ ↔ (ιb : E →+* ℂ) ∈ Ω₂) : Ω₁ = Ω₂ := by
    ext ψ
    rcases ringHom_eq_four ψ with rfl | rfl | rfl | rfl <;> simp_all
  by_cases hv : (E.val : E →+* ℂ) ∈ Ω <;>
    by_cases hb : (ιb : E →+* ℂ) ∈ Ω
  · exact .inl (ext_choices (by simp [hv]) (by simp [hb]))
  · exact .inr (.inr (.inl (ext_choices (by simp [hv])
      (by simpa [hb] using not_mem_Ψ_ιb))))
  · exact .inr (.inr (.inr (ext_choices (by simp [hv])
      (by simpa [hb] using not_mem_Ψ_ιb))))
  · exact .inr (.inl (ext_choices (by simp [hv]) (by simp [hb])))

/-- The type trace for `Ψ` sums the inclusion and the conjugate of `ιb`. -/
@[simp]
theorem typeTrace_Ψ (x : E) : Ψ.typeTrace x = x + conj (ιb x) := by
  rw [CMType.typeTrace_apply, coe_Ψ, finsum_mem_pair val_ne_star_ιb]
  simp [RingHom.star_apply]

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
    have ht (n : ℕ) : Ψ.typeTrace (gen ^ n) = a ^ n + (-b) ^ n := by
      simp [conj_b]
    rw [ht]
    -- `ℚ(a - b)` contains `a + (-b)` and `a (-b) = √7`, hence every power sum `aⁿ + (-b)ⁿ`.
    exact TauCeti.Subring.pow_add_pow_mem
      (by simpa [sub_eq_add_neg] using mem_adjoin_simple_self ℚ (a - b))
      (a_mul_neg_b ▸ sqrt_seven_mem_adjoin_sub) _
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
  have hrel : relfinrank ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ Φ.reflexField = 2 := by
    have := finrank_bot_mul_relfinrank (hle.trans inf_le_left)
    rw [finrank_adjoin_sqrt_seven, finrank_reflexField_Φ] at this
    omega
  refine (TauCeti.IntermediateField.eq_or_eq_of_le_of_le_of_relfinrank_prime
    hle inf_le_left (hrel ▸ Nat.prime_two)).resolve_right fun h ↦ ?_
  exact reflexField_Φ_ne_reflexField_Ψ (eq_of_le_of_finrank_eq (h ▸ inf_le_right)
    (finrank_reflexField_Φ.trans finrank_reflexField_Ψ.symm))

/-- Intersecting the reflex fields of all four CM types gives `ℚ(√7)`. -/
theorem reflexIntersection_E :
    NumberField.reflexIntersection E = ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ := by
  rw [← inf_reflexField_Φ_reflexField_Ψ]
  refine le_antisymm (le_inf (NumberField.reflexIntersection_le_reflexField Φ)
    (NumberField.reflexIntersection_le_reflexField Ψ)) ?_
  rw [NumberField.le_reflexIntersection_iff]
  intro Ω
  rcases cmType_eq_Φ_or_star_Φ_or_Ψ_or_star_Ψ Ω with rfl | rfl | rfl | rfl
  · exact inf_le_left
  · simpa only [CMType.reflexField_star] using
      (inf_le_left : Φ.reflexField ⊓ Ψ.reflexField ≤ Φ.reflexField)
  · exact inf_le_right
  · simpa only [CMType.reflexField_star] using
      (inf_le_right : Φ.reflexField ⊓ Ψ.reflexField ≤ Ψ.reflexField)

/-- The reflexive closure of this quartic field is its degree-eight normal closure. -/
theorem reflexiveClosure_E_eq_normalClosure :
    NumberField.reflexiveClosure E (E.val : E →+* ℂ) = normalClosure ℚ E ℂ := by
  have : NumberField.IsTotallyComplex E := CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  refine le_antisymm (NumberField.reflexiveClosure_le_normalClosure _) ?_
  rw [NumberField.reflexiveClosure_def, AlgHom.toRingHom_toRatAlgHom, fieldRange_val,
    reflexIntersection_E, normalClosure_E]
  refine sup_le le_sup_left (adjoin_simple_le_iff.mpr ?_)
  -- `b = -√7 / a` lies in `E ⋅ ℚ(√7)`.
  have ha0 : a ≠ 0 := fun he ↦ a_im_pos.ne' (by rw [he, zero_im])
  rw [show b = -(Real.sqrt 7 : ℝ) / a from (eq_div_iff ha0).mpr (by rw [mul_comm, a_mul_b])]
  exact div_mem (neg_mem ((le_sup_right : ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯ ≤ _)
    (mem_adjoin_simple_self ℚ _))) ((le_sup_left : E ≤ _) (mem_adjoin_simple_self ℚ a))

/-- The reflexive closure of `E` has degree eight. -/
theorem finrank_reflexiveClosure_E :
    finrank ℚ (NumberField.reflexiveClosure E (E.val : E →+* ℂ)) = 8 := by
  rw [reflexiveClosure_E_eq_normalClosure, finrank_normalClosure_E]

/-- The maximal real subfield `E⁺_rflx = ℚ(√2, √7)` of the reflexive closure has degree four. -/
theorem finrank_rat_maximalRealSubfield_reflexiveClosure :
    finrank ℚ (NumberField.maximalRealSubfield
      (NumberField.reflexiveClosure E (E.val : E →+* ℂ))) = 4 := by
  have h := finrank_mul_finrank ℚ (NumberField.maximalRealSubfield
    (NumberField.reflexiveClosure E (E.val : E →+* ℂ)))
    (NumberField.reflexiveClosure E (E.val : E →+* ℂ))
  rw [finrank_reflexiveClosure_E, Algebra.IsQuadraticExtension.finrank_eq_two
    (NumberField.maximalRealSubfield (NumberField.reflexiveClosure E (E.val : E →+* ℂ)))] at h
  omega

/-- **`[E⁺_rflx : E⁺] = 2`**: the maximal real subfield `ℚ(√2, √7)` of the reflexive closure is
a quadratic extension of the maximal real subfield `E⁺ = ℚ(√2)` of `E`. -/
theorem finrank_maximalRealSubfield_E_maximalRealSubfield_reflexiveClosure :
    finrank (NumberField.maximalRealSubfield E) (NumberField.maximalRealSubfield
      (NumberField.reflexiveClosure E (E.val : E →+* ℂ))) = 2 := by
  have h := finrank_mul_finrank ℚ (NumberField.maximalRealSubfield E)
    (NumberField.maximalRealSubfield (NumberField.reflexiveClosure E (E.val : E →+* ℂ)))
  rw [finrank_rat_maximalRealSubfield_reflexiveClosure, finrank_rat_maximalRealSubfield_E] at h
  omega

/-- The real biquadratic field `ℚ(√2,√7)` has degree four. -/
theorem finrank_adjoin_sqrt_two_sup_adjoin_sqrt_seven :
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
  let K := ℚ⟮((Real.sqrt 2 : ℝ) : ℂ)⟯ ⊔ ℚ⟮((Real.sqrt 7 : ℝ) : ℂ)⟯
  let L := normalClosure ℚ E ℂ
  have hKL : K ≤ L := sup_le ((adjoin_simple_le_iff.mpr sqrt_two_mem_E).trans (le_normalClosure E))
    (adjoin_simple_le_iff.mpr ((le_sup_right.trans sup_E_Estar.le) sqrt_seven_mem_Estar))
  have hKR : K ≤ realField :=
    sup_le (adjoin_simple_le_iff.mpr (mem_realField_iff.mpr (ofReal_im _)))
      (adjoin_simple_le_iff.mpr (mem_realField_iff.mpr (ofReal_im _)))
  -- `L ⊓ ℝ` lies between `K` and `L`, where `[L : ℚ] = 2 [K : ℚ]`, and is not `L` since `a ∉ ℝ`.
  have heq : L ⊓ realField = K := by
    have hrel : relfinrank K L = 2 := by
      have := finrank_bot_mul_relfinrank hKL
      rw [finrank_normalClosure_E, finrank_adjoin_sqrt_two_sup_adjoin_sqrt_seven] at this
      omega
    refine (TauCeti.IntermediateField.eq_or_eq_of_le_of_le_of_relfinrank_prime
      (le_inf hKL hKR) inf_le_left (hrel ▸ Nat.prime_two)).resolve_right
        fun h ↦ a_im_pos.ne' (mem_realField_iff.mp ?_)
    exact (h ▸ inf_le_right : L ≤ realField) ((le_normalClosure E) (mem_adjoin_simple_self ℚ a))
  rw [reflexiveClosure_E_eq_normalClosure, ← mem_realField_iff, ← mem_inf, heq]

end TauCeti.NonGaloisQuarticCMType
