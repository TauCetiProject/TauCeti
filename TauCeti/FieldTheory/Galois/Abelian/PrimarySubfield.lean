/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.PGroup
public import TauCeti.FieldTheory.IntermediateField.Lift

/-!
# Primary subfields of abelian Galois extensions

For finite abelian extensions and prime `p`, `le_primarySubfield_iff` identifies
`primarySubfield` as the maximal subextension of `p`-power degree via Mathlib's Galois
correspondence. Its `finrank` is the `ordProj` of the full `finrank`
(`finrank_primarySubfield`). For nonprime `p` or infinite-dimensional extensions it is bottom.
-/

public section

open scoped IsMulCommutative Nat
open IntermediateField

namespace TauCeti

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [IsAbelianGalois K L]

/-- The fixed field of the power map's image with exponent `ordProj[p] (Module.finrank K L)`.
It is bottom if `p` is not prime or `L/K` is infinite-dimensional. -/
noncomputable def primarySubfield (p : ℕ) : IntermediateField K L :=
  fixedField (powMonoidHom (α := Gal(L/K)) (ordProj[p] (Module.finrank K L))).range

/-- The primary subfield is defined by the image of the `ordProj` power map. -/
theorem primarySubfield_def (p : ℕ) :
    primarySubfield K L p =
      fixedField (powMonoidHom (α := Gal(L/K)) (ordProj[p] (Module.finrank K L))).range := (rfl)

variable {K L}

-- Not a simp lemma: it expands membership into a quantified fixed-point condition.
/-- The primary subfield consists of the elements fixed by the indicated powers. -/
theorem mem_primarySubfield_iff {p : ℕ} {x : L} :
    x ∈ primarySubfield K L p ↔ ∀ σ : Gal(L/K), (σ ^ ordProj[p] (Module.finrank K L)) x = x := by
  rw [primarySubfield_def, mem_fixedField_iff]
  simp only [← SetLike.mem_coe, MonoidHom.coe_range, Set.forall_mem_range, powMonoidHom_apply]

-- Not a simp lemma: it expands inclusion into an existential degree condition.
/-- For prime `p`, a subextension of a finite abelian extension lies in the primary subfield
exactly when its degree is a power of `p`. -/
theorem le_primarySubfield_iff [FiniteDimensional K L] {p : ℕ} (hp : p.Prime)
    {E : IntermediateField K L} :
    E ≤ primarySubfield K L p ↔ ∃ n : ℕ, Module.finrank K E = p ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [primarySubfield_def, le_fixedField_iff_le_fixingSubgroup, ← E.restrictNormalHom_ker,
    MonoidHom.range_le_ker_iff, MonoidHom.ext_iff]
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply, powMonoidHom_apply, map_pow]
  rw [← (AlgEquiv.restrictNormalHom_surjective L).forall
    (p := fun τ : Gal(E/K) ↦ τ ^ ordProj[p] (Module.finrank K L) = 1),
    ← IsGalois.card_aut_eq_finrank K E, ← IsPGroup.iff_card]
  refine ⟨fun h σ ↦ ⟨(Module.finrank K L).factorization p, h σ⟩, fun h σ ↦ ?_⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h
  have hd : Nat.card Gal(E/K) ∣ Module.finrank K L := by
    rw [IsGalois.card_aut_eq_finrank]
    exact Module.finrank_dvd_finrank_right K E L
  have hproj : ordProj[p] (Nat.card Gal(E/K)) = Nat.card Gal(E/K) := by
    rw [hn, Nat.ordProj_self_pow hp]
  have hd' := Nat.ordProj_dvd_ordProj_of_dvd Module.finrank_pos.ne' hd p
  rw [hproj] at hd'
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard σ).trans hd')

/-- For prime `p`, the degree above the primary subfield of a finite abelian extension
is not divisible by `p`. -/
theorem not_dvd_finrank_over_primarySubfield [FiniteDimensional K L] {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ Module.finrank (primarySubfield K L p) L := by
  rw [primarySubfield_def, finrank_fixedField_eq_card]
  intro hd
  have hexp : Monoid.exponent
      (powMonoidHom (α := Gal(L/K)) (ordProj[p] (Module.finrank K L))).range ∣
      ordCompl[p] (Module.finrank K L) := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro σ
    obtain ⟨τ, hτ⟩ := MonoidHom.mem_range.mp σ.property
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← hτ, powMonoidHom_apply]
    -- The two successive powers combine to give the full group order.
    rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, ← IsGalois.card_aut_eq_finrank K L]
    exact pow_card_eq_one'
  have hmem := hp.mem_primeFactors' hd
  rw [← Group.primeFactors_exponent_eq_primeFactors_card] at hmem
  exact Nat.not_dvd_ordCompl hp Module.finrank_pos.ne'
    ((Nat.dvd_of_mem_primeFactors hmem).trans hexp)

/-- The `finrank` of the primary subfield is `ordProj[p]` of the full `finrank`. -/
theorem finrank_primarySubfield (p : ℕ) :
    Module.finrank K (primarySubfield K L p) = ordProj[p] (Module.finrank K L) := by
  by_cases hdeg : ordProj[p] (Module.finrank K L) = 1
  · have hsurj : Function.Surjective (powMonoidHom (α := Gal(L/K)) 1) :=
      fun σ ↦ ⟨σ, by rw [powMonoidHom_apply, pow_one]⟩
    rw [primarySubfield_def, hdeg, MonoidHom.range_eq_top_of_surjective _ hsurj,
      InfiniteGalois.fixedField_bot, IntermediateField.finrank_bot]
  have hp : p.Prime := by by_contra hn; exact hdeg (Nat.ordProj_of_not_prime _ _ hn)
  have : FiniteDimensional K L := by
    by_contra hn
    exact hdeg (by simp only [Module.finrank_of_infinite_dimensional hn, Nat.factorization_zero,
      Finsupp.zero_apply, pow_zero])
  obtain ⟨n, hn⟩ := (le_primarySubfield_iff hp).mp (le_refl (primarySubfield K L p))
  rw [← Module.finrank_mul_finrank K (primarySubfield K L p) L,
    Nat.ordProj_mul p Module.finrank_pos.ne' Module.finrank_pos.ne']
  simp only [hn, Nat.ordProj_self_pow hp,
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_finrank_over_primarySubfield hp),
    pow_zero, mul_one]

/-- The primary subfield is always finite over the base. -/
instance finiteDimensional_primarySubfield (p : ℕ) : FiniteDimensional K (primarySubfield K L p) :=
  FiniteDimensional.of_finrank_pos (by rw [finrank_primarySubfield]; exact Nat.ordProj_pos _ _)

/-- The primary subfield is bottom exactly when the primary part of the full `finrank` is one. -/
@[simp] theorem primarySubfield_eq_bot_iff {p : ℕ} :
    primarySubfield K L p = ⊥ ↔ ordProj[p] (Module.finrank K L) = 1 := by
  rw [← finrank_primarySubfield, IntermediateField.finrank_eq_one_iff]

end TauCeti

open TauCeti

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

/-- An embedding into a finite abelian extension maps primary subfields into primary subfields. -/
theorem AlgHom.map_primarySubfield_le [IsAbelianGalois K L] [IsAbelianGalois K M]
    [FiniteDimensional K M] (f : L →ₐ[K] M) (p : ℕ) :
    (primarySubfield K L p).map f ≤ primarySubfield K M p := by
  by_cases hp : p.Prime
  · refine (le_primarySubfield_iff hp).mpr ⟨(Module.finrank K L).factorization p, ?_⟩
    rw [← ((primarySubfield K L p).equivMap f).toLinearEquiv.finrank_eq,
      finrank_primarySubfield]
  · rw [primarySubfield_eq_bot_iff.mpr (Nat.ordProj_of_not_prime _ _ hp), IntermediateField.map_bot]
    exact bot_le

/-- For prime `p`, a subfield lies in the primary layer of a finite abelian intermediate
field exactly when it lies in that field and has `p`-power degree. -/
theorem IntermediateField.le_lift_primarySubfield_iff {E F : IntermediateField K L}
    [FiniteDimensional K F] [IsAbelianGalois K F] {p : ℕ} (hp : p.Prime) :
    E ≤ lift (primarySubfield K F p) ↔ E ≤ F ∧ ∃ n : ℕ, Module.finrank K E = p ^ n := by
  have criterion (h : E ≤ F) : E ≤ lift (primarySubfield K F p) ↔
      ∃ n : ℕ, Module.finrank K E = p ^ n := by
    calc
      E ≤ lift (primarySubfield K F p) ↔ lift (restrict h) ≤ lift (primarySubfield K F p) := by
        rw [lift_restrict]
      _ ↔ _ := by rw [lift_le_lift_iff, le_primarySubfield_iff hp,
        (restrictAlgEquiv h).toLinearEquiv.finrank_eq]
  refine ⟨fun h ↦ ?_, fun ⟨h, hn⟩ ↦ (criterion h).mpr hn⟩
  have hEF := h.trans (lift_le _)
  exact ⟨hEF, (criterion hEF).mp h⟩

/-- Inclusion into a finite abelian intermediate field preserves inclusion of primary layers. -/
theorem IntermediateField.lift_primarySubfield_mono {F G : IntermediateField K L}
    [IsAbelianGalois K F] [IsAbelianGalois K G] [FiniteDimensional K G] (h : F ≤ G) (p : ℕ) :
    lift (primarySubfield K F p) ≤ lift (primarySubfield K G p) := by
  intro x hx
  have hxF := lift_le _ hx
  exact (mem_lift ⟨x, h hxF⟩).mpr <| (inclusion h).map_primarySubfield_le p <|
    (map_mem_map _ _).mpr ((mem_lift ⟨x, hxF⟩).mp hx)
