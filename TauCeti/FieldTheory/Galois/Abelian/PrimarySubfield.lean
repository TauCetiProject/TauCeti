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
(`finrank_primarySubfield`), so `primarySubfield_eq_bot_iff_not_dvd` detects when it is bottom
by divisibility of the finite extension degree. For nonprime `p` or infinite-dimensional
extensions it is bottom.
`AlgHom.map_primarySubfield_eq_inf` and `IntermediateField.lift_primarySubfield_eq_inf`
describe restriction to subextensions using Mathlib's intermediate-field maps.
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
  let f := powMonoidHom (α := Gal(L/K)) (ordProj[p] (Module.finrank K L))
  have hexp : Monoid.exponent f.range ∣ ordCompl[p] (Module.finrank K L) := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    rw [f.rangeRestrict_surjective.forall
      (p := fun σ ↦ σ ^ ordCompl[p] (Module.finrank K L) = 1)]
    intro τ
    apply Subtype.ext
    have hτ : (f.rangeRestrict τ : Gal(L/K)) =
        τ ^ ordProj[p] (Module.finrank K L) := MonoidHom.coe_rangeRestrict _ _
    rw [Subgroup.coe_pow, Subgroup.coe_one, hτ]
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

/-- The primary subfield is bottom exactly when `ordProj[p] (Module.finrank K L) = 1`. -/
@[simp] theorem primarySubfield_eq_bot_iff {p : ℕ} :
    primarySubfield K L p = ⊥ ↔ ordProj[p] (Module.finrank K L) = 1 := by
  rw [← finrank_primarySubfield, IntermediateField.finrank_eq_one_iff]

/-- For prime `p`, the primary subfield is bottom exactly when `p` does not divide the
finite extension degree. -/
theorem primarySubfield_eq_bot_iff_not_dvd [FiniteDimensional K L] {p : ℕ} (hp : p.Prime) :
    primarySubfield K L p = ⊥ ↔ ¬ p ∣ Module.finrank K L := by
  rw [primarySubfield_eq_bot_iff, pow_eq_one_iff_right hp.ne_one,
    Nat.factorization_eq_zero_iff]
  simp only [hp, Module.finrank_pos.ne', not_true_eq_false, or_false, false_or]

end TauCeti

open TauCeti

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

/-- In a finite abelian extension, the image of the source primary subfield is the intersection
of the embedding's range with the target primary subfield. The source inherits abelian Galoisness
along the embedding. -/
theorem AlgHom.map_primarySubfield_eq_inf [IsAbelianGalois K M]
    [FiniteDimensional K M] (f : L →ₐ[K] M) (p : ℕ) :
    (@primarySubfield K L _ _ _ (IsAbelianGalois.of_algHom f) p).map f =
      f.fieldRange ⊓ primarySubfield K M p := by
  have := IsAbelianGalois.of_algHom f
  by_cases hp : p.Prime
  · have hrange : (primarySubfield K L p).map f ≤ f.fieldRange :=
      map_top f ▸ IntermediateField.map_mono f le_top
    refine le_antisymm (le_inf hrange ?_) ?_
    · refine (le_primarySubfield_iff hp).mpr ⟨(Module.finrank K L).factorization p, ?_⟩
      rw [← ((primarySubfield K L p).equivMap f).toLinearEquiv.finrank_eq,
        finrank_primarySubfield]
    · let E := (primarySubfield K M p).comap f
      have hmap : E.map f = f.fieldRange ⊓ primarySubfield K M p :=
        (map_comap_eq f _).trans (inf_comm _ _)
      rw [← hmap]
      apply IntermediateField.map_mono f
      have := FiniteDimensional.of_injective f.toLinearMap f.injective
      apply (le_primarySubfield_iff hp).mpr
      have hle : E.map f ≤ primarySubfield K M p := hmap.symm ▸ inf_le_right
      have hd := finrank_dvd_of_le_right hle
      rw [← (E.equivMap f).toLinearEquiv.finrank_eq, finrank_primarySubfield] at hd
      obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨n, hn⟩
  · have hL : primarySubfield K L p = ⊥ :=
      primarySubfield_eq_bot_iff.mpr (Nat.ordProj_of_not_prime _ _ hp)
    have hM : primarySubfield K M p = ⊥ :=
      primarySubfield_eq_bot_iff.mpr (Nat.ordProj_of_not_prime _ _ hp)
    rw [hL, hM, IntermediateField.map_bot, inf_bot_eq]

/-- An embedding into a finite abelian extension maps primary subfields into primary subfields. -/
theorem AlgHom.map_primarySubfield_le [IsAbelianGalois K M]
    [FiniteDimensional K M] (f : L →ₐ[K] M) (p : ℕ) :
    (@primarySubfield K L _ _ _ (IsAbelianGalois.of_algHom f) p).map f ≤ primarySubfield K M p := by
  rw [f.map_primarySubfield_eq_inf p]
  exact inf_le_right

/-- For prime `p`, a subfield lies in the primary layer of a finite abelian intermediate
field exactly when it lies in that field and has `p`-power degree. -/
theorem IntermediateField.le_lift_primarySubfield_iff (E : IntermediateField K L)
    {F : IntermediateField K L}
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

/-- The primary layer of an intermediate field is its intersection with the primary layer
of a finite abelian intermediate field containing it. -/
theorem IntermediateField.lift_primarySubfield_eq_inf (F : IntermediateField K L)
    {G : IntermediateField K L}
    [IsAbelianGalois K G] [FiniteDimensional K G] (h : F ≤ G) (p : ℕ) :
    lift (@primarySubfield K F _ _ _ (IsAbelianGalois.of_algHom (inclusion h)) p) =
      F ⊓ lift (primarySubfield K G p) := by
  have hcomp : G.val.comp (inclusion h) = F.val := by
    ext x
    exact coe_inclusion h x
  have hmap := congrArg (fun E : IntermediateField K G ↦ E.map G.val)
    ((inclusion h).map_primarySubfield_eq_inf p)
  -- These maps along the subtype embeddings are the lifts to the ambient field.
  simp only [map_map, map_inf, AlgHom.map_fieldRange, hcomp, fieldRange_val] at hmap
  exact hmap

/-- Inclusion into a finite abelian intermediate field preserves inclusion of primary layers. -/
theorem IntermediateField.lift_primarySubfield_mono (F : IntermediateField K L)
    {G : IntermediateField K L}
    [IsAbelianGalois K G] [FiniteDimensional K G] (h : F ≤ G) (p : ℕ) :
    lift (@primarySubfield K F _ _ _ (IsAbelianGalois.of_algHom (inclusion h)) p) ≤
      lift (primarySubfield K G p) := by
  rw [F.lift_primarySubfield_eq_inf h p]
  exact inf_le_right
