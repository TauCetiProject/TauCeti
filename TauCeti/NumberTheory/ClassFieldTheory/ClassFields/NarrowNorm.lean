/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.RelNorm
import TauCeti.NumberTheory.NumberField.Ideal.CompositumArtinMap
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula
public import TauCeti.FieldTheory.Galois.Basic

/-!
# Norms to the narrow class group

Under narrow Artin reciprocity the norm image corresponds to the intersection of the
extension with the narrow Hilbert class field. We use the compositum formula for the
ideal Artin map, as in the proof of Proposition 9.5.2 of Andreatta, Goren, Howard and
Madapusi Pera, *Faltings heights of abelian varieties with complex multiplication*.

* `fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm` identifies this fixed field
  for every extension. In prime degree a ramified finite prime forces surjectivity.
* `range_relNormToNarrow_eq_ker_quadraticCharacter` gives the character kernel for a totally
  complex quadratic extension unramified at finite primes. The index is two by
  `ClassGroup.range_relNormToNarrow` and `index_range_narrowClassGroup_relNorm_of_unramified`.
* `even_finrank_of_unramified_of_isTotallyComplex` gives the parity obstruction in that case.
-/

public section

open NumberField IntermediateField IsDedekindDomain
open scoped NumberField nonZeroDivisors

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields NumberFieldArithmetic

variable {K L H M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
  [Field M] [NumberField M] [Algebra K M] [Algebra L M] [Algebra H M]
  [IsScalarTower K L M] [IsScalarTower K H M] [IsGalois L M]

/-- For an abelian extension unramified at finite primes, the narrow Artin symbols of norms
are precisely the restrictions of automorphisms of the compositum over the source field. -/
theorem range_rayClassArtinMap_comp_narrowEquiv_symm_comp_relNorm
    (h : IsAdmissibleModulus K H (narrowModulus K))
    (hinj : Function.Injective (restrictRestrictAlgEquivMapHom K H L M)) :
    ((rayClassArtinMap _ h).comp (narrowEquivNarrowClassGroup.symm.toMonoidHom.comp
      (NarrowClassGroup.relNorm K (L := L)))).range =
        (restrictRestrictAlgEquivMapHom K H L M).range := by
  have : IsMulCommutative Gal(M/L) :=
    ⟨⟨fun σ τ ↦ (algEquiv_commute_of_isAbelianGalois _ _).of_map hinj⟩⟩
  have : IsAbelianGalois L M := ⟨⟩
  have hs : ∀ w : HeightOneSpectrum (𝓞 L),
      w.under (𝓞 K) ∈ (narrowModulus K).support → w ∈ (narrowModulus L).support := by simp
  have hM : IsAdmissibleModulus L M (narrowModulus L) :=
    isAdmissibleModulus_narrowModulus_iff.mpr fun w ↦
      isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj h.isUnramifiedAway hs
        (w.under (𝓞 L)) (by simp) w.asIdeal
  have heq : (rayClassArtinMap _ h).comp (narrowEquivNarrowClassGroup.symm.toMonoidHom.comp
      (NarrowClassGroup.relNorm K (L := L))) =
      (restrictRestrictAlgEquivMapHom K H L M).comp
        ((rayClassArtinMap _ hM).comp narrowEquivNarrowClassGroup.symm.toMonoidHom) := by
    refine MonoidHom.ext fun c ↦ NarrowClassGroup.induction (fun I ↦ ?_) c
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, NarrowClassGroup.relNorm_mk,
      narrowEquivNarrowClassGroup_symm_mk, rayClassArtinMap_rayClassMk]
    rw [restrictRestrictAlgEquivMapHom_artinHomAway hinj algEquiv_commute_of_isAbelianGalois
      h.isUnramifiedAway hs]
    congr 1
    exact Subtype.ext (by rw [coe_idealsAwayRelNorm, idealsPrimeToEquiv_symm_apply,
      idealsPrimeToEquiv_symm_apply])
  rw [heq, MonoidHom.range_comp, MonoidHom.range_comp_of_surjective _ _
    narrowEquivNarrowClassGroup.symm.surjective, MonoidHom.range_eq_top.mpr
      (rayClassArtinMap_surjective hM), Subgroup.map_top]

/-- Under the narrow Artin isomorphism, the subgroup of norms fixes exactly the
intersection of the narrow Hilbert class field with the given extension. -/
theorem fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm
    (ι : L →ₐ[K] SeparableClosure K) :
    fixedField ((narrowHilbertClassArtinEquiv K).toMonoidHom.comp
      (NarrowClassGroup.relNorm K (L := L))).range =
      ι.fieldRange.comap (narrowHilbertClassField K).val := by
  let H := narrowHilbertClassField K
  let M := ι.fieldRange ⊔ H
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField M := NumberField.of_module_finite K M
  let i : L →ₐ[K] M := (inclusion (show ι.fieldRange ≤ M from le_sup_left)).comp
    ι.equivFieldRange.toAlgHom
  let j : H →ₐ[K] M := inclusion le_sup_right
  let : Algebra L M := i.toRingHom.toAlgebra
  let : Algebra H M := j.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : IsScalarTower K H M := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  -- Both inclusions into the supremum reduce to the original maps after projection.
  have hi : M.val.comp i = ι := rfl
  have hj : M.val.comp j = H.val := rfl
  have hs : i.fieldRange ⊔ j.fieldRange = ⊤ := by
    apply map_injective M.val
    rw [IntermediateField.map_sup, AlgHom.fieldRange_eq_map i, AlgHom.fieldRange_eq_map j]
    rw [map_map, map_map, hi, hj]
    simp only [IntermediateField.map_top, fieldRange_val, M]
  have : IsGalois K j.fieldRange := IsGalois.of_algEquiv j.equivFieldRange
  have : IsGalois i.fieldRange M := IsGalois.sup_right _ _ (sup_comm .. |>.trans hs)
  have : IsGalois L M := IsGalois.of_equiv_equiv (f := i.equivFieldRange.symm.toRingEquiv)
    (g := RingEquiv.refl M) (RingHom.ext fun x ↦ congrArg Subtype.val
      (i.equivFieldRange.apply_symm_apply x))
  have hinj := restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top
    (F := K) (K := L) (H := H) (L := M) hs
  have heq : (narrowHilbertClassArtinEquiv K).toMonoidHom =
      (rayClassArtinMap _ (isAdmissibleModulus_rayClassField (narrowModulus K))).comp
        narrowEquivNarrowClassGroup.symm.toMonoidHom := by
    ext c
    obtain ⟨a, rfl⟩ := narrowEquivNarrowClassGroup.surjective c
    simp [rayClassArtinEquiv_apply]
  rw [heq, MonoidHom.comp_assoc, range_rayClassArtinMap_comp_narrowEquiv_symm_comp_relNorm _ hinj,
    fixedField_range_restrictRestrictAlgEquivMapHom]
  ext x
  rw [mem_comap, mem_comap, AlgHom.mem_fieldRange, AlgHom.mem_fieldRange]
  -- The chosen algebra maps are i and j, so projection gives ι y and H.val x.
  exact exists_congr fun y ↦ M.val.injective.eq_iff.symm

/-- The index of the norm image on narrow classes is the degree of the largest abelian
subextension unramified at every finite prime. -/
theorem index_range_narrowClassGroup_relNorm (ι : L →ₐ[K] SeparableClosure K) :
    (NarrowClassGroup.relNorm K (L := L)).range.index =
      Module.finrank K ((narrowHilbertClassField K).comap ι) := by
  have he := ((narrowHilbertClassField K).comap ι).equivMap ι
  have he' := (ι.fieldRange.comap (narrowHilbertClassField K).val).equivMap
    (narrowHilbertClassField K).val
  have h := he.toLinearEquiv.finrank_eq
  have h' := he'.toLinearEquiv.finrank_eq
  rw [map_comap_eq] at h
  rw [map_comap_eq, fieldRange_val, inf_comm] at h'
  rw [h, ← h', ← fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm ι,
    finrank_eq_fixingSubgroup_index, _root_.IntermediateField.fixingSubgroup_fixedField,
    MonoidHom.range_comp,
    Subgroup.index_map_of_bijective (narrowHilbertClassArtinEquiv K).bijective]

/-- For an extension unramified at all finite places, the norm image on narrow classes
is the kernel of restriction of the narrow Artin symbol to the extension. -/
theorem range_narrowClassGroup_relNorm_eq_ker [Normal K L]
    (j : L →ₐ[K] narrowHilbertClassField K) :
    (NarrowClassGroup.relNorm K (L := L)).range =
      (j.restrictNormalHom.comp (narrowHilbertClassArtinEquiv K).toMonoidHom).ker := by
  have h := fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm
    ((narrowHilbertClassField K).val.comp j)
  rw [AlgHom.fieldRange_eq_map, ← map_map, comap_map, IntermediateField.map_top] at h
  have he := congrArg fixingSubgroup h
  rw [_root_.IntermediateField.fixingSubgroup_fixedField, MonoidHom.range_comp,
    ← AlgHom.ker_restrictNormalHom] at he
  rw [← MonoidHom.comap_ker, ← he, Subgroup.comap_map_eq_self_of_injective
    (narrowHilbertClassArtinEquiv K).injective]

/-- In a prime-degree extension ramified at a finite prime, the norm on narrow classes is
surjective. -/
theorem surjective_narrowClassGroup_relNorm_of_ramified
    (hp : (Module.finrank K L).Prime)
    (hram : ∃ w : HeightOneSpectrum (𝓞 L), ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Function.Surjective (NarrowClassGroup.relNorm K (L := L)) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have := isSimpleOrder_of_finrank_prime K L hp
  rw [← MonoidHom.range_eq_top, ← Subgroup.index_eq_one, index_range_narrowClassGroup_relNorm ι,
    IntermediateField.finrank_eq_one_iff]
  refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun h ↦ ?_
  obtain ⟨w, hw⟩ := hram
  have hle := comap_eq_top_iff.mp h
  let j := (inclusion hle).comp ι.equivFieldRange.toAlgHom
  let : Algebra L (narrowHilbertClassField K) := j.toRingHom.toAlgebra
  have : IsScalarTower K L (narrowHilbertClassField K) :=
    .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have := IsAbelianGalois.tower_bot K L (narrowHilbertClassField K)
  exact hw ((fieldRange_le_narrowHilbertClassField_iff ι).mp hle w)

/-- For an abelian extension unramified at finite primes, the index of the narrow norm
image equals the degree, including when real places ramify. -/
theorem index_range_narrowClassGroup_relNorm_of_unramified [IsAbelianGalois K L]
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    (NarrowClassGroup.relNorm K (L := L)).range.index = Module.finrank K L := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [index_range_narrowClassGroup_relNorm ι,
    comap_eq_top_iff.mpr ((fieldRange_le_narrowHilbertClassField_iff ι).mpr hur), finrank_top']

/-- For an abelian extension unramified at finite places, an element
of the narrow class group is a norm of a narrow ideal class exactly when its
ray-class Artin symbol is trivial. -/
theorem range_narrowClassGroup_relNorm_eq_ker_rayClassArtinMap
    [IsAbelianGalois K L]
    (h : IsAdmissibleModulus K L (narrowModulus K)) :
    (NarrowClassGroup.relNorm K (L := L)).range =
      ((rayClassArtinMap _ h).comp narrowEquivNarrowClassGroup.symm.toMonoidHom).ker := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hle := (isAdmissibleModulus_iff_le_rayClassField _ ι).mp h
  let j := (inclusion hle).comp ι.equivFieldRange.toAlgHom
  rw [range_narrowClassGroup_relNorm_eq_ker j]
  congr 1
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨a, rfl⟩ := narrowEquivNarrowClassGroup.surjective c
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup, rayClassArtinEquiv_apply,
    MulEquiv.symm_apply_apply]
  simpa only [classMap_refl, MonoidHom.id_apply] using
    algHom_restrictNormalHom_rayClassArtinMap (Modulus.dvd_refl _) h
      (isAdmissibleModulus_rayClassField _) j a

/-- For an abelian extension unramified at finite primes, the narrow class of a prime
ideal is a norm precisely when the prime splits completely. -/
theorem narrowEquivNarrowClassGroup_idealClass_mem_range_relNorm_iff [IsAbelianGalois K L]
    (h : IsAdmissibleModulus K L (narrowModulus K))
    (I : integralIdealsPrimeTo (narrowModulus K)) [(I : Ideal (𝓞 K)).IsMaximal] :
    narrowEquivNarrowClassGroup (idealClass _ I) ∈ (NarrowClassGroup.relNorm K (L := L)).range ↔
      ((I : Ideal (𝓞 K)).primesOver (𝓞 L)).ncard = Module.finrank K L := by
  rw [range_narrowClassGroup_relNorm_eq_ker_rayClassArtinMap h, MonoidHom.mem_ker,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact (ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one h I).symm

/-- For a totally complex quadratic extension inside the narrow Hilbert class field,
the image of the ordinary class group is the kernel of the quadratic character obtained
by restricting the narrow Artin symbol. -/
theorem range_relNormToNarrow_eq_ker_quadraticCharacter [IsTotallyComplex L]
    [Algebra.IsQuadraticExtension K L] (j : L →ₐ[K] narrowHilbertClassField K) :
    (ClassGroup.relNormToNarrow K (L := L)).range =
      ((Algebra.IsQuadraticExtension.quadraticCharacter K L).comp
        (j.restrictNormalHom.comp (narrowHilbertClassArtinEquiv K).toMonoidHom)).ker := by
  rw [ClassGroup.range_relNormToNarrow, range_narrowClassGroup_relNorm_eq_ker j]
  ext c
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply,
    Algebra.IsQuadraticExtension.quadraticCharacter_eq_one_iff]

open Algebra.IsQuadraticExtension in
/-- The quadratic character of the restricted narrow Artin symbol takes value one at
split primes and minus one at inert primes. -/
theorem quadraticCharacter_restrictNormalHom_narrowHilbertClassArtinEquiv_idealClass
    [Algebra.IsQuadraticExtension K L] (j : L →ₐ[K] narrowHilbertClassField K)
    (I : integralIdealsPrimeTo (narrowModulus K)) [(I : Ideal (𝓞 K)).IsMaximal] :
    quadraticCharacter K L (j.restrictNormalHom
      (narrowHilbertClassArtinEquiv K (narrowEquivNarrowClassGroup (idealClass _ I)))) =
      if ((I : Ideal (𝓞 K)).primesOver (𝓞 L)).ncard = 2 then 1 else -1 := by
  have h : IsAdmissibleModulus K L (narrowModulus K) :=
    (isAdmissibleModulus_iff_le_rayClassField _ ((narrowHilbertClassField K).val.comp j)).mpr
      (fun _ ⟨x, hx⟩ ↦ hx ▸ (j x).property)
  have he := narrowEquivNarrowClassGroup_idealClass_mem_range_relNorm_iff h I
  rw [range_narrowClassGroup_relNorm_eq_ker j, MonoidHom.mem_ker, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, finrank_eq_two K L] at he
  split
  · exact (quadraticCharacter_eq_one_iff K L).mpr (he.mpr ‹_›)
  · exact (quadraticCharacter_eq_neg_one_iff K L).mpr (he.not.mpr ‹_›)

open InfinitePlace Algebra.IsQuadraticExtension in
/-- If a totally complex quadratic extension is unramified at all finite places, the
absolute degree of the base is even. This is the parity obstruction of Andreatta, Goren,
Howard and Madapusi Pera, Lemma 9.5.4, allowing complex places of the base. -/
theorem even_finrank_of_unramified_of_isTotallyComplex
    [Algebra.IsQuadraticExtension K L] [IsTotallyComplex L]
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Even (Module.finrank ℚ K) := by
  classical
  have h := finprod_localArtinAt_mul_prod_infiniteLocalArtinAt_eq_one K L (-1)
  -- At every finite place, −1 is a unit.
  have hf (v : HeightOneSpectrum (𝓞 K)) : localArtinAt K L v
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (-1)) = 1 := by
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    have := hur w
    apply localArtinAt_eq_one_of_normalizedValuation_eq_one _ w
    simp
  rw [finprod_eq_one_of_forall_eq_one hf, one_mul] at h
  let χ := Group.Abelianization.lift (quadraticCharacter K L)
  -- Every real place contributes the nontrivial automorphism.
  have hi (v : InfinitePlace K) : χ (infiniteLocalArtinAt K L v
      (Units.map (algebraMap K v.Completion).toMonoidHom (-1))) =
        if v.IsReal then -1 else 1 := by
    split_ifs with hv
    · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
      have hw : w.IsRamified K := isRamified_iff.mpr ⟨IsTotallyComplex.isComplex w, hv⟩
      rw [infiniteLocalArtinAt_eq_complexConjugationAt _ w hw (by simp)]
      exact (Group.Abelianization.lift_apply_of _ _).trans
        ((quadraticCharacter_eq_neg_one_iff K L).mpr
          (NumberField.complexConjugationAt_ne_one K w hw))
    · rw [infiniteLocalArtinAt_eq_one_of_isComplex (not_isReal_iff_isComplex.mp hv), map_one]
  have hχ := congrArg χ h
  rw [map_prod, map_one] at hχ
  simp only [hi, ← Finset.prod_filter, Finset.prod_const, ← Fintype.card_subtype] at hχ
  rw [← card_add_two_mul_card_eq_rank]
  exact ((neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hχ).add (even_two_mul _)

end TauCeti.ClassFieldTheory
