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
public import TauCeti.FieldTheory.Galois.Basic

/-!
# Norms to the narrow class group

Under narrow Artin reciprocity the norm image corresponds to the intersection of the
extension with the narrow Hilbert class field. We use the compositum formula for the
ideal Artin map, as in the proof of Proposition 9.5.2 of Andreatta, Goren, Howard and
Madapusi Pera, *Faltings heights of abelian varieties with complex multiplication*.

* `AlgHom.fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm` identifies this fixed field
  for every extension. If there are no proper intermediate fields, ramification at a
  finite prime forces surjectivity.
* `AlgHom.range_narrowClassGroup_relNorm_eq_bot_iff` shows that the norm image on narrow
  classes is trivial exactly when the extension contains the narrow Hilbert class field.
* `AlgHom.range_relNormToNarrow_eq_ker_quadraticCharacter` gives the character kernel for a totally
  complex quadratic extension unramified at finite primes. The index is two by
  `ClassGroup.range_relNormToNarrow` and `index_range_narrowClassGroup_relNorm_of_unramified`.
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
theorem range_rayClassArtinMap_comp_narrowEquivNarrowClassGroup_symm_comp_relNorm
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
theorem _root_.AlgHom.fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm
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
  have : IsScalarTower K L M := IsScalarTower.of_algHom i
  have : IsScalarTower K H M := IsScalarTower.of_algHom j
  -- Both inclusions into the supremum reduce to the original maps after projection.
  have hi : M.val.comp i = ι := rfl
  have hj : M.val.comp j = H.val := rfl
  have hs : i.fieldRange ⊔ j.fieldRange = ⊤ := by
    apply map_injective M.val
    rw [IntermediateField.map_sup, AlgHom.map_fieldRange, AlgHom.map_fieldRange, hi, hj]
    simp only [IntermediateField.map_top, fieldRange_val, M]
  have : IsGalois L M := .tower_top_of_fieldRange_sup_fieldRange_eq_top (F := K) (H := H) hs
  have hinj := restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top
    (F := K) (K := L) (H := H) (L := M) hs
  have heq : (narrowHilbertClassArtinEquiv K).toMonoidHom =
      (rayClassArtinMap _ (isAdmissibleModulus_rayClassField (narrowModulus K))).comp
        narrowEquivNarrowClassGroup.symm.toMonoidHom := by
    ext c
    obtain ⟨a, rfl⟩ := narrowEquivNarrowClassGroup.surjective c
    simp [rayClassArtinEquiv_apply]
  rw [heq, MonoidHom.comp_assoc,
    range_rayClassArtinMap_comp_narrowEquivNarrowClassGroup_symm_comp_relNorm _ hinj,
    fixedField_range_restrictRestrictAlgEquivMapHom]
  ext x
  rw [mem_comap, mem_comap, AlgHom.mem_fieldRange, AlgHom.mem_fieldRange]
  -- The chosen algebra maps are i and j, so projection gives ι y and H.val x.
  exact exists_congr fun y ↦ M.val.injective.eq_iff.symm

/-- The index of the norm image on narrow classes is the degree of the largest abelian
subextension unramified at every finite prime. -/
theorem _root_.AlgHom.index_range_narrowClassGroup_relNorm
    (ι : L →ₐ[K] SeparableClosure K) :
    (NarrowClassGroup.relNorm K (L := L)).range.index =
      Module.finrank K ((narrowHilbertClassField K).comap ι) := by
  have he := ((narrowHilbertClassField K).comap ι).equivMap ι
  have he' := (ι.fieldRange.comap (narrowHilbertClassField K).val).equivMap
    (narrowHilbertClassField K).val
  have h := he.toLinearEquiv.finrank_eq
  have h' := he'.toLinearEquiv.finrank_eq
  rw [map_comap_eq] at h
  rw [map_comap_val] at h'
  rw [h, ← h', ← ι.fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm,
    finrank_eq_fixingSubgroup_index, _root_.IntermediateField.fixingSubgroup_fixedField,
    MonoidHom.range_comp,
    Subgroup.index_map_of_bijective (narrowHilbertClassArtinEquiv K).bijective]

/-- For an extension embedded by `j` in the narrow Hilbert class field, the norm image
on narrow classes is the kernel of restriction of the narrow Artin symbol to `L`. -/
theorem _root_.AlgHom.range_narrowClassGroup_relNorm_eq_ker [Normal K L]
    (j : L →ₐ[K] narrowHilbertClassField K) :
    (NarrowClassGroup.relNorm K (L := L)).range =
      (j.restrictNormalHom.comp (narrowHilbertClassArtinEquiv K).toMonoidHom).ker := by
  have h := AlgHom.fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm
    ((narrowHilbertClassField K).val.comp j)
  rw [← AlgHom.map_fieldRange, comap_map] at h
  have he := congrArg fixingSubgroup h
  rw [_root_.IntermediateField.fixingSubgroup_fixedField, MonoidHom.range_comp,
    ← AlgHom.ker_restrictNormalHom] at he
  rw [← MonoidHom.comap_ker, ← he, Subgroup.comap_map_eq_self_of_injective
    (narrowHilbertClassArtinEquiv K).injective]

/-- Every narrow ideal class of `L` has trivial norm in the narrow class group of `K` exactly
when `L` contains the narrow Hilbert class field of `K`. -/
theorem _root_.AlgHom.range_narrowClassGroup_relNorm_eq_bot_iff
    (ι : L →ₐ[K] SeparableClosure K) :
    (NarrowClassGroup.relNorm K (L := L)).range = ⊥ ↔
      narrowHilbertClassField K ≤ ι.fieldRange := by
  have h := ι.fixedField_range_narrowHilbertClassArtinEquiv_comp_relNorm
  rw [MonoidHom.range_comp] at h
  rw [← Subgroup.map_eq_bot_iff_of_injective (f := (narrowHilbertClassArtinEquiv K).toMonoidHom) _
    (narrowHilbertClassArtinEquiv K).injective]
  constructor
  · intro hbot
    rw [hbot, fixedField_bot] at h
    simpa using comap_eq_top_iff.mp h.symm
  · intro hle
    have := congrArg fixingSubgroup h
    rwa [_root_.IntermediateField.fixingSubgroup_fixedField,
      comap_eq_top_iff.mpr (by simpa using hle), fixingSubgroup_top] at this

/-- If there are no proper intermediate fields and a finite prime ramifies, the norm
on narrow classes is surjective. -/
theorem narrowClassGroup_relNorm_surjective_of_isSimpleOrder_of_ramified
    [IsSimpleOrder (IntermediateField K L)]
    (hram : ∃ w : HeightOneSpectrum (𝓞 L), ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Function.Surjective (NarrowClassGroup.relNorm K (L := L)) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [← MonoidHom.range_eq_top, ← Subgroup.index_eq_one, ι.index_range_narrowClassGroup_relNorm,
    IntermediateField.finrank_eq_one_iff]
  refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun h ↦ ?_
  obtain ⟨w, hw⟩ := hram
  have hle := comap_eq_top_iff.mp h
  let j := (inclusion hle).comp ι.equivFieldRange.toAlgHom
  have := IsAbelianGalois.of_algHom j
  exact hw ((fieldRange_le_narrowHilbertClassField_iff ι).mp hle w)

/-- In a prime-degree extension ramified at a finite prime, the norm on narrow classes is
surjective. -/
theorem narrowClassGroup_relNorm_surjective_of_finrank_prime_of_ramified
    (hp : (Module.finrank K L).Prime)
    (hram : ∃ w : HeightOneSpectrum (𝓞 L), ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Function.Surjective (NarrowClassGroup.relNorm K (L := L)) := by
  have := isSimpleOrder_of_finrank_prime K L hp
  exact narrowClassGroup_relNorm_surjective_of_isSimpleOrder_of_ramified hram

/-- For an abelian extension unramified at finite primes, the index of the narrow norm
image equals the degree, including when real places ramify. -/
theorem index_range_narrowClassGroup_relNorm_of_unramified [IsAbelianGalois K L]
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    (NarrowClassGroup.relNorm K (L := L)).range.index = Module.finrank K L := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [ι.index_range_narrowClassGroup_relNorm,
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
  rw [j.range_narrowClassGroup_relNorm_eq_ker]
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

/-- For a quadratic extension inside the narrow Hilbert class field, the narrow norm
image is the kernel of the quadratic character of the restricted narrow Artin symbol. -/
theorem _root_.AlgHom.range_narrowClassGroup_relNorm_eq_ker_quadraticCharacter
    [Algebra.IsQuadraticExtension K L] (j : L →ₐ[K] narrowHilbertClassField K) :
    (NarrowClassGroup.relNorm K (L := L)).range =
      ((Algebra.IsQuadraticExtension.quadraticCharacter K L).comp
        (j.restrictNormalHom.comp (narrowHilbertClassArtinEquiv K).toMonoidHom)).ker := by
  rw [j.range_narrowClassGroup_relNorm_eq_ker]
  ext c
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply,
    Algebra.IsQuadraticExtension.quadraticCharacter_eq_one_iff]

/-- For a totally complex quadratic extension inside the narrow Hilbert class field,
the image of the ordinary class group is the kernel of the quadratic character obtained
by restricting the narrow Artin symbol. -/
theorem _root_.AlgHom.range_relNormToNarrow_eq_ker_quadraticCharacter [IsTotallyComplex L]
    [Algebra.IsQuadraticExtension K L] (j : L →ₐ[K] narrowHilbertClassField K) :
    (ClassGroup.relNormToNarrow K (L := L)).range =
      ((Algebra.IsQuadraticExtension.quadraticCharacter K L).comp
        (j.restrictNormalHom.comp (narrowHilbertClassArtinEquiv K).toMonoidHom)).ker := by
  rw [ClassGroup.range_relNormToNarrow, j.range_narrowClassGroup_relNorm_eq_ker_quadraticCharacter]

open Algebra.IsQuadraticExtension in
/-- The quadratic character of the restricted narrow Artin symbol takes value one at
split primes and minus one at inert primes. -/
theorem _root_.AlgHom.quadraticCharacter_restrictNormalHom_narrowHilbertClassArtinEquiv_idealClass
    [Algebra.IsQuadraticExtension K L] (j : L →ₐ[K] narrowHilbertClassField K)
    (I : integralIdealsPrimeTo (narrowModulus K)) [(I : Ideal (𝓞 K)).IsMaximal] :
    quadraticCharacter K L (j.restrictNormalHom
      (narrowHilbertClassArtinEquiv K (narrowEquivNarrowClassGroup (idealClass _ I)))) =
      if ((I : Ideal (𝓞 K)).primesOver (𝓞 L)).ncard = 2 then 1 else -1 := by
  have h : IsAdmissibleModulus K L (narrowModulus K) :=
    (isAdmissibleModulus_iff_le_rayClassField _ ((narrowHilbertClassField K).val.comp j)).mpr
      (fun _ ⟨x, hx⟩ ↦ hx ▸ (j x).property)
  have he := narrowEquivNarrowClassGroup_idealClass_mem_range_relNorm_iff h I
  rw [j.range_narrowClassGroup_relNorm_eq_ker, MonoidHom.mem_ker, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, finrank_eq_two K L] at he
  split
  · exact (quadraticCharacter_eq_one_iff K L).mpr (he.mpr ‹_›)
  · exact (quadraticCharacter_eq_neg_one_iff K L).mpr (he.not.mpr ‹_›)

end TauCeti.ClassFieldTheory
