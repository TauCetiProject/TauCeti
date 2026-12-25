/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Biproduct
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.FiniteSpectrum
import TauCeti.CategoryTheory.Dagger.Isometry
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Semisimple.EndRing

/-!
# Simple objects and orthogonal decompositions in C*-categories

An object `X` of a C*-category has *scalar endomorphisms* when `algebraMap ℂ (End X)` is
bijective, that is `End X = ℂ`; in particular `X` is then not a zero object. Such an object is
simple. In a C*-category with unitary splittings the converse holds when `End X` is
finite-dimensional, because a finite-dimensional C*-algebra whose only projections are `0` and `1`
consists of scalars.

Splitting projections one at a time writes every object with finite-dimensional endomorphism
algebra as a finite orthogonal sum of objects with scalar endomorphisms: there are isometries
`v i : s i ⟶ X` with `v_j† v_i = 0` for `i ≠ j` and `∑ i, v_i v_i† = 1`
(`TauCeti.IsOrthogonalSum`). A zero object is the orthogonal sum of the empty family
(`TauCeti.IsOrthogonalSum.isZero_iff_isEmpty`). No finiteness is assumed of other objects, and
direct sums are not assumed to exist.

## Main results

* `TauCeti.CStarCategory.simple_iff_bijective_algebraMap`: with unitary splittings, an object with
  finite-dimensional endomorphism algebra is simple exactly when its endomorphisms are scalars.
* `TauCeti.CStarCategory.isIso_of_surjective_algebraMap_of_ne_zero`: a nonzero arrow
  between objects with scalar endomorphisms is an isomorphism.
* `TauCeti.CStarCategory.homOrthogonal_of_pairwise_isEmpty_iso`: pairwise non-isomorphic objects
  with scalar endomorphisms have no nonzero arrows between them.
* `TauCeti.CStarCategory.exists_isOrthogonalSum`: with unitary splittings, an object with
  finite-dimensional endomorphism algebra is a finite orthogonal sum of objects with scalar
  endomorphisms.
* `TauCeti.CStarCategory.isSemisimpleObject`: hence, with unitary splittings, such an object is
  semisimple.
* `TauCeti.CStarCategory.exists_isOrthogonalSum_sumRec`: with unitary splittings, any finite family
  of isometries with orthogonal ranges into an object with finite-dimensional endomorphism algebra
  is part of such a decomposition.

## References

* P. Ghez, R. Lima, J. E. Roberts, *W\*-categories*, Pacific J. Math. 120 (1985), 79–109, §6:
  subobjects and direct sums given by isometries, and irreducible objects (p. 100).
* R. Longo, J. E. Roberts, *A theory of dimension*, arXiv:funct-an/9604008, Lemma 3.2: finite
  direct sums of irreducible objects from finite-dimensional endomorphism algebras.
* S. Neshveyev, L. Tuset, *Compact Quantum Groups and Their Representation Categories*, Cours
  Spécialisés 20, SMF, 2013, §2.1 and §2.2: semisimple C\*-tensor categories (section numbers of the
  authors' preliminary version).
* D. Penneys, *Unitary dual functors for unitary multitensor categories*, arXiv:1808.00323,
  Proposition 3.24: orthogonal decompositions by isometries out of simple objects.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.CStarCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {X Y : C}

/-- An object of a C*-category with scalar endomorphisms is simple. -/
theorem simple_of_bijective_algebraMap (hX : Function.Bijective (algebraMap ℂ (End X))) :
    Simple X := by
  refine simple_of_idempotent_eq_zero_or_id (End.bijective_algebraMap_iff.1 hX).2 (fun e he ↦ ?_)
    fun Y f _ ↦ ?_
  · obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective hX.2 e
    have hc : c * c = c := hX.1 <| End.ext <| by
      rw [End.algebraMap_asHom, End.algebraMap_asHom, mul_smul]
      simpa only [Linear.smul_comp, Linear.comp_smul, Category.id_comp] using he
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with rfl | rfl <;> simp
  · by_cases hf : f = 0
    · exact ⟨0, by simp [hf]⟩
    · obtain ⟨c, hc, hcf⟩ := exists_ne_zero_smul_id_eq_dagger_comp hX.2 hf
      exact ⟨c⁻¹ • dagger f, by simp [← hcf, smul_smul, inv_mul_cancel₀ hc]⟩

/-- A nonzero arrow between objects with scalar endomorphisms is an isomorphism. By
`CategoryTheory.Iso.exists_isUnitary` the two objects are then unitarily isomorphic. -/
theorem isIso_of_surjective_algebraMap_of_ne_zero (hX : Function.Surjective (algebraMap ℂ (End X)))
    (hY : Function.Surjective (algebraMap ℂ (End Y))) {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  have hc : (‖f‖ : ℂ) ^ 2 ≠ 0 := by simpa using mt norm_eq_zero.1 hf
  exact ⟨((‖f‖ : ℂ) ^ 2)⁻¹ • dagger f,
    by rw [Linear.comp_smul, self_comp_dagger_eq_norm_sq_smul_id f hX, inv_smul_smul₀ hc],
    by rw [Linear.smul_comp, dagger_comp_self_eq_norm_sq_smul_id f hY, inv_smul_smul₀ hc]⟩

/-- There are no nonzero arrows between distinct members of a family of pairwise non-isomorphic
objects with scalar endomorphisms. -/
theorem homOrthogonal_of_pairwise_isEmpty_iso {κ : Type*} {t : κ → C}
    (ht : ∀ k, Function.Surjective (algebraMap ℂ (End (t k))))
    (hti : Pairwise fun k l ↦ IsEmpty (t k ≅ t l)) : HomOrthogonal t := fun k l hkl ↦
  subsingleton_of_forall_eq 0 fun f ↦ by
    by_contra hf
    have := isIso_of_surjective_algebraMap_of_ne_zero (ht k) (ht l) hf
    exact (hti hkl).false (asIso f)

/-- A finite-dimensional endomorphism algebra `End X` consists of scalars when `0` and `𝟙 X` are
the only self-adjoint idempotent endomorphisms of `X`. -/
private theorem surjective_algebraMap_of_forall_eq_zero_or_id [FiniteDimensional ℂ (X ⟶ X)]
    (h : ∀ p : X ⟶ X, dagger p = p → p ≫ p = p → p = 0 ∨ p = 𝟙 X) :
    Function.Surjective (algebraMap ℂ (End X)) := by
  have : FiniteDimensional ℂ (End X) := Module.Finite.equiv (End.linearEquiv (R := ℂ)).symm
  refine algebraMap_surjective_iff_forall_isStarProjection_eq_zero_or_one.2 fun p hp ↦ ?_
  refine (h p.asHom (by rw [← End.star_asHom, hp.isSelfAdjoint.star_eq])
    (by rw [← End.mul_asHom, hp.isIdempotentElem.eq])).imp ?_ ?_ <;> exact fun h ↦ End.ext h

section Splittings

variable [HasUnitarySplittings C]

variable (X) in
/-- **Schur's lemma in a C*-category.** In a C*-category with unitary splittings, an object with
finite-dimensional endomorphism algebra is simple exactly when its endomorphisms are the
scalars. -/
theorem simple_iff_bijective_algebraMap [FiniteDimensional ℂ (X ⟶ X)] :
    Simple X ↔ Function.Bijective (algebraMap ℂ (End X)) := by
  refine ⟨fun _ ↦ End.bijective_algebraMap_iff.2 ⟨?_, Simple.not_isZero X⟩,
    simple_of_bijective_algebraMap⟩
  refine surjective_algebraMap_of_forall_eq_zero_or_id fun p hp hpp ↦ ?_
  obtain ⟨Y, w, hw, hwp⟩ := HasUnitarySplittings.exists_isometry X p hp hpp
  have : IsSplitMono w := ⟨⟨dagger w, hw⟩⟩
  by_cases h0 : w = 0
  · exact .inl (by rw [← hwp, h0, comp_zero])
  · have := isIso_of_mono_of_ne_zero h0
    exact .inr (by rw [← hwp, ← cancel_epi w, reassoc_of% hw, Category.comp_id])

variable (X) in
/-- **Orthogonal decomposition into simple objects.** In a C*-category with unitary splittings,
every object with finite-dimensional endomorphism algebra is a finite orthogonal sum of objects
with scalar endomorphisms. The family is empty exactly when `X` is a zero object, by
`TauCeti.IsOrthogonalSum.isZero_iff_isEmpty`. -/
theorem exists_isOrthogonalSum [FiniteDimensional ℂ (X ⟶ X)] :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → C) (v : ∀ i, s i ⟶ X),
      (∀ i, Function.Bijective (algebraMap ℂ (End (s i)))) ∧ IsOrthogonalSum v := by
  induction hn : Module.finrank ℂ (X ⟶ X) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  by_cases hX : IsZero X
  · exact ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim,
      ⟨fun i ↦ i.elim, fun {i} ↦ i.elim, hX.eq_of_src _ _⟩⟩
  by_cases h : ∀ p : X ⟶ X, dagger p = p → p ≫ p = p → p = 0 ∨ p = 𝟙 X
  · exact ⟨Unit, inferInstance, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ End.bijective_algebraMap_iff.2
      ⟨surjective_algebraMap_of_forall_eq_zero_or_id h, hX⟩,
      ⟨fun _ ↦ by simp, fun h ↦ (h rfl).elim, by simp⟩⟩
  push Not at h
  obtain ⟨p, hp, hpp, hp0, hp1⟩ := h
  -- Split `p` and `𝟙 X - p`, and decompose both ranges.
  obtain ⟨Y, w, hw, hwp⟩ := HasUnitarySplittings.exists_isometry X p hp hpp
  obtain ⟨Z, w', hw', hwp'⟩ := HasUnitarySplittings.exists_isometry X (𝟙 X - p) (by simp [hp])
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, hpp])
  have := Module.Finite.of_injective _
    (injective_leftComp_comp_rightComp_of_isometry ℂ hw)
  have := Module.Finite.of_injective _
    (injective_leftComp_comp_rightComp_of_isometry ℂ hw')
  have hY := finrank_hom_self_lt_of_isometry_of_dagger_comp_ne_id ℂ hw (hwp ▸ hp1)
  have hZ := finrank_hom_self_lt_of_isometry_of_dagger_comp_ne_id ℂ hw' (by simpa [hwp'] using hp0)
  obtain ⟨ι, _, s, v, hs, hv⟩ := ih _ (hn ▸ hY) Y rfl
  obtain ⟨κ, _, t, u, ht, hu⟩ := ih _ (hn ▸ hZ) Z rfl
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim s t, _, Sum.rec hs ht,
    IsOrthogonalSum.sumRec (v := fun i ↦ v i ≫ w) (fun i ↦ ?_) (fun i j hij ↦ ?_) hw' ?_ hu⟩
  · exact (comp_comp_dagger_comp_of_isometry hw _ _).trans (hv.comp_dagger_self i)
  · exact (comp_comp_dagger_comp_of_isometry hw _ _).trans (hv.comp_dagger_of_ne hij)
  · rw [hv.sum_dagger_comp_comp, hwp, hwp']

variable (X) in
/-- In a C*-category with unitary splittings, every object with finite-dimensional endomorphism
algebra is semisimple. -/
theorem isSemisimpleObject [FiniteDimensional ℂ (X ⟶ X)] : IsSemisimpleObject X := by
  obtain ⟨ι, _, s, v, hs, hv⟩ := exists_isOrthogonalSum X
  have : HasBiproduct s := .mk ⟨_, hv.isBilimitBicone⟩
  exact .of_iso_biproduct (fun i ↦ simple_of_bijective_algebraMap (hs i))
    (biproduct.uniqueUpToIso s hv.isBilimitBicone)

/-- **Extending isometries to an orthogonal decomposition.** In a C*-category with unitary
splittings, let `X` have finite-dimensional endomorphism algebra. Any finite family of isometries
`w k : t k ⟶ X` with orthogonal ranges is completed by isometries out of objects with scalar
endomorphisms to an orthogonal sum decomposition of `X`. -/
theorem exists_isOrthogonalSum_sumRec [FiniteDimensional ℂ (X ⟶ X)] {κ : Type*} [Fintype κ]
    {t : κ → C} {w : ∀ k, t k ⟶ X} (hw : ∀ k, w k ≫ dagger (w k) = 𝟙 (t k))
    (hwo : Pairwise fun k l ↦ w k ≫ dagger (w l) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → C) (v : ∀ i, s i ⟶ X),
      (∀ i, Function.Bijective (algebraMap ℂ (End (s i)))) ∧
        IsOrthogonalSum (s := Sum.elim t s) (Sum.rec w v) := by
  have hpp : (∑ k, dagger (w k) ≫ w k) ≫ (∑ k, dagger (w k) ≫ w k) =
      ∑ k, dagger (w k) ≫ w k := by
    simp only [Preadditive.sum_comp, Category.assoc, comp_sum_dagger_comp_eq_self hw hwo]
  obtain ⟨Z, w', hw', hwp'⟩ := HasUnitarySplittings.exists_isometry X
    (𝟙 X - ∑ k, dagger (w k) ≫ w k) (by simp)
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, hpp])
  have := Module.Finite.of_injective _
    (injective_leftComp_comp_rightComp_of_isometry ℂ hw')
  obtain ⟨ι, _, s, v, hs, hv⟩ := exists_isOrthogonalSum Z
  exact ⟨ι, inferInstance, s, fun i ↦ v i ≫ w', hs, .sumRec hw hwo hw' hwp' hv⟩

end Splittings

end TauCeti.CStarCategory
