/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import TauCeti.Algebra.Homology.EulerCharacteristic.HomologicalFunctor
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Euler characteristics on the bounded derived category

Let `F : D⁺(C) ⥤ R-Mod` be a homological functor with a shift sequence on the bounded below derived
category of an abelian category, for instance hypercohomology. Let `K` be an object of `D⁺(C)` with
bounded cohomology, and suppose that each cohomology object `Hᵠ(K)`, placed in degree `0`, has
finite length cohomology for `F`. Then so does `K`, and

`χ_F(K) = ∑_q (-1)ᵠ χ_F(Hᵠ(K)[0])`.

The proof is by induction on the number of degrees in which `K` may have cohomology, using the
truncation triangle `τ_{<b} K ⟶ K ⟶ τ_{≥b} K` and the additivity of `χ_F` on distinguished
triangles. This is the statement that the Euler characteristic can be computed on the second page
of the hypercohomology spectral sequence.

## Main results

* `CategoryTheory.Functor.HasFiniteLengthCohomology.of_homology`: finite length cohomology of `K`
  from that of its cohomology objects.
* `CategoryTheory.Functor.lengthEulerChar_eq_finsum_homology`: the formula for `χ_F(K)`.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Splitting off the top cohomology object: if `K` is `≥ a` and `≤ b`, there is a distinguished
triangle `L ⟶ K ⟶ M ⟶ L⟦1⟧` in `D⁺(C)`, where `M` is `Hᵇ(K)` placed in degree `b`, and `L` is `≥ a`
and `≤ b - 1` with the same cohomology as `K` in degrees `< b`. It is the truncation triangle
`τ_{<b} K ⟶ K ⟶ τ_{≥b} K`. -/
private lemma exists_distTriang_top (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    ∃ (L M : DerivedCategory.Plus C) (f : L ⟶ K) (g : K ⟶ M) (h : M ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory.Plus C) ∧ L.IsGE a ∧ L.IsLE (b - 1) ∧
        Nonempty (((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C b).obj K))⟦-b⟧ ≅ M) ∧
        ∀ q < b, Nonempty
          ((Plus.homologyFunctor C q).obj L ≅ (Plus.homologyFunctor C q).obj K) := by
  let K' := Plus.ι.obj K
  let L : DerivedCategory.Plus C := ⟨(TStructure.t.truncLT b).obj K', a, inferInstance⟩
  let M : DerivedCategory.Plus C := ⟨(TStructure.t.truncGE b).obj K', b, inferInstance⟩
  let f : L ⟶ K := ObjectProperty.homMk ((TStructure.t.truncLTι b).app K')
  let g : K ⟶ M := ObjectProperty.homMk ((TStructure.t.truncGEπ b).app K')
  let h : M ⟶ L⟦(1 : ℤ)⟧ := ObjectProperty.homMk
    (((TStructure.t.triangleLTGE b).obj K').mor₃ ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app L)
  have e : Plus.ι.mapTriangle.obj (Triangle.mk f g h) ≅ (TStructure.t.triangleLTGE b).obj K' := by
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ <;>
      simp [f, g, h, K', L, M]
  refine ⟨L, M, f, g, h, (Plus.ι.map_distinguished_iff _).1 (isomorphic_distinguished _
      (TStructure.t.triangleLTGE_distinguished b K') _ e),
    (Plus.isGE_ι_obj_iff L a).1 (inferInstanceAs (((TStructure.t.truncLT b).obj K').IsGE a)),
    (Plus.isLE_ι_obj_iff L (b - 1)).1
      (inferInstanceAs (((TStructure.t.truncLT b).obj K').IsLE (b - 1))), ⟨?_⟩, fun q hq ↦ ?_⟩
  · -- `τ_{≥b} K` is concentrated in degree `b`, where its cohomology is that of `K`
    have hM (q : ℤ) (hq : b ≤ q) := isIso_homologyFunctor_map_truncGEπ_app K' hq
    have : ((TStructure.t.truncGE b).obj K').IsLE b := (isLE_iff _ _).2 fun q hq ↦
      have := hM q hq.le
      (K'.isZero_of_isLE b q hq).of_iso
        (asIso ((homologyFunctor C q).map ((TStructure.t.truncGEπ b).app K'))).symm
    have := hM b le_rfl
    have e := asIso ((homologyFunctor C b).map ((TStructure.t.truncGEπ b).app K'))
    exact ((Plus.singleFunctors C).shiftIso (-b) b 0 (by lia)).app _ ≪≫ Plus.ι.preimageIso
      ((singleFunctor C b).mapIso e ≪≫
        (isoSingleFunctorHomology ((TStructure.t.truncGE b).obj K') b).symm)
  · have := isIso_homologyFunctor_map_truncLTι_app K' hq
    have e := asIso ((homologyFunctor C q).map ((TStructure.t.truncLTι b).app K'))
    exact ⟨e⟩

variable {R : Type*} [Ring R] (F : DerivedCategory.Plus C ⥤ ModuleCat R) [F.ShiftSequence ℤ]
  [F.IsHomological]

/-- The contribution of a zero cohomology object vanishes. -/
private lemma lengthEulerChar_of_isZero {X : DerivedCategory.Plus C} (h : IsZero X) :
    F.lengthEulerChar X = 0 := by
  rw [lengthEulerChar_def]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  have := ModuleCat.subsingleton_of_isZero ((F.shift n).map_isZero h)
  simp [Module.length_eq_zero]

private lemma hasFiniteLengthCohomology_of_isZero {X : DerivedCategory.Plus C} (h : IsZero X) :
    F.HasFiniteLengthCohomology X where
  isFiniteLength n := by
    have := ModuleCat.subsingleton_of_isZero ((F.shift n).map_isZero h)
    exact .of_subsingleton
  finite_nontrivial := by
    refine Set.finite_empty.subset fun n (hn : Nontrivial _) ↦ ?_
    exact (not_subsingleton _ (ModuleCat.subsingleton_of_isZero ((F.shift n).map_isZero h))).elim

/-- If `K` is `≥ a` and `≤ b`, the sum over its cohomology objects runs over the interval
`[a, b]`. -/
private lemma finsum_homology_eq_sum (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    ∑ᶠ q : ℤ, (q.negOnePow : ℤ) * F.lengthEulerChar
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) =
    ∑ q ∈ Finset.Icc a b, (q.negOnePow : ℤ) * F.lengthEulerChar
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) :=
  finsum_eq_sum_of_support_subset _ fun q hq ↦ by
    by_contra hqs
    rw [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le, not_le] at hqs
    refine hq ?_
    dsimp only
    rw [F.lengthEulerChar_of_isZero ((Plus.singleFunctor C 0).map_isZero
      (hqs.elim (K.isZero_homology_of_isGE _ q) (K.isZero_homology_of_isLE _ q))), mul_zero]

/-- The simultaneous induction on the number `m` of degrees `b - m + 1, …, b` in which `K` may have
cohomology. -/
private lemma aux (m : ℕ) : ∀ (b : ℤ) (K : DerivedCategory.Plus C) [K.IsLE b]
    [K.IsGE (b - m + 1)], (∀ q, F.HasFiniteLengthCohomology
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K))) →
    F.HasFiniteLengthCohomology K ∧ F.lengthEulerChar K = ∑ᶠ q : ℤ, (q.negOnePow : ℤ) *
      F.lengthEulerChar ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) := by
  -- a zero cohomology object contributes nothing
  have h0 {A : C} (hA : IsZero A) : F.lengthEulerChar ((Plus.singleFunctor C 0).obj A) = 0 :=
    F.lengthEulerChar_of_isZero ((Plus.singleFunctor C 0).map_isZero hA)
  induction m with
  | zero =>
    intro b K _ hK _
    have hK0 : IsZero K := Plus.TStructure.t.isZero K b (b - (0 : ℕ) + 1) (by lia)
    refine ⟨F.hasFiniteLengthCohomology_of_isZero hK0, ?_⟩
    rw [F.lengthEulerChar_of_isZero hK0, finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_]
    rw [h0 ((Plus.homologyFunctor C q).map_isZero hK0), mul_zero]
  | succ m ih =>
    intro b K _ hK h
    obtain ⟨L, M, f, g, δ, hT, hLa, hLb, ⟨eb⟩, eL⟩ :=
      exists_distTriang_top K (b - (m + 1 : ℕ) + 1) b
    have : L.IsGE (b - 1 - m + 1) := by convert hLa using 1; push_cast; ring
    have hLzero (q : ℤ) (hq : b ≤ q) := L.isZero_homology_of_isLE (b - 1) q (by lia)
    obtain ⟨hL, hχL⟩ := ih (b - 1) L fun q ↦ by
      obtain hq | hq := lt_or_ge q b
      · exact (h q).of_iso ((Plus.singleFunctor C 0).mapIso (eL q hq).some.symm)
      · exact F.hasFiniteLengthCohomology_of_isZero
          ((Plus.singleFunctor C 0).map_isZero (hLzero q hq))
    have hM : F.HasFiniteLengthCohomology M := ((h b).shift (-b)).of_iso eb
    refine ⟨hL.obj₂ hT hM, ?_⟩
    have hχ : F.lengthEulerChar K = F.lengthEulerChar L + F.lengthEulerChar M :=
      F.lengthEulerChar_eq_add hT hL hM
    -- `M` contributes the term of degree `b`, and `L` contributes the terms of degree `< b`
    have : L.IsLE b := Plus.TStructure.t.isLE_of_le L (b - 1) b (by lia)
    have : K.IsGE (b - 1 - m + 1) := by convert hK using 1; push_cast; ring
    have hb : b ∈ Finset.Icc (b - 1 - m + 1) b := Finset.mem_Icc.2 ⟨by lia, le_rfl⟩
    rw [hχ, hχL, F.finsum_homology_eq_sum L (b - 1 - m + 1) b,
      F.finsum_homology_eq_sum K (b - 1 - m + 1) b, ← Finset.sum_erase_add _ _ hb,
      ← Finset.sum_erase_add _ _ hb, h0 (hLzero b le_rfl), mul_zero, add_zero,
      ← F.lengthEulerChar_congr eb, lengthEulerChar_shift, Int.negOnePow_neg]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqb : q < b := by
      rw [Finset.mem_erase, Finset.mem_Icc] at hq
      lia
    rw [F.lengthEulerChar_congr ((Plus.singleFunctor C 0).mapIso (eL q hqb).some)]

variable {F} in
/-- If `K` has bounded cohomology and its cohomology objects, placed in degree `0`, have finite
length cohomology for the homological functor `F`, then so does `K`. -/
theorem HasFiniteLengthCohomology.of_homology
    (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (h : ∀ q, F.HasFiniteLengthCohomology
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K))) :
    F.HasFiniteLengthCohomology K :=
  have : K.IsGE (b - (b + 1 - a).toNat + 1) := Plus.TStructure.t.isGE_of_ge K _ a (by lia)
  (F.aux (b + 1 - a).toNat b K h).1

/-- **The Euler characteristic of a complex is the alternating sum of those of its cohomology
objects.** If `K` has bounded cohomology and its cohomology objects `Hᵠ(K)`, placed in degree `0`,
have finite length cohomology for the homological functor `F`, then
`χ_F(K) = ∑_q (-1)ᵠ χ_F(Hᵠ(K)[0])`. -/
theorem lengthEulerChar_eq_finsum_homology (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a]
    [K.IsLE b] (h : ∀ q, F.HasFiniteLengthCohomology
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K))) :
    F.lengthEulerChar K = ∑ᶠ q : ℤ, (q.negOnePow : ℤ) *
      F.lengthEulerChar ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) :=
  have : K.IsGE (b - (b + 1 - a).toNat + 1) := Plus.TStructure.t.isGE_of_ge K _ a (by lia)
  (F.aux (b + 1 - a).toNat b K h).2

end CategoryTheory.Functor
