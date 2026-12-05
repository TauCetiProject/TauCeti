/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomLifting
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectiveLine

/-!
# Extensions of line bundles and splitting types on the projective line

Over a field `k`, every line bundle on `ℙ¹_k` is a twisting sheaf `𝒪(d)`, determined by its
degree `d`. This file studies morphisms and extensions between line bundles on `ℙ¹_k`, the input
to Grothendieck's description of vector bundles on `ℙ¹_k` as sums of twisting sheaves.

* A line bundle `L` of degree `d` has `dim_k H⁰(ℙ¹_k, L) = max (d + 1) 0`
  (`TauCeti.AlgebraicGeometry.projectiveLine.finrank_cohomology_zero`).
* There is a nonzero morphism `A ⟶ B` of line bundles exactly when `deg A ≤ deg B`
  (`TauCeti.AlgebraicGeometry.projectiveLine.nontrivial_hom_iff_eulerDegree_le`).
* An extension `0 ⟶ A ⟶ V ⟶ B ⟶ 0` of line bundles splits when `deg B ≤ deg A + 1`, since then
  `H¹(ℙ¹_k, A ⊗ B^∨) = 0`. If `V` receives no nonzero morphism from a twisting sheaf of degree
  larger than `deg A`, then `deg B ≤ deg A` and the extension splits
  (`TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_le_and_nonempty_splitting_of_maximal`).
  This is the step of the splitting theorem in which `A` is a line subbundle of maximal degree.
* The splitting type is unique: for `b ≤ a` and `b' ≤ a'`, the sums `𝒪(a) ⊞ 𝒪(b)` and
  `𝒪(a') ⊞ 𝒪(b')` are isomorphic only if `a = a'` and `b = b'`
  (`TauCeti.AlgebraicGeometry.projectiveLine.nonempty_iso_biprod_twistingSheaf_iff`). The larger
  degree `a` is the largest `n` with a nonzero morphism `𝒪(n) ⟶ 𝒪(a) ⊞ 𝒪(b)`, and `a + b` is the
  degree of the sum.

## References

* J. McKernan, *Splitting type*, lecture notes for Math 206A (UC San Diego, 2017),
  Theorem 4.1.
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Exercise 2.6.
* Adapted from
  [QPainleve's splitting of line bundle extensions on the projective line](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/ProjectiveLine/Splitting.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (𝒪(n)) inferInstance : InvertibleSheaf (projectiveLine k))

section Cohomology

/-- On the projective line, tensoring a line bundle with the dual of another subtracts their
degrees. -/
@[simp]
theorem eulerDegree_tensorProduct_dual (A B : InvertibleSheaf (projectiveLine k)) :
    (InvertibleSheaf.tensorProduct A B.dual).eulerDegree k =
      A.eulerDegree k - B.eulerDegree k := by
  rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.inv_mk,
    LineBundleClass.eulerDegree_mul k (Scheme.IsCurveOver.coheight_le_one (k := k)),
    eulerDegree_inv, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    sub_eq_add_neg]

/-- A line bundle of degree `d` on the projective line has `dim_k H⁰(ℙ¹_k, L) = max (d + 1) 0`. -/
theorem finrank_cohomology_zero (L : InvertibleSheaf (projectiveLine k)) :
    Module.finrank k (Cohomology L.obj 0) = (L.eulerDegree k + 1).toNat := by
  obtain ⟨e⟩ := (nonempty_iso_twistingSheaf_iff k L _).mpr rfl
  rw [finrank_cohomology_congr k e, finrank_cohomology_zero_twistingSheaf]

/-- The twist `A ⊗ B^∨` of line bundles on the projective line has vanishing first cohomology
when `deg B ≤ deg A + 1`, since it has degree at least `-1`. -/
private theorem subsingleton_cohomology_one_tensor_dual {A B : InvertibleSheaf (projectiveLine k)}
    (h : B.eulerDegree k ≤ A.eulerDegree k + 1) :
    Subsingleton (Cohomology (A.obj ⊗ B.dual.obj) 1) := by
  obtain ⟨e⟩ := (nonempty_iso_twistingSheaf_iff k (InvertibleSheaf.tensorProduct A B.dual) _).mpr
    rfl
  refine (subsingleton_cohomology_congr (InvertibleSheaf.tensorProductObjIso A B.dual) 1).mp
    ((subsingleton_cohomology_congr e 1).mpr
      ((Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt ?_ Nat.one_pos))
  rw [eulerDegree_tensorProduct_dual, Fintype.card_fin]
  omega

end Cohomology

section Hom

/-- Morphisms `A ⟶ B` of line bundles are global sections of `B ⊗ A^∨`. -/
private noncomputable def homEquivCohomologyZero (A B : InvertibleSheaf (projectiveLine k)) :
    (A.obj ⟶ B.obj) ≃ Cohomology (InvertibleSheaf.tensorProduct B A.dual).obj 0 :=
  (A.homEquivUnitHom B.obj).trans ((Iso.refl _).homCongr
    (InvertibleSheaf.tensorProductObjIso B A.dual).symm |>.trans
      ((Scheme.Modules.unitHomEquivTop _).trans (cohomologyZeroEquiv _).toEquiv.symm))

/-- There is no nonzero morphism from a line bundle on the projective line to one of smaller
degree. -/
theorem subsingleton_hom_of_eulerDegree_lt {A B : InvertibleSheaf (projectiveLine k)}
    (h : B.eulerDegree k < A.eulerDegree k) : Subsingleton (A.obj ⟶ B.obj) := by
  obtain ⟨e⟩ := (nonempty_iso_twistingSheaf_iff k (InvertibleSheaf.tensorProduct B A.dual) _).mpr
    rfl
  have := (subsingleton_cohomology_congr e 0).mpr
    (SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
      (by rw [eulerDegree_tensorProduct_dual]; omega) (Pi.basisFun k (Fin 2)))
  exact (homEquivCohomologyZero k A B).subsingleton

/-- There is a nonzero morphism from a line bundle on the projective line to any line bundle of
at least the same degree. -/
theorem nontrivial_hom_of_eulerDegree_le {A B : InvertibleSheaf (projectiveLine k)}
    (h : A.eulerDegree k ≤ B.eulerDegree k) : Nontrivial (A.obj ⟶ B.obj) := by
  have : Nontrivial (Cohomology (InvertibleSheaf.tensorProduct B A.dual).obj 0) :=
    Module.nontrivial_of_finrank_pos (R := k) (by
      rw [finrank_cohomology_zero, eulerDegree_tensorProduct_dual]
      omega)
  exact (homEquivCohomologyZero k A B).nontrivial

/-- **Morphisms of line bundles on `ℙ¹_k`.** There is a nonzero morphism `A ⟶ B` of line bundles
on the projective line exactly when `deg A ≤ deg B`. -/
theorem nontrivial_hom_iff_eulerDegree_le {A B : InvertibleSheaf (projectiveLine k)} :
    Nontrivial (A.obj ⟶ B.obj) ↔ A.eulerDegree k ≤ B.eulerDegree k := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, nontrivial_hom_of_eulerDegree_le k⟩
  have := subsingleton_hom_of_eulerDegree_lt k hlt
  exact not_nontrivial _ h

/-- There is a nonzero morphism `𝒪(m) ⟶ 𝒪(n)` of twisting sheaves on the projective line exactly
when `m ≤ n`. -/
theorem nontrivial_hom_twistingSheaf_iff {m n : ℤ} : Nontrivial (𝒪(m) ⟶ 𝒪(n)) ↔ m ≤ n := by
  simpa only [eulerDegree_twistingSheaf] using
    nontrivial_hom_iff_eulerDegree_le k (A := ℒ m) (B := ℒ n)

/-- For `b ≤ a`, there is a nonzero morphism `𝒪(n) ⟶ 𝒪(a) ⊞ 𝒪(b)` exactly when `n ≤ a`: the
larger degree of a sum of two twisting sheaves is the largest degree of a twisting sheaf mapping
nontrivially to it. -/
theorem nontrivial_hom_biprod_twistingSheaf_iff {n a b : ℤ} (hba : b ≤ a) :
    Nontrivial (𝒪(n) ⟶ 𝒪(a) ⊞ 𝒪(b)) ↔ n ≤ a := by
  constructor
  · rintro ⟨f, g, hfg⟩
    by_contra! hlt
    have := (nontrivial_hom_twistingSheaf_iff k (m := n) (n := a)).not.mpr (by omega)
    have := (nontrivial_hom_twistingSheaf_iff k (m := n) (n := b)).not.mpr (by omega)
    rw [not_nontrivial_iff_subsingleton] at *
    exact hfg (biprod.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  · intro hn
    have := (nontrivial_hom_twistingSheaf_iff k (m := n) (n := a)).mpr hn
    obtain ⟨f, hf⟩ := exists_ne (0 : 𝒪(n) ⟶ 𝒪(a))
    refine ⟨⟨f ≫ biprod.inl, 0, fun h ↦ hf ?_⟩⟩
    simpa using congrArg (· ≫ biprod.fst) h

end Hom

section Extension

variable {k} {A B : InvertibleSheaf (projectiveLine k)} {V : (projectiveLine k).Modules}
  {i : A.obj ⟶ V} {p : V ⟶ B.obj} {w : i ≫ p = 0}

/-- An extension `0 ⟶ A ⟶ V ⟶ B ⟶ 0` of line bundles on the projective line splits when
`deg B ≤ deg A + 1`, since then `H¹(ℙ¹_k, A ⊗ B^∨) = 0`. -/
theorem nonempty_splitting_of_eulerDegree_le_add_one (hS : (ShortComplex.mk i p w).ShortExact)
    (h : B.eulerDegree k ≤ A.eulerDegree k + 1) :
    Nonempty (ShortComplex.mk i p w).Splitting := by
  obtain ⟨s, hs⟩ := surjective_comp_of_subsingleton_cohomology_tensor_dual hS B
    (subsingleton_cohomology_one_tensor_dual k h) (𝟙 B.obj)
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ hS.exact s hs hS.mono_f⟩

/-- **The maximal subbundle step of the splitting theorem on `ℙ¹_k`.** Let
`0 ⟶ A ⟶ V ⟶ B ⟶ 0` be an extension of line bundles on the projective line such that `V`
receives no nonzero morphism from a twisting sheaf of degree larger than `deg A`. Then
`deg B ≤ deg A` and the extension splits. -/
theorem eulerDegree_le_and_nonempty_splitting_of_maximal (hS : (ShortComplex.mk i p w).ShortExact)
    (hmax : ∀ n : ℤ, A.eulerDegree k < n → ∀ f : 𝒪(n) ⟶ V, f = 0) :
    B.eulerDegree k ≤ A.eulerDegree k ∧ Nonempty (ShortComplex.mk i p w).Splitting := by
  have hle : B.eulerDegree k ≤ A.eulerDegree k := by
    by_contra! hlt
    let N : InvertibleSheaf (projectiveLine k) := ℒ (A.eulerDegree k + 1)
    have hN : N.eulerDegree k = A.eulerDegree k + 1 := eulerDegree_twistingSheaf k _
    obtain ⟨g, hg⟩ := @exists_ne _ (nontrivial_hom_of_eulerDegree_le k (A := N) (B := B)
      (by omega)) 0
    obtain ⟨f, hf⟩ := surjective_comp_of_subsingleton_cohomology_tensor_dual hS N
      (subsingleton_cohomology_one_tensor_dual k (by omega)) g
    have hz : f = 0 := hmax _ (by omega) f
    exact hg (by simpa only [hz, zero_comp] using hf.symm)
  exact ⟨hle, nonempty_splitting_of_eulerDegree_le_add_one hS (by omega)⟩

end Extension

section SplittingType

/-- **Uniqueness of the splitting type on `ℙ¹_k`.** For `b ≤ a` and `b' ≤ a'`, the sums
`𝒪(a) ⊞ 𝒪(b)` and `𝒪(a') ⊞ 𝒪(b')` of twisting sheaves on the projective line are isomorphic
exactly when `a = a'` and `b = b'`. -/
theorem nonempty_iso_biprod_twistingSheaf_iff {a b a' b' : ℤ} (hba : b ≤ a) (hba' : b' ≤ a') :
    Nonempty (𝒪(a) ⊞ 𝒪(b) ≅ 𝒪(a') ⊞ 𝒪(b')) ↔ a = a' ∧ b = b' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ ⟨Iso.refl _⟩⟩
  have hmax (n : ℤ) : n ≤ a ↔ n ≤ a' := by
    rw [← nontrivial_hom_biprod_twistingSheaf_iff k hba,
      ← nontrivial_hom_biprod_twistingSheaf_iff k hba']
    exact ((Iso.refl _).homCongr e).nontrivial_congr
  have ha : a = a' := le_antisymm ((hmax a).mp le_rfl) ((hmax a').mpr le_rfl)
  let E (c d : ℤ) := ((InvertibleSheaf.toFixedRankOne _).obj (ℒ c)).biprod
    ((InvertibleSheaf.toFixedRankOne _).obj (ℒ d))
  have hobj (c : ℤ) : ((InvertibleSheaf.toFixedRankOne _).obj (ℒ c)).obj.obj = 𝒪(c) := by simp
  let iso (c d : ℤ) : (E c d).obj.obj ≅ 𝒪(c) ⊞ 𝒪(d) :=
    FiniteLocallyFreeSheaf.FixedRank.biprodObjIso _ _ ≪≫
      biprod.mapIso (eqToIso (hobj c)) (eqToIso (hobj d))
  have hdeg : FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k (E a b) =
      FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k (E a' b') :=
    FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_congr k (iso a b ≪≫ e ≪≫ (iso a' b').symm)
  rw [vectorBundleDegree_biprod_twistingSheaf, vectorBundleDegree_biprod_twistingSheaf] at hdeg
  exact ⟨ha, by omega⟩

end SplittingType

end TauCeti.AlgebraicGeometry.projectiveLine
