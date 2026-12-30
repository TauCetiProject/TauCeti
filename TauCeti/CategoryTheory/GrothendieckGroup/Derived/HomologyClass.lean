/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In.Bounded
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.QuasiIso.Homology
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.GrothendieckGroup.HomologicalFunctor
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

/-!
# Homology classes of objects of the derived category

Let `A` be an abelian category and `P` a class of objects of `A` which contains zero and is closed
under kernels, cokernels and finite products, so that the full subcategory of `P` is abelian. We
write `Dᵇ_P(A)` for the class `TStructure.t.bounded ⊓ homologyIn P` of the bounded objects of the
derived category `D(A)` with homology in `P`. The **homology class** of such an object `K` is

`[K] = ∑ n, (-1)ⁿ [Hⁿ(K)]` in `K₀(P)`,

the abelian `K₀` of the full subcategory of `P` (`DerivedCategory.homologyClass`). It is additive on
distinguished triangles.

Homology classes compute the effect of derived functors on `K₀`. Let `F : D(A) ⥤ D(B)` be a
triangulated functor which sends the objects of `P`, placed in degree zero, to `Dᵇ_Q(B)`. Then
`[X] ↦ [F(X)]` defines a homomorphism `K₀(P) →+ K₀(Q)`
(`TauCeti.AbelianK0.mapOfTriangulated`), and if `Q` is a weak Serre subcategory this
homomorphism sends the homology class of every `K` in `Dᵇ_P(A)` to that of `F(K)`. The same holds
for bifunctors which are triangulated in each variable, such as derived tensor products
(`TauCeti.AbelianK0.map₂OfTriangulated`). These statements replace the convergence of the
hyperhomology spectral sequences of `F`: a composite of derived functors is computed on `K₀` by the
composite homomorphism (`TauCeti.AbelianK0.mapOfTriangulated_comp`).

## Main definitions

* `DerivedCategory.homologyClass`: the homology class of an object of `Dᵇ_P(A)`.
* `TauCeti.AbelianK0.mapOfTriangulated`: the homomorphism `K₀(P) →+ K₀(Q)` of a triangulated
  functor.
* `TauCeti.AbelianK0.map₂OfTriangulated`: the biadditive map `K₀(P) →+ K₀(Q) →+ K₀(R)` of a
  bifunctor triangulated in each variable.

## Main results

* `DerivedCategory.homologyClass_of_distTriang`: additivity on distinguished triangles.
* `DerivedCategory.homologyClass_congr`, `DerivedCategory.homologyClass_eq_zero_of_isZero`,
  `DerivedCategory.homologyClass_shift`, `DerivedCategory.homologyClass_singleFunctor_obj`,
  `DerivedCategory.homologyClass_singleFunctor_zero_obj`: the homology classes of isomorphic
  objects, of zero objects, of shifts and of objects placed in one degree.
* `TauCeti.QuasiIsoK0.homologyClass_of_eq_homologyClass_Q_obj`: the homology class of a complex
  (`TauCeti.QuasiIsoK0.homologyClass`) is that of the object it defines in the derived category.
* `TauCeti.AbelianK0.mapOfTriangulated_homologyClass` and
  `TauCeti.AbelianK0.map₂OfTriangulated_homologyClass_homologyClass`: the values of these
  homomorphisms on homology classes.
* `TauCeti.AbelianK0.mapOfTriangulated_id`, `TauCeti.AbelianK0.mapOfTriangulated_comp`,
  `TauCeti.AbelianK0.mapOfTriangulated_congr`: functoriality of these homomorphisms.
* `TauCeti.AbelianK0.map₂OfTriangulated_congr`, `TauCeti.AbelianK0.map₂OfTriangulated_eq_flip`: the
  biadditive maps of isomorphic bifunctors, and the exchange of the variables.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 6 and
  Chapter V, Section 3, for the alternating homology class and the maps induced on `K₀` by functors
  of finite homological dimension.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w w₁ w₂ w₃ w₄ w'

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w'} A]

/-! ### The homology class -/

namespace DerivedCategory

open TauCeti

variable {P : ObjectProperty A} [P.ContainsZero] [P.IsClosedUnderKernels]
  [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
  [EssentiallySmall.{w} P.FullSubcategory]
  {K L : DerivedCategory A}

/-- **The homology class** `∑ n, (-1)ⁿ [Hⁿ(K)]` of a bounded object `K` of the derived category with
homology in `P`, in the abelian `K₀` of the full subcategory of `P`. -/
noncomputable def homologyClass (hK : (TStructure.t.bounded ⊓ homologyIn P) K) :
    AbelianK0 P.FullSubcategory :=
  ∑ n ∈ (bounded_iff_exists_finset_isZero_homology.1 hK.1).choose,
    (n.negOnePow : ℤ) • .of ⟨(homologyFunctor A n).obj K, (homologyIn_iff _).1 hK.2 n⟩

/-- The homology class of `K` is `∑ n ∈ s, (-1)ⁿ [Hⁿ(K)]`, for any finite set `s` of degrees outside
which the homology of `K` vanishes. -/
theorem homologyClass_eq_sum (hK : (TStructure.t.bounded ⊓ homologyIn P) K) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((homologyFunctor A n).obj K)) :
    homologyClass hK = ∑ n ∈ s, (n.negOnePow : ℤ) •
      (.of ⟨(homologyFunctor A n).obj K, (homologyIn_iff _).1 hK.2 n⟩ :
        AbelianK0 P.FullSubcategory) :=
  AbelianK0.sum_negOnePow_of_eq_of_isZero_of_prop _
    (bounded_iff_exists_finset_isZero_homology.1 hK.1).choose_spec hs

/-- **The homology class is additive on distinguished triangles.** -/
theorem homologyClass_of_distTriang {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _)
    (h₁ : (TStructure.t.bounded ⊓ homologyIn P) T.obj₁)
    (h₂ : (TStructure.t.bounded ⊓ homologyIn P) T.obj₂)
    (h₃ : (TStructure.t.bounded ⊓ homologyIn P) T.obj₃) :
    (homologyClass h₂ : AbelianK0 P.FullSubcategory) = homologyClass h₁ + homologyClass h₃ :=
  -- the functors `homologyFunctor A n` are by definition the shifts of `homologyFunctor A 0`
  AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang_of_prop (homologyFunctor A 0) hT
    ((homologyIn_iff _).1 h₁.2) ((homologyIn_iff _).1 h₂.2) ((homologyIn_iff _).1 h₃.2)
    (bounded_iff_exists_finset_isZero_homology.1 h₁.1).choose_spec
    (bounded_iff_exists_finset_isZero_homology.1 h₂.1).choose_spec
    (bounded_iff_exists_finset_isZero_homology.1 h₃.1).choose_spec

-- not tagged `simp`: trying to prove `IsZero K` for every homology class makes `simp` time out on
-- derived categories of modules on formal schemes
/-- The homology class of a zero object is zero. -/
theorem homologyClass_eq_zero_of_isZero (h : IsZero K)
    (hK : (TStructure.t.bounded ⊓ homologyIn P) K) :
    (homologyClass hK : AbelianK0 P.FullSubcategory) = 0 := by
  rw [homologyClass_eq_sum hK (s := ∅) fun n _ ↦ Functor.map_isZero _ h, Finset.sum_empty]

/-- Isomorphic objects have the same homology class. -/
theorem homologyClass_congr (e : K ≅ L) (hK : (TStructure.t.bounded ⊓ homologyIn P) K) :
    (homologyClass hK : AbelianK0 P.FullSubcategory) =
      homologyClass (ObjectProperty.prop_of_iso _ e hK) := by
  have hL := ObjectProperty.prop_of_iso _ e hK
  obtain ⟨s, hs⟩ := bounded_iff_exists_finset_isZero_homology.1 hK.1
  rw [homologyClass_eq_sum hK hs, homologyClass_eq_sum hL fun n hn ↦
    (hs n hn).of_iso ((homologyFunctor A n).mapIso e.symm)]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [AbelianK0.of_congr (P.isoMk (X := ⟨_, (homologyIn_iff _).1 hK.2 n⟩)
      (Y := ⟨_, (homologyIn_iff _).1 hL.2 n⟩) ((homologyFunctor A n).mapIso e))]

/-- The shift by `m` multiplies the homology class by `(-1)ᵐ`. -/
@[simp]
theorem homologyClass_shift (m : ℤ) (hK' : (TStructure.t.bounded ⊓ homologyIn P) (K⟦m⟧)) :
    (homologyClass hK' : AbelianK0 P.FullSubcategory) = (m.negOnePow : ℤ) •
      homologyClass ((ObjectProperty.prop_shift_iff_of_isStableUnderShift _ K m).1 hK') := by
  have hK := (ObjectProperty.prop_shift_iff_of_isStableUnderShift _ K m).1 hK'
  -- `homologyFunctor A n` is by definition the shift by `n` of `homologyFunctor A 0`
  -- (`DerivedCategory.shift_homologyFunctor`)
  let e (n : ℤ) : (homologyFunctor A n).obj (K⟦m⟧) ≅ (homologyFunctor A (n + m)).obj K :=
    ((homologyFunctor A 0).shiftIso m n (n + m) (add_comm m n)).app K
  obtain ⟨s, hs⟩ := bounded_iff_exists_finset_isZero_homology.1 hK'.1
  have hs' : ∀ n ∉ s.map (Equiv.addRight m).toEmbedding,
      IsZero ((homologyFunctor A n).obj K) := fun n hn ↦ by
    have h := (hs (n - m) fun h ↦ hn (Finset.mem_map.2 ⟨_, h, by simp⟩)).of_iso (e (n - m)).symm
    rwa [sub_add_cancel] at h
  rw [homologyClass_eq_sum hK' hs, homologyClass_eq_sum hK hs', ← finiteEulerSum_def
    (fun n ↦ (.of ⟨(homologyFunctor A n).obj K, (homologyIn_iff _).1 hK.2 n⟩ :
      AbelianK0 P.FullSubcategory)),
    ← finiteEulerSum_reindex_add, finiteEulerSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [AbelianK0.of_congr (P.isoMk (X := ⟨_, (homologyIn_iff _).1 hK'.2 n⟩)
      (Y := ⟨_, (homologyIn_iff _).1 hK.2 (n + m)⟩) (e n))]

/-- The homology class of an object `X` of `P`, placed in degree `n`, is `(-1)ⁿ [X]`. -/
@[simp]
theorem homologyClass_singleFunctor_obj {X : A} (n : ℤ)
    (h : (TStructure.t.bounded ⊓ homologyIn P) ((singleFunctor A n).obj X)) :
    homologyClass h = (n.negOnePow : ℤ) •
      (.of ⟨X, (homologyIn_singleFunctor_obj_iff X n).1 h.2⟩ : AbelianK0 P.FullSubcategory) := by
  have hX := (homologyIn_singleFunctor_obj_iff X n).1 h.2
  rw [homologyClass_eq_sum h (s := {n}) fun m hm ↦
    isZero_homologyFunctor_obj_singleFunctor_obj X (Finset.notMem_singleton.1 hm),
    Finset.sum_singleton, AbelianK0.of_congr
      (P.isoMk (X := ⟨_, (homologyIn_iff _).1 h.2 n⟩) (Y := ⟨X, hX⟩)
        ((singleFunctorCompHomologyFunctorIso A n).app X))]

/-- The homology class of an object `X` of `P`, placed in degree zero, is `[X]`. -/
theorem homologyClass_singleFunctor_zero_obj {X : A}
    (h : (TStructure.t.bounded ⊓ homologyIn P) ((singleFunctor A 0).obj X)) :
    homologyClass h =
      (.of ⟨X, (homologyIn_singleFunctor_obj_iff X 0).1 h.2⟩ : AbelianK0 P.FullSubcategory) := by
  simp

/-- The homology class is compatible with enlarging the class `P`. -/
@[simp]
theorem map_ιOfLE_homologyClass {P' : ObjectProperty A} [P'.ContainsZero] [P'.IsClosedUnderKernels]
    [P'.IsClosedUnderCokernels] [P'.IsClosedUnderFiniteProducts]
    [EssentiallySmall.{w₁} P'.FullSubcategory] (h : P ≤ P')
    (hK : (TStructure.t.bounded ⊓ homologyIn P) K) :
    AbelianK0.map (ObjectProperty.ιOfLE h) (homologyClass hK) =
      (homologyClass ⟨hK.1, (homologyIn_iff _).2 fun n ↦ h _ ((homologyIn_iff _).1 hK.2 n)⟩ :
        AbelianK0 P'.FullSubcategory) := by
  obtain ⟨s, hs⟩ := bounded_iff_exists_finset_isZero_homology.1 hK.1
  simp only [homologyClass_eq_sum _ hs, map_sum, map_zsmul, AbelianK0.map_of]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg (_ • AbelianK0.of ·)
    (ObjectProperty.FullSubcategory.ext (ObjectProperty.ιOfLE_obj_obj h _))

end DerivedCategory

/-! ### Comparison with the homology class of a complex -/

/-- The homology class of a complex is that of the object it defines in the derived category. -/
theorem TauCeti.QuasiIsoK0.homologyClass_of_eq_homologyClass_Q_obj
    {P : ObjectProperty (CochainComplex A ℤ)} [EssentiallySmall.{w₁} P.FullSubcategory]
    {S : ObjectProperty A} [S.ContainsZero] [S.IsClosedUnderKernels] [S.IsClosedUnderCokernels]
    [S.IsClosedUnderFiniteProducts] [EssentiallySmall.{w} S.FullSubcategory]
    (hP : ∀ K, P K → ∀ n, S (K.homology n))
    (hfin : ∀ K, P K → ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n)) (K : P.FullSubcategory) :
    homologyClass hP hfin (of K) =
      (DerivedCategory.homologyClass (bounded_inf_homologyIn_Q_obj_iff.2
        ⟨hfin _ K.property, hP _ K.property⟩) : AbelianK0.{w} S.FullSubcategory) := by
  obtain ⟨s, hs⟩ := hfin _ K.property
  rw [homologyClass_of hP hfin K hs, homologyClass_eq_sum _ fun n hn ↦
    (hs n hn).of_iso ((homologyFunctorFactors A n).app K.obj)]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (AbelianK0.of_congr (ObjectProperty.isoMk _
    ((homologyFunctorFactors A n).app K.obj).symm))

/-! ### Triangulated functors -/

namespace TauCeti.AbelianK0

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory.{w₂} B]

variable {P : ObjectProperty A} [P.ContainsZero] [P.IsClosedUnderKernels]
  [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
  [EssentiallySmall.{w} P.FullSubcategory]
  {Q : ObjectProperty B} [Q.ContainsZero] [Q.IsClosedUnderKernels] [Q.IsClosedUnderCokernels]
  [Q.IsClosedUnderFiniteProducts] [EssentiallySmall.{w₁} Q.FullSubcategory]

section Functor

variable (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ] [F.IsTriangulated]

/-- **The homomorphism `K₀(P) →+ K₀(Q)` of a triangulated functor** `F : D(A) ⥤ D(B)` which sends
the objects of `P`, placed in degree zero, to bounded objects with homology in `Q`: the class of `X`
goes to the homology class `∑ n, (-1)ⁿ [Hⁿ(F(X))]`. -/
noncomputable def mapOfTriangulated
    (h : ∀ X, P X → (TStructure.t.bounded ⊓ homologyIn Q) (F.obj ((singleFunctor A 0).obj X))) :
    AbelianK0 P.FullSubcategory →+ AbelianK0 Q.FullSubcategory :=
  lift
    { obj X := homologyClass (h X.obj X.property)
      map_shortExact _ hS := homologyClass_of_distTriang
        (F.map_distinguished _ (hS.map_of_exact P.ι).singleTriangle_distinguished) _ _ _ }

@[simp]
theorem mapOfTriangulated_of
    (h : ∀ X, P X → (TStructure.t.bounded ⊓ homologyIn Q) (F.obj ((singleFunctor A 0).obj X)))
    (X : P.FullSubcategory) :
    mapOfTriangulated F h (.of X) = homologyClass (h X.obj X.property) :=
  lift_of _ X

variable {F} in
/-- Isomorphic triangulated functors induce the same homomorphism `K₀(P) →+ K₀(Q)`. -/
theorem mapOfTriangulated_congr {F' : DerivedCategory A ⥤ DerivedCategory B} [F'.CommShift ℤ]
    [F'.IsTriangulated] (e : F ≅ F')
    (h : ∀ X, P X → (TStructure.t.bounded ⊓ homologyIn Q) (F.obj ((singleFunctor A 0).obj X))) :
    mapOfTriangulated F h = mapOfTriangulated F' fun X hX ↦
      ObjectProperty.prop_of_iso _ (e.app _) (h X hX) :=
  hom_ext fun X ↦ by
    rw [mapOfTriangulated_of, mapOfTriangulated_of]
    exact homologyClass_congr (e.app _) _

/-- The identity functor of `D(A)` induces the identity of `K₀(P)`. -/
@[simp]
theorem mapOfTriangulated_id (h : ∀ X, P X →
      (TStructure.t.bounded ⊓ homologyIn P) ((𝟭 (DerivedCategory A)).obj
        ((singleFunctor A 0).obj X))) :
    mapOfTriangulated (𝟭 (DerivedCategory A)) h = AddMonoidHom.id (AbelianK0 P.FullSubcategory) :=
  hom_ext fun X ↦ by
    rw [mapOfTriangulated_of, AddMonoidHom.id_apply]
    exact homologyClass_singleFunctor_zero_obj (h X.obj X.property)

private lemma mapOfTriangulated_homologyClass_singleFunctor_obj
    (h : ∀ X, P X → (TStructure.t.bounded ⊓ homologyIn Q) (F.obj ((singleFunctor A 0).obj X)))
    {X : A} (i : ℤ) (hK : (TStructure.t.bounded ⊓ homologyIn P) ((singleFunctor A i).obj X))
    (hF : (TStructure.t.bounded ⊓ homologyIn Q) (F.obj ((singleFunctor A i).obj X))) :
    mapOfTriangulated F h (homologyClass hK) = homologyClass hF := by
  -- an object in degree `i` is a shift of the same object in degree zero
  let e : F.obj ((singleFunctor A i).obj X) ≅ (F.obj ((singleFunctor A 0).obj X))⟦-i⟧ :=
    F.mapIso (((singleFunctors A).shiftIso (-i) i 0 (by simp)).app X).symm ≪≫
      (F.commShiftIso (-i)).app _
  rw [homologyClass_singleFunctor_obj, map_zsmul, mapOfTriangulated_of, homologyClass_congr e,
    homologyClass_shift, Int.negOnePow_neg]

variable [Q.IsClosedUnderExtensions]

/-- **A triangulated functor is compatible with homology classes**: if `Q` is a weak Serre
subcategory, the homomorphism `K₀(P) →+ K₀(Q)` of `F` sends the homology class of `K` to that of
`F(K)`. -/
@[simp]
theorem mapOfTriangulated_homologyClass
    (h : ∀ X, P X → (TStructure.t.bounded ⊓ homologyIn Q) (F.obj ((singleFunctor A 0).obj X)))
    {K : DerivedCategory A} (hK : (TStructure.t.bounded ⊓ homologyIn P) K) :
    mapOfTriangulated F h (homologyClass hK) =
      homologyClass (prop_obj_of_bounded_inf_homologyIn F h hK) := by
  -- `W` is the class of the objects for which the statement holds
  let W : ObjectProperty (DerivedCategory A) := fun K ↦
    ∀ hK : (TStructure.t.bounded ⊓ homologyIn P) K, mapOfTriangulated F h (homologyClass hK) =
      homologyClass (prop_obj_of_bounded_inf_homologyIn F h hK)
  have : W.IsClosedUnderIsomorphisms := ⟨fun {K L} e hW hL ↦ by
    rw [homologyClass_congr e.symm hL, hW, homologyClass_congr (F.mapIso e)]⟩
  have : W.ContainsZero := ⟨_, isZero_zero _, fun hK ↦ by
    rw [homologyClass_eq_zero_of_isZero (isZero_zero _), map_zero,
      homologyClass_eq_zero_of_isZero (F.map_isZero (isZero_zero _))]⟩
  have hadd {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _)
      (h₁ : (TStructure.t.bounded ⊓ homologyIn P) T.obj₁)
      (h₃ : (TStructure.t.bounded ⊓ homologyIn P) T.obj₃) (hW₁ : W T.obj₁) (hW₃ : W T.obj₃) :
      W T.obj₂ := fun h₂ ↦ by
    rw [homologyClass_of_distTriang hT h₁ h₂ h₃, map_add, hW₁ h₁, hW₃ h₃]
    exact (homologyClass_of_distTriang (F.map_distinguished T hT) _ _ _).symm
  -- the graded pieces of `K` are its homology objects, placed in their degrees
  have hgr (i : ℤ) : W ((TStructure.t.truncGELT i (i + 1)).obj K) :=
    W.prop_of_iso (truncGETruncLTIsoSingleFunctor K i).symm
      fun h' ↦ mapOfTriangulated_homologyClass_singleFunctor_obj F h i h' _
  refine TStructure.t.prop_of_bounded_of_truncLT W hK.1 (fun n hn ↦ ?_) hK
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨⟨a, _⟩, -⟩ := hK.1
  -- the truncations of `K` have homology in `P`; `truncLE m` is by definition `truncLT (m + 1)`
  have hlt : (TStructure.t.bounded ⊓ homologyIn P) ((TStructure.t.truncLT (m + 1)).obj K) :=
    ⟨⟨⟨a, inferInstance⟩, ⟨m, inferInstance⟩⟩, homologyIn_truncLE_obj hK.2 m⟩
  have hGELT := ObjectProperty.prop_of_iso _ (truncGETruncLTIsoSingleFunctor K (m + 1)).symm
    ((bounded_inf_homologyIn_singleFunctor_obj_iff _ (m + 1)).2 ((homologyIn_iff _).1 hK.2 (m + 1)))
  exact hadd (TStructure.t.triangleLTLTGELT_distinguished (m + 1) (m + 1 + 1) (by lia) K) hlt hGELT
    hn (hgr (m + 1))

omit [Q.IsClosedUnderExtensions] in
/-- **The homomorphism on `K₀` of a composite of triangulated functors** is the composite of their
homomorphisms, if the target class `R` is a weak Serre subcategory. -/
theorem mapOfTriangulated_comp {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₃} C]
    {R : ObjectProperty C} [R.ContainsZero] [R.IsClosedUnderKernels] [R.IsClosedUnderCokernels]
    [R.IsClosedUnderFiniteProducts] [EssentiallySmall.{w₄} R.FullSubcategory]
    [R.IsClosedUnderExtensions] (G : DerivedCategory B ⥤ DerivedCategory C) [G.CommShift ℤ]
    [G.IsTriangulated]
    (h : ∀ X, P X → (TStructure.t.bounded ⊓ homologyIn Q) (F.obj ((singleFunctor A 0).obj X)))
    (h' : ∀ Y, Q Y → (TStructure.t.bounded ⊓ homologyIn R) (G.obj ((singleFunctor B 0).obj Y))) :
    mapOfTriangulated (F ⋙ G) (fun X hX ↦ prop_obj_of_bounded_inf_homologyIn G h' (h X hX)) =
      (mapOfTriangulated G h').comp (mapOfTriangulated F h) :=
  hom_ext fun X ↦ by
    rw [AddMonoidHom.comp_apply, mapOfTriangulated_of, mapOfTriangulated_of,
      mapOfTriangulated_homologyClass G h' (h X.obj X.property)]

end Functor

/-! ### Bifunctors triangulated in each variable -/

section Bifunctor

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₃} C]
  {R : ObjectProperty C} [R.ContainsZero] [R.IsClosedUnderKernels] [R.IsClosedUnderCokernels]
  [R.IsClosedUnderFiniteProducts] [EssentiallySmall.{w₄} R.FullSubcategory]
  (F : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory C)
  [∀ K, (F.obj K).CommShift ℤ] [∀ K, (F.obj K).IsTriangulated]
  [∀ L, (F.flip.obj L).CommShift ℤ] [∀ L, (F.flip.obj L).IsTriangulated]

/-- **The biadditive map `K₀(P) →+ K₀(Q) →+ K₀(R)` of a bifunctor** `F : D(A) ⥤ D(B) ⥤ D(C)` which
is triangulated in each variable and sends the objects of `P` and `Q`, placed in degree zero, to
bounded objects with homology in `R`: the pair `([X], [Y])` goes to the homology class
`∑ n, (-1)ⁿ [Hⁿ(F(X, Y))]`. -/
noncomputable def map₂OfTriangulated
    (h : ∀ X Y, P X → Q Y → (TStructure.t.bounded ⊓ homologyIn R)
      ((F.obj ((singleFunctor A 0).obj X)).obj ((singleFunctor B 0).obj Y))) :
    AbelianK0 P.FullSubcategory →+ AbelianK0 Q.FullSubcategory →+ AbelianK0 R.FullSubcategory :=
  lift
    { obj X := mapOfTriangulated (F.obj ((singleFunctor A 0).obj X.obj)) fun Y hY ↦
        h X.obj Y X.property hY
      map_shortExact _ hS := hom_ext fun Y ↦ by
        simp only [add_apply, mapOfTriangulated_of]
        exact homologyClass_of_distTriang
          ((F.flip.obj ((singleFunctor B 0).obj Y.obj)).map_distinguished _
            (hS.map_of_exact P.ι).singleTriangle_distinguished) _ _ _ }

@[simp]
theorem map₂OfTriangulated_of_of
    (h : ∀ X Y, P X → Q Y → (TStructure.t.bounded ⊓ homologyIn R)
      ((F.obj ((singleFunctor A 0).obj X)).obj ((singleFunctor B 0).obj Y)))
    (X : P.FullSubcategory) (Y : Q.FullSubcategory) :
    map₂OfTriangulated F h (.of X) (.of Y) =
      homologyClass (h X.obj Y.obj X.property Y.property) := by
  rw [map₂OfTriangulated, lift_of, mapOfTriangulated_of]

variable {F} in
/-- Isomorphic bifunctors, triangulated in each variable, induce the same biadditive map. -/
theorem map₂OfTriangulated_congr {F' : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory C}
    [∀ K, (F'.obj K).CommShift ℤ] [∀ K, (F'.obj K).IsTriangulated]
    [∀ L, (F'.flip.obj L).CommShift ℤ] [∀ L, (F'.flip.obj L).IsTriangulated] (e : F ≅ F')
    (h : ∀ X Y, P X → Q Y → (TStructure.t.bounded ⊓ homologyIn R)
      ((F.obj ((singleFunctor A 0).obj X)).obj ((singleFunctor B 0).obj Y))) :
    map₂OfTriangulated F h = map₂OfTriangulated F' fun X Y hX hY ↦
      ObjectProperty.prop_of_iso _ ((e.app _).app _) (h X Y hX hY) :=
  hom_ext₂ fun X Y ↦ by
    rw [map₂OfTriangulated_of_of, map₂OfTriangulated_of_of]
    exact homologyClass_congr ((e.app _).app _) _

variable {F} in
/-- If `F(K, L) ≅ F'(L, K)`, naturally in `K` and `L`, then the biadditive maps of `F` and `F'`
differ by the exchange of the variables. -/
theorem map₂OfTriangulated_eq_flip
    {F' : DerivedCategory B ⥤ DerivedCategory A ⥤ DerivedCategory C}
    [∀ L, (F'.obj L).CommShift ℤ] [∀ L, (F'.obj L).IsTriangulated]
    [∀ K, (F'.flip.obj K).CommShift ℤ] [∀ K, (F'.flip.obj K).IsTriangulated] (e : F ≅ F'.flip)
    (h : ∀ X Y, P X → Q Y → (TStructure.t.bounded ⊓ homologyIn R)
      ((F.obj ((singleFunctor A 0).obj X)).obj ((singleFunctor B 0).obj Y))) :
    map₂OfTriangulated F h = (map₂OfTriangulated F' fun Y X hY hX ↦
      ObjectProperty.prop_of_iso _ ((e.app _).app _) (h X Y hX hY)).flip :=
  hom_ext₂ fun X Y ↦ by
    rw [AddMonoidHom.flip_apply, map₂OfTriangulated_of_of, map₂OfTriangulated_of_of]
    exact homologyClass_congr ((e.app _).app _) _

variable [R.IsClosedUnderExtensions]

/-- **A bifunctor triangulated in each variable is compatible with homology classes**: if `R`
is a weak Serre subcategory, the biadditive map `K₀(P) →+ K₀(Q) →+ K₀(R)` of `F` sends the
homology classes of `K` and `L` to that of `F(K, L)`. -/
@[simp]
theorem map₂OfTriangulated_homologyClass_homologyClass
    (h : ∀ X Y, P X → Q Y → (TStructure.t.bounded ⊓ homologyIn R)
      ((F.obj ((singleFunctor A 0).obj X)).obj ((singleFunctor B 0).obj Y)))
    {K : DerivedCategory A} {L : DerivedCategory B}
    (hK : (TStructure.t.bounded ⊓ homologyIn P) K) (hL : (TStructure.t.bounded ⊓ homologyIn Q) L) :
    map₂OfTriangulated F h (homologyClass hK) (homologyClass hL) =
      homologyClass (prop_obj_obj_of_bounded_inf_homologyIn F h hK hL) := by
  have hK' (Y : B) (hY : Q Y) := prop_obj_of_bounded_inf_homologyIn
    (F.flip.obj ((singleFunctor B 0).obj Y)) (fun X hX ↦ h X Y hX hY) hK
  -- both sides are additive in the second variable, so `L` may be taken in degree zero
  rw [← mapOfTriangulated_homologyClass (F.obj K) hK' hL]
  refine DFunLike.congr_fun (hom_ext fun Y ↦ ?_) _
  rw [mapOfTriangulated_of]
  refine Eq.trans ?_ (mapOfTriangulated_homologyClass (F.flip.obj ((singleFunctor B 0).obj Y.obj))
    (fun X hX ↦ h X Y.obj hX Y.property) hK)
  refine DFunLike.congr_fun (hom_ext (f := (map₂OfTriangulated F h).flip (.of Y)) fun X ↦ ?_) _
  rw [AddMonoidHom.flip_apply, map₂OfTriangulated_of_of, mapOfTriangulated_of]

end Bifunctor

end TauCeti.AbelianK0
