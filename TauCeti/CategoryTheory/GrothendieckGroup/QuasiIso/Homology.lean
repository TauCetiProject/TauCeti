/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.Algebra.Homology.HomologicalComplex.ObjectProperty
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.QuasiIso.Basic
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.EulerCharacteristic.HomologySequence

/-!
# The homology class of a complex, and `K₀` of bounded complexes

Let `A` be an abelian category and `S` a class of objects of `A` which contains zero and is closed
under kernels, cokernels and finite products, so that it is an abelian category itself. For a class
`P` of cochain complexes with finitely many nonzero homology objects, all in `S`, the **homology
class map**

`QuasiIsoK0 P →+ K₀(S)`, `[K] ↦ ∑ n, (-1)ⁿ [Hⁿ(K)]`

is well defined: quasi-isomorphisms preserve homology, and a short exact sequence of complexes has a
long exact homology sequence in `S`.

If `P` consists of all bounded complexes with terms in a larger class `T`, closed under cokernels,
and homology in `S`, then the homology class map is an isomorphism, with inverse `[X] ↦ [X[0]]`. The
only thing to prove is that the classes `[X[0]]` generate. If the bounded complex `K` vanishes in
degrees `< n`, the exact sequence `0 ⟶ τ≤n K ⟶ K ⟶ K₃ ⟶ 0` gives `[K] = [Hⁿ(K)[-n]] + [τ≥(n+1) K]`,
where the truncation `τ≥(n+1) K` is shorter and has terms in `T`, as these are terms of `K` and one
cokernel. No condition on extensions is needed.

## Main definitions

* `TauCeti.QuasiIsoK0.homologyClass`: the homology class map.
* `TauCeti.QuasiIsoK0.ofSingle`: the map `K₀(S) →+ QuasiIsoK0 P`, `[X] ↦ [X[0]]`.
* `TauCeti.QuasiIsoK0.boundedComplexes T S`: the bounded complexes with terms in `T` and homology in
  `S`.
* `TauCeti.QuasiIsoK0.homologyClassEquiv`: the isomorphism
  `QuasiIsoK0 (boundedComplexes T S) ≃+ K₀(S)`.

## Main results

* `TauCeti.QuasiIsoK0.homologyClass_of`: the defining formula, over any finite set of degrees
  outside which the homology vanishes.
* `TauCeti.QuasiIsoK0.homologyClass_ofLE`, `TauCeti.QuasiIsoK0.map_ιOfLE_homologyClass`:
  compatibility with enlarging the class `P` of complexes and the class `S` of homology objects.
* `TauCeti.QuasiIsoK0.homologyClass_map`: naturality for exact functors.
* `TauCeti.QuasiIsoK0.homologyClass_of_quasiIso_single`: a resolution of `X` has homology class
  `[X]`.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
* C. Weibel, *The K-book*, Graduate Studies in Mathematics 145, Chapter II, Sections 6 and 9.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe w w' w'' w₁ v u

namespace TauCeti.QuasiIsoK0

variable {A : Type u} [Category.{v} A] [Abelian A] {P P' : ObjectProperty (CochainComplex A ℤ)}
  {S : ObjectProperty A} [S.ContainsZero] [S.IsClosedUnderKernels] [S.IsClosedUnderCokernels]
  [S.IsClosedUnderFiniteProducts] [EssentiallySmall.{w'} S.FullSubcategory]

section HomologyClass

variable (hP : ∀ K, P K → ∀ n, S (K.homology n))
  (hfin : ∀ K, P K → ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n))

/-- The alternating sum of the classes of the homology objects, as an additive invariant. -/
private noncomputable def homologyClassInvariant :
    AdditiveInvariant P (AbelianK0.{w'} S.FullSubcategory) where
  obj K := ∑ n ∈ (hfin _ K.property).choose,
    (n.negOnePow : ℤ) • AbelianK0.of ⟨K.obj.homology n, hP _ K.property n⟩
  map_shortExact T hT := AbelianK0.sum_negOnePow_of_homology_of_shortExact hT
    (hP _ T.X₁.property) (hP _ T.X₂.property) (hP _ T.X₃.property)
    (hfin _ T.X₁.property).choose_spec (hfin _ T.X₂.property).choose_spec
    (hfin _ T.X₃.property).choose_spec
  map_quasiIso K L f hf := by
    -- a quasi-isomorphism identifies the homology objects degreewise
    let e (n : ℤ) : K.obj.homology n ≅ L.obj.homology n := isoOfQuasiIsoAt (P.ι.map f) n
    have hK := (hfin _ K.property).choose_spec
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans
      (AbelianK0.sum_negOnePow_of_eq_of_isZero_of_prop (hP _ L.property)
        (fun n hn ↦ (hK n hn).of_iso (e n).symm) (hfin _ L.property).choose_spec)
    rw [AbelianK0.of_congr (S.isoMk (X := ⟨_, hP _ K.property n⟩)
      (Y := ⟨_, hP _ L.property n⟩) (e n))]

variable [EssentiallySmall.{w} P.FullSubcategory] [EssentiallySmall.{w''} P'.FullSubcategory]

/-- **The homology class map.** Let `P` be a class of complexes in an abelian category with only
finitely many nonzero homology objects, all lying in a class `S` of objects which contains zero and
is closed under kernels, cokernels and finite products. The homology class map
`QuasiIsoK0 P →+ K₀(S)` sends the class of a complex `K` to the alternating sum `∑ n, (-1)ⁿ [Hⁿ(K)]`
of the classes of its homology objects. -/
noncomputable def homologyClass : QuasiIsoK0 P →+ AbelianK0.{w'} S.FullSubcategory :=
  lift (homologyClassInvariant hP hfin)

/-- The homology class of a complex `K` is `∑ n ∈ s, (-1)ⁿ [Hⁿ(K)]`, for any finite set `s` of
degrees outside which the homology of `K` vanishes. -/
theorem homologyClass_of (K : P.FullSubcategory) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (K.obj.homology n)) :
    homologyClass hP hfin (of K) = ∑ n ∈ s, (n.negOnePow : ℤ) •
      (AbelianK0.of ⟨K.obj.homology n, hP _ K.property n⟩ : AbelianK0.{w'} S.FullSubcategory) :=
  (lift_of _ _).trans
    (AbelianK0.sum_negOnePow_of_eq_of_isZero_of_prop (hP _ K.property)
      (hfin _ K.property).choose_spec hs)

/-- The homology class of a complex quasi-isomorphic to an object `X` placed in degree `n`, for
instance of a resolution of `X`, is `(-1)ⁿ [X]`. -/
theorem homologyClass_of_quasiIso_single {K : CochainComplex A ℤ} (hK : P K) {X : A} (hX : S X)
    {n : ℤ} (f : K ⟶ (single A (.up ℤ) n).obj X) [QuasiIso f] :
    homologyClass hP hfin (of ⟨K, hK⟩) =
      (n.negOnePow : ℤ) • (AbelianK0.of ⟨X, hX⟩ : AbelianK0.{w'} S.FullSubcategory) := by
  have h (m : ℤ) (hm : m ∉ ({n} : Finset ℤ)) : IsZero (K.homology m) :=
    (isZero_single_obj_homology (.up ℤ) n X m (Finset.notMem_singleton.mp hm)).of_iso
      (isoOfQuasiIsoAt f m)
  rw [homologyClass_of hP hfin _ h, Finset.sum_singleton,
    AbelianK0.of_congr (S.isoMk (X := ⟨_, hP _ hK n⟩) (Y := ⟨X, hX⟩)
      (isoOfQuasiIsoAt f n ≪≫ singleObjHomologySelfIso (.up ℤ) n X))]

/-- The homology class of an object `X` placed in degree `n` is `(-1)ⁿ [X]`. -/
theorem homologyClass_of_single {X : A} (hX : S X) (n : ℤ) (h : P ((single A (.up ℤ) n).obj X)) :
    homologyClass hP hfin (of ⟨_, h⟩) =
      (n.negOnePow : ℤ) • (AbelianK0.of ⟨X, hX⟩ : AbelianK0.{w'} S.FullSubcategory) :=
  homologyClass_of_quasiIso_single hP hfin h hX (𝟙 _)

/-- The homology class map is compatible with enlarging the class of complexes. -/
@[simp]
theorem homologyClass_ofLE (h : P' ≤ P) (x : QuasiIsoK0 P') :
    homologyClass hP hfin (ofLE h x) =
      (homologyClass (fun K hK ↦ hP K (h K hK)) (fun K hK ↦ hfin K (h K hK)) x :
        AbelianK0.{w'} S.FullSubcategory) := by
  have key : (homologyClass hP hfin).comp (ofLE h) = homologyClass (S := S)
      (fun K hK ↦ hP K (h K hK)) (fun K hK ↦ hfin K (h K hK)) :=
    hom_ext fun K ↦ by
      obtain ⟨s, hs⟩ := hfin _ (h _ K.property)
      rw [AddMonoidHom.comp_apply, ofLE_of, homologyClass_of hP hfin _ hs]
      exact (homologyClass_of (fun K hK ↦ hP K (h K hK)) _ K hs).symm
  exact DFunLike.congr_fun key x

/-- The homology class map is compatible with enlarging the class of homology objects from `S` to
`S'`: the homology class in `K₀(S')` is the image of the one in `K₀(S)` under the inclusion. -/
theorem map_ιOfLE_homologyClass {S' : ObjectProperty A} [S'.ContainsZero] [S'.IsClosedUnderKernels]
    [S'.IsClosedUnderCokernels] [S'.IsClosedUnderFiniteProducts]
    [EssentiallySmall.{w'} S'.FullSubcategory] (h : S ≤ S')
    [PreservesFiniteLimits (ObjectProperty.ιOfLE h)]
    [PreservesFiniteColimits (ObjectProperty.ιOfLE h)] (x : QuasiIsoK0 P) :
    AbelianK0.map (ObjectProperty.ιOfLE h) (homologyClass hP hfin x) =
      (homologyClass (fun K hK n ↦ h _ (hP K hK n)) hfin x :
        AbelianK0.{w'} S'.FullSubcategory) := by
  refine DFunLike.congr_fun (hom_ext
    (f := (AbelianK0.map (ObjectProperty.ιOfLE h)).comp (homologyClass hP hfin))
    (g := homologyClass (fun K hK n ↦ h _ (hP K hK n)) hfin) fun K ↦ ?_) x
  obtain ⟨s, hs⟩ := hfin _ K.property
  rw [AddMonoidHom.comp_apply, homologyClass_of hP hfin _ hs, homologyClass_of _ hfin _ hs, map_sum]
  simp only [map_zsmul, AbelianK0.map_of]
  -- `ιOfLE` keeps the underlying object
  rfl

/-- **The homology class map is natural for exact functors.** Let `F : A ⥤ B` be a functor that
preserves homology, and suppose that the termwise extension of `F` respects the relations between
the complexes in `P` and those in the class `Q` of complexes in `B`. If `F` restricts to an exact
functor `G` from the class `S` of homology objects in `A` to the class `S'` in `B`, then the
homology class of `F K` is the image under `G` of the homology class of `K`. -/
theorem homologyClass_map {B : Type*} [Category* B] [Abelian B] (F : A ⥤ B)
    [F.PreservesZeroMorphisms] [F.PreservesHomology] {Q : ObjectProperty (CochainComplex B ℤ)}
    [EssentiallySmall.{w''} Q.FullSubcategory] {S' : ObjectProperty B} [S'.ContainsZero]
    [S'.IsClosedUnderKernels] [S'.IsClosedUnderCokernels] [S'.IsClosedUnderFiniteProducts]
    [EssentiallySmall.{w₁} S'.FullSubcategory] (hQ : ∀ K, Q K → ∀ n, S' (K.homology n))
    (hfin' : ∀ K, Q K → ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n))
    (hF : PreservesRelations P Q (F.mapHomologicalComplex (.up ℤ)))
    (G : S.FullSubcategory ⥤ S'.FullSubcategory) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : G ⋙ S'.ι ≅ S.ι ⋙ F) (x : QuasiIsoK0 P) :
    homologyClass hQ hfin' (map hF x) =
      (AbelianK0.map G (homologyClass hP hfin x) : AbelianK0.{w₁} S'.FullSubcategory) := by
  refine DFunLike.congr_fun (hom_ext (f := (homologyClass hQ hfin').comp (map hF))
    (g := (AbelianK0.map G).comp (homologyClass hP hfin)) fun K ↦ ?_) x
  obtain ⟨s, hs⟩ := hfin _ K.property
  let u (n : ℤ) : ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology n ≅
      F.obj (K.obj.homology n) :=
    (F.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) n).app K.obj
  rw [AddMonoidHom.comp_apply, map_of, AddMonoidHom.comp_apply, homologyClass_of hP hfin _ hs,
    homologyClass_of hQ hfin' _ fun n hn ↦ (F.map_isZero (hs n hn)).of_iso (u n), map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_zsmul, AbelianK0.map_of]
  exact congrArg _ (AbelianK0.of_congr
    (S'.isoMk (u n ≪≫ (e.app ⟨K.obj.homology n, hP _ K.property n⟩).symm)))

end HomologyClass

section Single

variable [EssentiallySmall.{w} P.FullSubcategory]
  (hP : ∀ X, S X → P ((single A (.up ℤ) 0).obj X))

/-- The homomorphism `K₀(S) →+ QuasiIsoK0 P` which sends the class of an object `X` of `S` to the
class of the complex `X` concentrated in degree `0`, for a class `P` which contains these
complexes. -/
noncomputable def ofSingle : AbelianK0.{w'} S.FullSubcategory →+ QuasiIsoK0 P :=
  AbelianK0.lift
    { obj X := of ⟨_, hP _ X.property⟩
      map_shortExact _ hT :=
        of_shortExact ((hT.map_of_exact S.ι).map_of_exact (single A (.up ℤ) 0)) _ _ _ }

@[simp]
theorem ofSingle_of (X : S.FullSubcategory) :
    ofSingle hP (AbelianK0.of X) = of ⟨_, hP _ X.property⟩ :=
  AbelianK0.lift_of _ X

/-- The homology class map is a left inverse of the map `[X] ↦ [X[0]]`. -/
@[simp]
theorem homologyClass_ofSingle (hP' : ∀ K, P K → ∀ n, S (K.homology n))
    (hfin : ∀ K, P K → ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n))
    (x : AbelianK0.{w'} S.FullSubcategory) : homologyClass hP' hfin (ofSingle hP x) = x := by
  refine DFunLike.congr_fun (AbelianK0.hom_ext
    (f := (homologyClass hP' hfin).comp (ofSingle hP)) (g := .id _) fun X ↦ ?_) x
  simp [homologyClass_of_single hP' hfin X.property]

end Single

section Bounded

/-- The bounded cochain complexes with terms in `T` and homology in `S`, for two classes `S` and `T`
of objects of an abelian category. -/
abbrev boundedComplexes (T S : ObjectProperty A) : ObjectProperty (CochainComplex A ℤ) :=
  CochainComplex.bounded A ⊓ (termsIn T (.up ℤ) ⊓ homologyIn S (.up ℤ))

variable {T : ObjectProperty A}

omit [S.ContainsZero] [S.IsClosedUnderKernels] [S.IsClosedUnderCokernels]
  [S.IsClosedUnderFiniteProducts] [EssentiallySmall.{w'} S.FullSubcategory] in
/-- A complex lies in `boundedComplexes T S` if and only if it is bounded, its terms lie in `T` and
its homology objects lie in `S`. -/
theorem boundedComplexes_iff {K : CochainComplex A ℤ} : boundedComplexes T S K ↔
    CochainComplex.bounded A K ∧ (∀ i, T (K.X i)) ∧ ∀ n, S (K.homology n) :=
  Iff.rfl.and (termsIn_iff.and homologyIn_iff)

variable [T.ContainsZero] [T.IsClosedUnderCokernels]

omit [T.IsClosedUnderCokernels] [S.IsClosedUnderKernels] [S.IsClosedUnderFiniteProducts]
  [EssentiallySmall.{w'} S.FullSubcategory] in
/-- An object of `S ≤ T`, placed in one degree, is a bounded complex with terms in `T` and homology
in `S`. -/
theorem boundedComplexes_single [T.IsClosedUnderIsomorphisms] (hST : S ≤ T) {X : A} (hX : S X)
    (n : ℤ) : boundedComplexes T S ((single A (.up ℤ) n).obj X) :=
  boundedComplexes_iff.mpr ⟨CochainComplex.bounded_single n X,
    termsIn_iff.mp (termsIn_single_iff.mpr (hST _ hX)),
    homologyIn_iff.mp (homologyIn_single_iff.mpr hX)⟩

variable (hST : S ≤ T) [EssentiallySmall.{w} (boundedComplexes T S).FullSubcategory]

/-- The homomorphism `K₀(S) →+ QuasiIsoK0 (boundedComplexes T S)`, `[X] ↦ [X[0]]`. -/
private noncomputable abbrev ofSingleBounded :
    AbelianK0.{w'} S.FullSubcategory →+ QuasiIsoK0 (boundedComplexes T S) :=
  ofSingle fun _ hX ↦ boundedComplexes_single hST hX 0

/-- An object of `S` placed in any degree is, up to sign, equal in `QuasiIsoK0` to the same object
placed in degree `0`: the two-term complexes of its identity are acyclic. -/
private lemma of_single_mem_range_ofSingle {X : A} (hX : S X) (n : ℤ) :
    of ⟨_, boundedComplexes_single hST hX n⟩ ∈ (ofSingleBounded.{w, w'} hST).range := by
  have hsucc (i : ℤ) : (of ⟨_, boundedComplexes_single hST hX (i + 1)⟩ :
      QuasiIsoK0 (boundedComplexes T S)) = -of ⟨_, boundedComplexes_single hST hX i⟩ := by
    have hi : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hd : boundedComplexes T S (double (𝟙 X) hi) :=
      boundedComplexes_iff.mpr ⟨CochainComplex.bounded_double _ hi,
        termsIn_iff.mp ((termsIn_double_iff _ hi (by simp)).mpr ⟨hST _ hX, hST _ hX⟩),
        homologyIn_iff.mp (homologyIn_of_acyclic (acyclic_double_of_isIso _ hi (by simp)))⟩
    rw [eq_neg_iff_add_eq_zero, ← of_double (𝟙 X) hi (by simp) hd]
    exact of_double_eq_zero_of_isIso (𝟙 X) hi (by simp) hd
  induction n with
  | zero => exact ⟨.of ⟨X, hX⟩, ofSingle_of _ _⟩
  | succ i hi => exact hsucc i ▸ neg_mem hi
  | pred i hi =>
    have := hsucc (-(i : ℤ) - 1)
    simp only [sub_add_cancel] at this
    exact neg_mem_iff.mp (this ▸ hi)

/-- A bounded complex with terms in `T` and homology in `S` is, up to the relations of `QuasiIsoK0`,
a combination of objects of `S` placed in degree `0`. -/
private lemma of_mem_range_ofSingle (k : ℕ) (n m : ℤ) (hm : m < n + k) (K : CochainComplex A ℤ)
    (hK : boundedComplexes T S K) [K.IsStrictlyGE n] [K.IsStrictlyLE m] :
    of ⟨K, hK⟩ ∈ (ofSingleBounded.{w, w'} hST).range := by
  induction k generalizing n K with
  | zero =>
    have hK₀ (i : ℤ) : IsZero (K.X i) :=
      K.isZero_X_of_notMem_Icc n m (by rw [Finset.mem_Icc]; lia)
    exact of_eq_zero_of_isZero hK ((IsZero.iff_id_eq_zero _).mpr <| by
      ext i; exact (hK₀ i).eq_of_src _ _) ▸ zero_mem _
  | succ k ih =>
    obtain ⟨-, hT, hS⟩ := boundedComplexes_iff.mp hK
    -- `0 ⟶ τ≤n K ⟶ K ⟶ K₃ ⟶ 0`, where `K₃` is quasi-isomorphic to `τ≥(n+1) K`
    have hses := K.shortComplexTruncLE_shortExact n
    have hses' := (shortExact_iff_degreewise_shortExact _).mp hses
    -- the first term is the lowest homology object of `K`, placed in degree `n`
    obtain ⟨M, ⟨e⟩⟩ := (K.truncLE n).exists_iso_single n
    have hM : S M := S.prop_of_iso ((K.truncLEXIsoHomology n).symm ≪≫
      (eval A _ n).mapIso e ≪≫ singleObjXSelf (.up ℤ) n M) (hS n)
    have h₁ := ObjectProperty.prop_of_iso _ e.symm (boundedComplexes_single (T := T) hST hM n)
    let q := K.shortComplexTruncLEX₃ToTruncGE n (n + 1)
    have h₃ : boundedComplexes T S (K.shortComplexTruncLE n).X₃ := by
      refine boundedComplexes_iff.mpr
        ⟨(CochainComplex.bounded_iff _ _).mpr ⟨n, m, inferInstance, inferInstance⟩,
          fun i ↦ ?_, fun i ↦ ?_⟩
      · have := (hses' i).mono_f
        exact T.prop_of_isColimit_cokernelCofork (hses' i).gIsCokernel
          ((boundedComplexes_iff.mp h₁).2.1 i) (hT i)
      · by_cases hi : i ≤ n
        · exact S.prop_of_isZero ((K.shortComplexTruncLE n).X₃.isZero_of_isGE (n + 1) i)
        · have := K.quasiIsoAt_shortComplexTruncLE_g (ComplexShape.embeddingUpIntLE n) i
            fun j hj ↦ hi (by simp [← hj])
          exact S.prop_of_iso (isoOfQuasiIsoAt (K.shortComplexTruncLE n).g i) (hS i)
    have h₄ : boundedComplexes T S (K.truncGE (n + 1)) :=
      boundedComplexes_iff.mpr
        ⟨(CochainComplex.bounded_iff _ _).mpr ⟨n + 1, m, inferInstance, inferInstance⟩,
          termsIn_iff.mp (CochainComplex.termsIn_truncGE (termsIn_iff.mpr hT) _),
          fun i ↦ S.prop_of_iso (isoOfQuasiIsoAt q i) ((boundedComplexes_iff.mp h₃).2.2 i)⟩
    have h := of_shortExact hses h₁ hK h₃
    rw [of_eq_of_quasiIso q h₃ h₄] at h
    exact h ▸ add_mem
      (of_congr e h₁ (boundedComplexes_single hST hM n) ▸ of_single_mem_range_ofSingle hST hM n)
      (ih (n + 1) (by push_cast at hm; lia) _ h₄)

/-- **`K₀` of bounded complexes is `K₀` of their homology.** Let `S ≤ T` be classes of objects of an
abelian category, both containing zero, with `S` closed under kernels, cokernels and finite products
and `T` closed under cokernels. The homology class map `[K] ↦ ∑ n, (-1)ⁿ [Hⁿ(K)]` is an isomorphism
from the Grothendieck group of the bounded complexes with terms in `T` and homology in `S`, modulo
quasi-isomorphisms, to `K₀(S)`. Its inverse sends `[X]` to the class of `X` in degree `0`
(`TauCeti.QuasiIsoK0.homologyClassEquiv_symm_apply`). -/
noncomputable def homologyClassEquiv :
    QuasiIsoK0 (boundedComplexes T S) ≃+ AbelianK0.{w'} S.FullSubcategory :=
  (homologyClass (fun _ hK ↦ (boundedComplexes_iff.mp hK).2.2)
    fun _ hK ↦ CochainComplex.exists_finset_isZero_homology_of_bounded
      (boundedComplexes_iff.mp hK).1).toAddEquiv
      (ofSingle fun _ hX ↦ boundedComplexes_single hST hX 0)
    (hom_ext fun K ↦ by
      obtain ⟨n, m, _, _⟩ :=
        (CochainComplex.bounded_iff _ _).mp (boundedComplexes_iff.mp K.property).1
      obtain ⟨x, hx⟩ := of_mem_range_ofSingle hST (m - n + 1).toNat n m (by lia) K.obj K.property
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, ← hx, homologyClass_ofSingle])
    (AddMonoidHom.ext fun x ↦ homologyClass_ofSingle _ _ _ x)

@[simp]
theorem homologyClassEquiv_apply (x : QuasiIsoK0 (boundedComplexes T S)) :
    homologyClassEquiv.{w, w'} hST x = homologyClass (fun _ hK ↦ (boundedComplexes_iff.mp hK).2.2)
      (fun _ hK ↦ CochainComplex.exists_finset_isZero_homology_of_bounded
        (boundedComplexes_iff.mp hK).1) x := by
  rw [homologyClassEquiv, AddMonoidHom.toAddEquiv_apply]

@[simp]
theorem homologyClassEquiv_symm_apply (x : AbelianK0.{w'} S.FullSubcategory) :
    (homologyClassEquiv.{w, w'} hST).symm x =
      ofSingle (fun _ hX ↦ boundedComplexes_single hST hX 0) x := by
  rw [homologyClassEquiv, AddMonoidHom.toAddEquiv_symm_apply]

end Bounded

end TauCeti.QuasiIsoK0
