/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.Algebra.Homology.Monoidal.KFlat.HomologicalFunctor
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Tor amplitude

Let `C` be an abelian braided monoidal category in which K-flat complexes form a left derivability
structure, so that the derived tensor product `TauCeti.derivedTensor C` is defined; for example
modules over a commutative ring, or sheaves of such modules on a site. An object `K` of the derived
category has *Tor amplitude in* `[a, b]` when, for every object `N` of `C` placed in degree `0`, the
cohomology of `K ⊗ᴸ N` vanishes outside the degrees `a ≤ n ≤ b`. It has *finite Tor amplitude* when
it has Tor amplitude in some interval. Both are properties of objects of the derived category, so
they are invariant under quasi-isomorphism by construction.

An object with Tor amplitude in `[a, b]` has cohomology in `[a, b]`, by taking `N` to be the unit.
A complex of flat objects concentrated in degrees `[a, b]` has Tor amplitude in `[a, b]`, and so
does every object with cohomology in `[a, b]` when all objects of `C` are flat. As
`K ↦ Hⁿ(K ⊗ᴸ N)` is homological, two out of three objects in a distinguished triangle determine a
bound for the third, and the objects of finite Tor amplitude form a triangulated subcategory.

## Main definitions

* `DerivedCategory.torAmplitude C a b`: the objects with Tor amplitude in `[a, b]`.
* `DerivedCategory.finiteTorAmplitude C`: the objects of finite Tor amplitude.

## Main results

* `DerivedCategory.torAmplitude_shift_iff`: Tor amplitude of a shift.
* `DerivedCategory.torAmplitude_obj₁_of_distTriang`,
  `DerivedCategory.torAmplitude_obj₂_of_distTriang` and
  `DerivedCategory.torAmplitude_obj₃_of_distTriang`: Tor amplitude in distinguished triangles.
* `DerivedCategory.torAmplitude_obj₁_of_iso_of_distTriang`: if the outer terms of a distinguished
  triangle are isomorphic and of finite Tor amplitude, they have the Tor amplitude of the middle
  one.
* `DerivedCategory.isTriangulated_finiteTorAmplitude`: objects of finite Tor amplitude form a
  triangulated subcategory.
* `DerivedCategory.torAmplitude_Q_obj_of_flat`: bounded complexes of flat objects.
* `DerivedCategory.torAmplitude_iff_isGE_and_isLE_of_forall_flat` and
  `DerivedCategory.finiteTorAmplitude_eq_bounded_of_forall_flat`: when every object of `C` is flat,
  Tor amplitude is a condition on cohomology and finite Tor amplitude is boundedness.

## References

* The Stacks Project, Cohomology on Sites, Tag 08FZ, and More on Algebra, Tag 0651.
-/

public section

noncomputable section

universe w

open CategoryTheory CategoryTheory.Limits HomologicalComplex Pretriangulated
open scoped MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The total tensor product of a complex concentrated in degrees `[a, b]` with an object placed in
degree `0` vanishes outside the degrees `[a, b]`. -/
lemma CochainComplex.isZero_tensorObj_single_zero_X (K : CochainComplex C ℤ) {a b : ℤ}
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] (N : C)
    [HasTensor K ((single C (.up ℤ) 0).obj N)] {n : ℤ} (hn : n < a ∨ b < n) :
    IsZero ((tensorObj K ((single C (.up ℤ) 0).obj N)).X n) := by
  rw [IsZero.iff_id_eq_zero]
  refine mapBifunctor.hom_ext fun p q h ↦ IsZero.eq_of_src ?_ _ _
  by_cases hq : q = 0
  · obtain rfl : p = n := by simpa [hq] using h
    exact (MonoidalCategory.tensorRight _).map_isZero
      (hn.elim (K.isZero_of_isStrictlyGE a p ·) (K.isZero_of_isStrictlyLE b p ·))
  · exact (MonoidalCategory.tensorLeft _).map_isZero (isZero_single_obj_X _ _ _ _ hq)

variable [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

namespace DerivedCategory

open TauCeti

variable (C) in
/-- The objects `K` of the derived category with **Tor amplitude in `[a, b]`**: for every object
`N` of `C`, the cohomology of the derived tensor product `K ⊗ᴸ N` vanishes outside the degrees
`a ≤ n ≤ b`. -/
def torAmplitude (a b : ℤ) : ObjectProperty (DerivedCategory C) := fun K ↦
  ∀ (N : C) (n : ℤ), n < a ∨ b < n →
    IsZero ((homologyFunctor C n).obj (((derivedTensor C).obj K).obj ((singleFunctor C 0).obj N)))

variable (C) in
/-- The objects of **finite Tor amplitude**: those with Tor amplitude in `[a, b]` for some integers
`a` and `b`. -/
def finiteTorAmplitude : ObjectProperty (DerivedCategory C) := fun K ↦
  ∃ a b : ℤ, torAmplitude C a b K

variable {a b : ℤ} {K : DerivedCategory C}

/-- The defining condition of Tor amplitude in `[a, b]`. -/
lemma torAmplitude_iff :
    torAmplitude C a b K ↔ ∀ (N : C) (n : ℤ), n < a ∨ b < n →
      IsZero ((homologyFunctor C n).obj
        (((derivedTensor C).obj K).obj ((singleFunctor C 0).obj N))) :=
  .rfl

/-- Tor amplitude in `[a, b]` in terms of the canonical t-structure. -/
lemma torAmplitude_iff_forall_isGE_and_isLE :
    torAmplitude C a b K ↔ ∀ N : C,
      (((derivedTensor C).obj K).obj ((singleFunctor C 0).obj N)).IsGE a ∧
        (((derivedTensor C).obj K).obj ((singleFunctor C 0).obj N)).IsLE b := by
  simp only [torAmplitude_iff, isGE_iff, isLE_iff, or_imp, forall_and]

/-- The defining condition of finite Tor amplitude. -/
lemma finiteTorAmplitude_iff : finiteTorAmplitude C K ↔ ∃ a b : ℤ, torAmplitude C a b K :=
  .rfl

/-- Tor amplitude in `[a, b]` implies Tor amplitude in every larger interval. -/
lemma torAmplitude_mono {a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    torAmplitude C a b ≤ torAmplitude C a' b' := fun _ h N n hn ↦
  h N n (hn.imp (·.trans_le ha) hb.trans_lt)

lemma torAmplitude_le_finiteTorAmplitude (a b : ℤ) :
    torAmplitude C a b ≤ finiteTorAmplitude C := fun _ h ↦ ⟨a, b, h⟩

instance isStableUnderRetracts_torAmplitude (a b : ℤ) :
    (torAmplitude C a b).IsStableUnderRetracts where
  of_retract r h N n hn := by
    have r' := r.map ((derivedTensor C).flip.obj ((singleFunctor C 0).obj N) ⋙ homologyFunctor C n)
    exact (IsZero.iff_id_eq_zero _).2
      (r'.retract.symm.trans (by rw [(h N n hn).eq_of_tgt r'.i 0, zero_comp]))

instance isStableUnderRetracts_finiteTorAmplitude :
    (finiteTorAmplitude C).IsStableUnderRetracts where
  of_retract r := fun ⟨a, b, h⟩ ↦ ⟨a, b, (torAmplitude C a b).prop_of_retract r h⟩

/-- Shifting an object shifts the cohomology of its derived tensor products. -/
private lemma isZero_homologyFunctor_derivedTensor_shift_iff (K N : DerivedCategory C) (m n : ℤ) :
    IsZero ((homologyFunctor C n).obj (((derivedTensor C).obj (K⟦m⟧)).obj N)) ↔
      IsZero ((homologyFunctor C (n + m)).obj (((derivedTensor C).obj K).obj N)) := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso N
  let L := Q.objPreimage K
  let i : Q.obj L ≅ K := Q.objObjPreimageIso K
  refine (((homologyFunctor C n).mapIso (((derivedTensor C).mapIso
    ((Q.commShiftIso m).app L ≪≫ (shiftFunctor _ m).mapIso i).symm).app N ≪≫
      ((derivedTensor C).obj _).mapIso e.symm)) ≪≫
        (P.derivedTensorHomologyKFlatIso n).app (L⟦m⟧) ≪≫
          (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapIso
            (CochainComplex.mapBifunctorShift₁Iso L P (MonoidalCategory.curriedTensor C) m) ≪≫
              ((CochainComplex.ShiftSequence.shiftIso C m n (n + m) (add_comm _ _)).app
                (L ⊗ P))).isZero_iff.trans ?_
  exact (((homologyFunctor C (n + m)).mapIso (((derivedTensor C).mapIso i.symm).app N ≪≫
    ((derivedTensor C).obj _).mapIso e.symm)) ≪≫
      (P.derivedTensorHomologyKFlatIso (n + m)).app L).isZero_iff.symm

/-- The shift `K⟦m⟧` has Tor amplitude in `[a, b]` exactly when `K` has Tor amplitude in
`[a + m, b + m]`. -/
lemma torAmplitude_shift_iff (m : ℤ) :
    torAmplitude C a b (K⟦m⟧) ↔ torAmplitude C (a + m) (b + m) K := by
  simp only [torAmplitude_iff, isZero_homologyFunctor_derivedTensor_shift_iff]
  refine forall_congr' fun N ↦ ⟨fun h n hn ↦ ?_, fun h n hn ↦ h _ (by lia)⟩
  simpa using h (n - m) (by lia)

instance isStableUnderShift_finiteTorAmplitude : (finiteTorAmplitude C).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun _ ⟨a, b, h⟩ ↦
    ⟨a - m, b - m, (torAmplitude_shift_iff m).2 (by simpa using h)⟩⟩

section Triangle

variable {T : Triangle (DerivedCategory C)}

/-- If the outer terms of a distinguished triangle `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁⟦1⟧` have Tor amplitude in
`[a, b]`, then so does the middle one. -/
theorem torAmplitude_obj₂_of_distTriang (hT : T ∈ distTriang _) (h₁ : torAmplitude C a b T.obj₁)
    (h₃ : torAmplitude C a b T.obj₃) : torAmplitude C a b T.obj₂ := fun N n hn ↦
  (((derivedTensor C).flip.obj ((singleFunctor C 0).obj N) ⋙
    homologyFunctor C n).map_distinguished_exact T hT).isZero_of_both_zeros
      ((h₁ N n hn).eq_of_src _ _) ((h₃ N n hn).eq_of_tgt _ _)

/-- If `T₁` has Tor amplitude in `[a + 1, b + 1]` and `T₂` in `[a, b]`, for a distinguished triangle
`T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁⟦1⟧`, then `T₃` has Tor amplitude in `[a, b]`. -/
theorem torAmplitude_obj₃_of_distTriang (hT : T ∈ distTriang _)
    (h₁ : torAmplitude C (a + 1) (b + 1) T.obj₁) (h₂ : torAmplitude C a b T.obj₂) :
    torAmplitude C a b T.obj₃ :=
  torAmplitude_obj₂_of_distTriang (rot_of_distTriang _ hT) h₂ ((torAmplitude_shift_iff 1).2 h₁)

/-- If `T₂` has Tor amplitude in `[a, b]` and `T₃` in `[a - 1, b - 1]`, for a distinguished triangle
`T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁⟦1⟧`, then `T₁` has Tor amplitude in `[a, b]`. -/
theorem torAmplitude_obj₁_of_distTriang (hT : T ∈ distTriang _) (h₂ : torAmplitude C a b T.obj₂)
    (h₃ : torAmplitude C (a - 1) (b - 1) T.obj₃) : torAmplitude C a b T.obj₁ :=
  torAmplitude_obj₂_of_distTriang (inv_rot_of_distTriang _ hT)
    ((torAmplitude_shift_iff (-1)).2 h₃) h₂

/-- Let `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁⟦1⟧` be a distinguished triangle whose outer terms are isomorphic. If
they have finite Tor amplitude and the middle term has Tor amplitude in `[a, b]`, then the outer
terms have Tor amplitude in `[a, b]`: outside this interval, the cohomology of their derived tensor
products does not depend on the degree. -/
theorem torAmplitude_obj₁_of_iso_of_distTriang (hT : T ∈ distTriang _) (e : T.obj₃ ≅ T.obj₁)
    (h : finiteTorAmplitude C T.obj₁) (h₂ : torAmplitude C a b T.obj₂) :
    torAmplitude C a b T.obj₁ := by
  obtain ⟨a₀, b₀, h⟩ := h
  -- Raise the lower bound one step at a time, using the triangle for `T₁`.
  have hlow (k : ℕ) : ∃ b', torAmplitude C (min a (a₀ + k)) b' T.obj₁ := by
    induction k with
    | zero => exact ⟨b₀, torAmplitude_mono (by simp) le_rfl _ h⟩
    | succ k ih =>
      obtain ⟨b', h'⟩ := ih
      exact ⟨max b (b' + 1), torAmplitude_obj₁_of_distTriang hT
        (torAmplitude_mono (min_le_left _ _) (le_max_left _ _) _ h₂)
        (torAmplitude_mono (by lia) (by lia) _ ((torAmplitude C _ _).prop_of_iso e.symm h'))⟩
  -- Lower the upper bound one step at a time, using the triangle for `T₃`.
  have hup (k : ℕ) : ∃ a', torAmplitude C a' (max b (b₀ - k)) T.obj₁ := by
    induction k with
    | zero => exact ⟨a₀, torAmplitude_mono le_rfl (by simp) _ h⟩
    | succ k ih =>
      obtain ⟨a', h'⟩ := ih
      exact ⟨min a (a' - 1), (torAmplitude C _ _).prop_of_iso e (torAmplitude_obj₃_of_distTriang hT
        (torAmplitude_mono (by lia) (by lia) _ h')
        (torAmplitude_mono (min_le_left _ _) (le_max_left _ _) _ h₂))⟩
  obtain ⟨b', h₁⟩ := hlow (a - a₀).toNat
  obtain ⟨a', h₃⟩ := hup (b₀ - b).toNat
  exact fun N n hn ↦ hn.elim (fun hn ↦ h₁ N n (.inl (by lia))) fun hn ↦ h₃ N n (.inr (by lia))

end Triangle

section Model

/-- The cohomology of `K ⊗ᴸ N` vanishes outside `[a, b]` when `K` is a complex concentrated in
degrees `[a, b]` and the total tensor product `K ⊗ N` computes it. -/
private lemma isZero_homologyFunctor_derivedTensor_single (L : CochainComplex C ℤ)
    [L.IsStrictlyGE a] [L.IsStrictlyLE b] (N : C)
    (e : ((derivedTensor C).obj (Q.obj L)).obj (Q.obj ((single C (.up ℤ) 0).obj N)) ≅
      Q.obj (L ⊗ (single C (.up ℤ) 0).obj N)) {n : ℤ} (hn : n < a ∨ b < n) :
    IsZero ((homologyFunctor C n).obj
      (((derivedTensor C).obj (Q.obj L)).obj ((singleFunctor C 0).obj N))) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _
    (L.isZero_tensorObj_single_zero_X N hn)).of_iso
      ((homologyFunctor C n).mapIso
        (((derivedTensor C).obj _).mapIso ((singleFunctorIsoCompQ C 0).app N) ≪≫ e) ≪≫
          (homologyFunctorFactors C n).app _)

/-- A complex of flat objects concentrated in degrees `[a, b]` has Tor amplitude in `[a, b]`. -/
theorem torAmplitude_Q_obj_of_flat
    [∀ M : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft M)]
    (P : CochainComplex C ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i))] :
    torAmplitude C a b (Q.obj P) := fun N _ hn ↦
  have := P.isKFlat_of_bounded_flat a b
  isZero_homologyFunctor_derivedTensor_single P N (P.derivedTensorKFlatLeftIso _) hn

/-- A flat object placed in degree `n` has Tor amplitude in `[n, n]`. -/
theorem torAmplitude_singleFunctor_obj_of_flat (M : C) (n : ℤ)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft M)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft M)] :
    torAmplitude C n n ((singleFunctor C n).obj M) :=
  have := CochainComplex.isKFlat_single_of_flat M n
  (torAmplitude C n n).prop_of_iso ((singleFunctorIsoCompQ C n).app M).symm fun N _ hn ↦
    isZero_homologyFunctor_derivedTensor_single _ N
      (CochainComplex.derivedTensorKFlatLeftIso _ _) hn

variable (C) in
/-- The unit has Tor amplitude in `[0, 0]`. -/
theorem torAmplitude_singleFunctor_obj_tensorUnit :
    torAmplitude C 0 0 ((singleFunctor C 0).obj (𝟙_ C)) :=
  have := preservesFiniteLimits_of_natIso (MonoidalCategory.leftUnitorNatIso C).symm
  have := preservesFiniteColimits_of_natIso (MonoidalCategory.leftUnitorNatIso C).symm
  torAmplitude_singleFunctor_obj_of_flat (𝟙_ C) 0

/-- An object with Tor amplitude in `[a, b]` has cohomology in degrees `≥ a` and `≤ b`. -/
theorem isGE_and_isLE_of_torAmplitude (h : torAmplitude C a b K) : K.IsGE a ∧ K.IsLE b := by
  obtain ⟨h₁, h₂⟩ := torAmplitude_iff_forall_isGE_and_isLE.1 h (𝟙_ C)
  let e : ((derivedTensor C).obj K).obj ((singleFunctor C 0).obj (𝟙_ C)) ≅ K :=
    (derivedTensorRightUnitor C).app K
  exact ⟨TStructure.t.isGE_of_iso e a, TStructure.t.isLE_of_iso e b⟩

/-- Objects of finite Tor amplitude are bounded. -/
theorem finiteTorAmplitude_le_bounded : finiteTorAmplitude C ≤ TStructure.t.bounded :=
  fun _ ⟨a, b, h⟩ ↦
    ⟨⟨a, (isGE_and_isLE_of_torAmplitude h).1⟩, ⟨b, (isGE_and_isLE_of_torAmplitude h).2⟩⟩

/-- When every object of `C` is flat, an object has Tor amplitude in `[a, b]` exactly when its
cohomology vanishes outside `[a, b]`. -/
theorem torAmplitude_iff_isGE_and_isLE_of_forall_flat
    [∀ M : C, PreservesFiniteLimits (MonoidalCategory.tensorLeft M)]
    [∀ M : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft M)] :
    torAmplitude C a b K ↔ K.IsGE a ∧ K.IsLE b := by
  refine ⟨isGE_and_isLE_of_torAmplitude, fun ⟨_, _⟩ ↦ ?_⟩
  obtain ⟨L, _, _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE_of_isLE a b
  refine (torAmplitude C a b).prop_of_iso e.symm fun N _ hn ↦ ?_
  have := CochainComplex.isKFlat_single_of_flat N 0
  exact isZero_homologyFunctor_derivedTensor_single L N (L.derivedTensorKFlatRightIso _) hn

/-- When every object of `C` is flat, finite Tor amplitude is boundedness. -/
theorem finiteTorAmplitude_eq_bounded_of_forall_flat
    [∀ M : C, PreservesFiniteLimits (MonoidalCategory.tensorLeft M)]
    [∀ M : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft M)] :
    finiteTorAmplitude C = TStructure.t.bounded :=
  le_antisymm finiteTorAmplitude_le_bounded fun _ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
    ⟨a, b, torAmplitude_iff_isGE_and_isLE_of_forall_flat.2 ⟨ha, hb⟩⟩

end Model

/-- The zero object has Tor amplitude in every interval, even an empty one. -/
lemma torAmplitude_of_isZero (hK : IsZero K) (a b : ℤ) : torAmplitude C a b K := fun N n _ ↦
  ((derivedTensor C).flip.obj ((singleFunctor C 0).obj N) ⋙ homologyFunctor C n).map_isZero hK

/-- **Objects of finite Tor amplitude form a triangulated subcategory** of the derived category. -/
instance isTriangulated_finiteTorAmplitude : (finiteTorAmplitude C).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, 0, 0, torAmplitude_of_isZero (isZero_zero _) 0 0⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT ⟨a, b, h₁⟩ ⟨a', b', h₃⟩ ↦
    ⟨min a a', max b b', torAmplitude_obj₂_of_distTriang hT
      (torAmplitude_mono (min_le_left _ _) (le_max_left _ _) _ h₁)
      (torAmplitude_mono (min_le_right _ _) (le_max_right _ _) _ h₃)⟩

end DerivedCategory
