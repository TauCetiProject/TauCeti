/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Basic
-- The component formula `Functor.rightDerivedFunctorPlusUnit_app` mentions auxiliary proofs
-- that are private to its module.
import all Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import TauCeti.Algebra.Homology.HomologicalComplex.ObjectProperty

/-!
# Right acyclic objects and Leray's acyclicity lemma

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives. An object `B` of `C` is *right acyclic* for `F`
(`CategoryTheory.Functor.IsRightAcyclic`) when the cohomology of Mathlib's bounded below right
derived functor `F.rightDerivedFunctorPlus` at `B` placed in degree `0` vanishes in every positive
degree. Equivalently, the classical right derived functors `RⁿF(B)` vanish for `n > 0`
(`CategoryTheory.Functor.isRightAcyclic_iff`); in particular the notion does not depend on the
choice of derived categories.

Injective objects are right acyclic, and so is every object when `F` is exact. Right acyclic
objects contain the zero objects and are closed under isomorphisms and direct summands, and, by
the long exact sequence of right derived functors, under extensions, hence under finite direct
sums (`ObjectProperty.prop_biprod`); these are registered as instances of Mathlib's
`ObjectProperty` closure classes. They are also closed under cokernels of monomorphisms between
right acyclic objects (`CategoryTheory.Functor.isRightAcyclic_X₃_of_shortExact`). A left exact
functor sends a short exact sequence whose first term is right acyclic to a short exact
sequence, as the long exact sequence shows
(`CategoryTheory.Functor.shortExact_map_of_isZero_rightDerived_one`).

So right acyclic objects form a class adapted to a left exact functor in the sense of
`CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app`, which gives **Leray's acyclicity
lemma** (`CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic`): for a
left exact `F` and a bounded below complex `L` of right acyclic objects, the map
`F(L) ⟶ RF(L)` is an isomorphism in the bounded below derived category of `D`, and likewise for
the unit `F.rightDerivedFunctorPlusUnith` on the bounded below homotopy category
(`CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnith_app_of_isRightAcyclic`). Thus such
complexes compute the right derived functor, as injective complexes do. Consequently, a left exact
functor preserves quasi-isomorphisms between bounded below complexes of right acyclic objects
(`CategoryTheory.Functor.quasiIso_mapCochainComplexPlus_of_isRightAcyclic`). Conversely, for a left
exact `F`, an object `B` is right acyclic exactly when `F(B[0]) ⟶ RF(B[0])` is an isomorphism
(`CategoryTheory.Functor.isRightAcyclic_iff_isIso_rightDerivedFunctorPlusUnit_app_single`). If the
map is an isomorphism, then `B` is right acyclic also when `F` is not left exact
(`CategoryTheory.Functor.isRightAcyclic_of_isIso_rightDerivedFunctorPlusUnit_app_single`).
Also, the objects of any class adapted to `F` are right acyclic
(`CategoryTheory.Functor.isRightAcyclic_of_prop`).

## References

* The Stacks Project, Derived Categories, Lemma 13.16.4 (tag 015C) and Lemma 13.16.7
  (tag 015E).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Definition 2.4.1 and Exercise 2.4.3 (acyclic resolutions).
-/

public section

open CategoryTheory Limits DerivedCategory

universe w w' v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]

/-- An object `B` is *right acyclic* for an additive functor `F` when the cohomology of the
bounded below right derived functor `RF = F.rightDerivedFunctorPlus` at `B` placed in degree `0`
vanishes in every positive degree. By `CategoryTheory.Functor.isRightAcyclic_iff`, this says that
the classical right derived functors `RⁿF(B)` vanish for `n > 0`. -/
def IsRightAcyclic (B : C) : Prop :=
  ∀ i : ℤ, 0 < i → IsZero ((Plus.homologyFunctor D i).obj
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj B)))

/-- An object is right acyclic for `F` if and only if the classical right derived functors
`RⁿF` vanish on it for `n > 0`. -/
lemma isRightAcyclic_iff (B : C) :
    F.IsRightAcyclic B ↔ ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj B) := by
  refine ⟨fun h n ↦ ?_, fun h i hi ↦ ?_⟩
  · exact (h ((n + 1 : ℕ) : ℤ) (by lia)).of_iso
      ((F.rightDerivedFunctorPlusHomologyIso (n + 1)).app B).symm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ((n + 1 : ℕ) : ℤ) := ⟨i.toNat - 1, by lia⟩
    exact (h n).of_iso ((F.rightDerivedFunctorPlusHomologyIso (n + 1)).app B)

variable {F} in
/-- The classical right derived functors `RⁿF`, `n > 0`, vanish on a right acyclic object. -/
lemma IsRightAcyclic.isZero_rightDerived_obj {B : C} (hB : F.IsRightAcyclic B) (n : ℕ)
    (hn : 0 < n) : IsZero ((F.rightDerived n).obj B) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simpa using (F.isRightAcyclic_iff B).1 hB m

/-- Right acyclicity is invariant under isomorphism. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms F.IsRightAcyclic where
  of_iso e hB := (F.isRightAcyclic_iff _).2 fun n ↦
    ((F.isRightAcyclic_iff _).1 hB n).of_iso ((F.rightDerived (n + 1)).mapIso e.symm)

/-- Injective objects are right acyclic for every additive functor. -/
lemma isRightAcyclic_of_injective (B : C) [Injective B] : F.IsRightAcyclic B :=
  (F.isRightAcyclic_iff B).2 fun n ↦ F.isZero_rightDerived_obj_injective_succ n B

/-- Zero objects are right acyclic for every additive functor; with closure under isomorphisms,
`ObjectProperty.prop_of_isZero` applies to every zero object. -/
instance : ObjectProperty.ContainsZero F.IsRightAcyclic where
  exists_zero := ⟨_, isZero_zero C,
    (F.isRightAcyclic_iff _).2 fun n ↦ (F.rightDerived (n + 1)).map_isZero (isZero_zero C)⟩

/-- Every object is right acyclic for an exact functor. -/
lemma isRightAcyclic_of_preservesHomology [F.PreservesHomology] (B : C) : F.IsRightAcyclic B :=
  (F.isRightAcyclic_iff B).2 (F.isZero_rightDerived_succ B)

/-- A direct summand of a right acyclic object is right acyclic: if `B` is a retract of a right
acyclic object `B'`, then `B` is right acyclic. -/
instance : ObjectProperty.IsStableUnderRetracts F.IsRightAcyclic where
  of_retract {B B'} h hB' := (F.isRightAcyclic_iff B).2 fun n ↦ (IsZero.iff_id_eq_zero _).2 <| by
    let h' := h.map (F.rightDerived (n + 1))
    rw [← h'.retract, ((F.isRightAcyclic_iff B').1 hB' n).eq_of_src h'.r 0, comp_zero]

/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` whose first two terms are right acyclic,
the third term is right acyclic: `R^{n+1}F(X₃)` sits between `R^{n+1}F(X₂)` and `R^{n+2}F(X₁)`
in the long exact sequence of right derived functors. -/
lemma isRightAcyclic_X₃_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : F.IsRightAcyclic S.X₁) (h₂ : F.IsRightAcyclic S.X₂) : F.IsRightAcyclic S.X₃ :=
  (F.isRightAcyclic_iff _).2 fun n ↦
    (F.rightDerived_exact₃ hS (n + 1) (n + 2) rfl).isZero_X₂
      (((F.isRightAcyclic_iff _).1 h₂ n).eq_of_src _ _)
      ((h₁.isZero_rightDerived_obj (n + 2) (by lia)).eq_of_tgt _ _)

/-- Right acyclic objects are closed under extensions: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` whose outer terms are right acyclic, the middle term is right acyclic.
Hence `ObjectProperty.prop_biprod` shows that finite direct sums of right acyclic objects are
right acyclic. -/
instance : ObjectProperty.IsClosedUnderExtensions F.IsRightAcyclic where
  prop_X₂_of_shortExact hS h₁ h₃ := (F.isRightAcyclic_iff _).2 fun n ↦
    (F.rightDerived_exact₂ hS (n + 1)).isZero_X₂
      (((F.isRightAcyclic_iff _).1 h₁ n).eq_of_src _ _)
      (((F.isRightAcyclic_iff _).1 h₃ n).eq_of_tgt _ _)

/-- **Leray's acyclicity lemma.** For a left exact functor `F` and a bounded below complex `L`
whose terms are right acyclic for `F`, the map `F(L) ⟶ RF(L)` is an isomorphism in the bounded
below derived category of `D`. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic [PreservesFiniteLimits F]
    (L : CochainComplex.Plus C) (hL : ∀ n : ℤ, F.IsRightAcyclic (L.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app L) :=
  F.isIso_rightDerivedFunctorPlusUnit_app F.IsRightAcyclic
    (fun _ hS h₁ h₂ ↦ F.isRightAcyclic_X₃_of_shortExact hS h₁ h₂)
    (fun _ hS h₁ _ ↦ F.shortExact_map_of_isZero_rightDerived_one hS
      (h₁.isZero_rightDerived_obj 1 one_pos))
    (fun Y _ ↦ F.isRightAcyclic_of_injective Y) L hL

/-- **Leray's acyclicity lemma** in the bounded below homotopy category: for a left exact
functor `F` and an object `K` of the bounded below homotopy category whose terms are right acyclic
for `F`, the map `F(K) ⟶ RF(K)` of `F.rightDerivedFunctorPlusUnith` is an isomorphism. -/
theorem isIso_rightDerivedFunctorPlusUnith_app_of_isRightAcyclic [PreservesFiniteLimits F]
    (K : HomotopyCategory.Plus C) (hK : ∀ n : ℤ, F.IsRightAcyclic (K.obj.as.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnith.app K) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  have h := F.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic L hK
  -- the unit on complexes is the unit on the homotopy category up to isomorphisms
  rwa [F.rightDerivedFunctorPlusUnit_app, isIso_comp_left_iff, isIso_comp_left_iff,
    isIso_comp_right_iff] at h

/-- A left exact functor sends quasi-isomorphisms between bounded below complexes of
right acyclic objects to quasi-isomorphisms. -/
theorem quasiIso_mapCochainComplexPlus_of_isRightAcyclic [PreservesFiniteLimits F]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) [QuasiIso f.hom]
    (hK : ∀ n, F.IsRightAcyclic (K.obj.X n)) (hL : ∀ n, F.IsRightAcyclic (L.obj.X n)) :
    QuasiIso (F.mapCochainComplexPlus.map f).hom := by
  have := F.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic K hK
  have := F.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic L hL
  exact F.quasiIso_mapCochainComplexPlus_of_isIso_rightDerivedFunctorPlusUnit_app f

/-- If the map `F(B[0]) ⟶ RF(B[0])` is an isomorphism, then `B` is right acyclic for the additive
functor `F`. Here `B[0]` is the single complex `(CochainComplex.singleFunctor C 0).obj B`, regarded
as a bounded below complex. For a left exact `F` the converse holds, see
`CategoryTheory.Functor.isRightAcyclic_iff_isIso_rightDerivedFunctorPlusUnit_app_single`. -/
theorem isRightAcyclic_of_isIso_rightDerivedFunctorPlusUnit_app_single (B : C)
    [IsIso (F.rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor C 0).obj B, 0, inferInstance⟩)] : F.IsRightAcyclic B := by
  intro i hi
  let K : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj B, 0, inferInstance⟩
  -- `B[0]` in the bounded below derived category is the localization of `K`
  let e : (Plus.singleFunctor C 0).obj B ≅ Plus.Q.obj K :=
    Plus.ι.preimageIso ((Plus.singleFunctorιIso C 0).app B ≪≫
      (singleFunctorIsoCompQ C 0).app B ≪≫ ((Plus.QCompιIso C).app K).symm)
  -- so `Hⁱ(RF(B[0]))` is the cohomology of the complex `F(B[0])`, which is zero in degree `i`
  refine IsZero.of_iso ?_ ((Plus.homologyFunctor D i).mapIso
    (F.rightDerivedFunctorPlus.mapIso e ≪≫ (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm))
  -- the cohomology of a localized complex is the cohomology of the complex itself
  refine IsZero.of_iso ?_ ((homologyFunctor D i).mapIso ((Plus.QCompιIso D).app _) ≪≫
    (homologyFunctorFactors D i).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 B i (by lia)))

/-- For a left exact functor `F`, an object `B` is right acyclic if and only if the map
`F(B[0]) ⟶ RF(B[0])` is an isomorphism, that is, `RF(B[0]) ≅ F(B)[0]` through this map. Here
`B[0]` is the single complex `(CochainComplex.singleFunctor C 0).obj B`, regarded as a bounded
below complex. -/
theorem isRightAcyclic_iff_isIso_rightDerivedFunctorPlusUnit_app_single [PreservesFiniteLimits F]
    (B : C) : F.IsRightAcyclic B ↔ IsIso (F.rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor C 0).obj B, 0, inferInstance⟩) := by
  refine ⟨fun h ↦ F.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic _ fun n ↦ ?_,
    fun _ ↦ F.isRightAcyclic_of_isIso_rightDerivedFunctorPlusUnit_app_single B⟩
  exact (HomologicalComplex.termsIn_iff.mp
    ((HomologicalComplex.termsIn_single_iff (c := ComplexShape.up ℤ) (n := (0 : ℤ))).mpr h)) n

/-- **Objects of an adapted class are right acyclic.** Let `P` be a class
of objects containing the injective objects, closed under cokernels of
monomorphisms, on whose short exact sequences `F` is exact. Then the objects of `P` are right
acyclic for `F`. -/
theorem isRightAcyclic_of_prop (P : ObjectProperty C)
    (hP : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hF : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → (S.map F).ShortExact)
    (hinj : ∀ Y : C, Injective Y → P Y) {B : C} (hB : P B) : F.IsRightAcyclic B := by
  have : P.IsClosedUnderIsomorphisms := by
    refine ⟨fun {X Y} e hX ↦ ?_⟩
    apply hP (ShortComplex.mk (0 : _ ⟶ X) e.hom zero_comp) _
      (hinj _ (isZero_zero C).injective) hX
    exact ⟨(ShortComplex.exact_iff_mono _ rfl).2 inferInstance⟩
  have : P.ContainsZero := ⟨_, isZero_zero C, hinj _ (isZero_zero C).injective⟩
  have : IsIso (F.rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor C 0).obj B, 0, inferInstance⟩) :=
    F.isIso_rightDerivedFunctorPlusUnit_app P hP hF hinj _
      (HomologicalComplex.termsIn_iff.mp
        ((HomologicalComplex.termsIn_single_iff (c := ComplexShape.up ℤ) (n := (0 : ℤ))).mpr hB))
  exact F.isRightAcyclic_of_isIso_rightDerivedFunctorPlusUnit_app_single B

end CategoryTheory.Functor
