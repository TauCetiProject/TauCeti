/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Class
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Filtration.FiniteFlag.AdditiveFunction

/-!
# Dévissage for the Grothendieck group of an abelian category

Let `F : B ⥤ A` be a fully faithful exact functor between abelian categories. If every object of
`A` has a finite filtration whose factors come from `B`, then `F` induces an isomorphism
`K₀(B) ≃+ K₀(A)`. Its inverse sends the class of `X` to the sum of the classes of the factors of any
such filtration. The theorem is usually stated for an essential image closed under subobjects and
quotients. This follows from the other hypotheses
(`TauCeti.ExactStructure.isClosedUnderSubobjects_of_hasFiniteFlag`,
`TauCeti.ExactStructure.isClosedUnderQuotients_of_hasFiniteFlag`). The essential image need not be
closed under extensions.

The content is that this sum does not depend on the filtration, and is additive in `X`. Both follow
from the extension theorem for additive functions of
`TauCeti.CategoryTheory.Filtration.FiniteFlag.AdditiveFunction`, applied to the class in `K₀(B)` of
an object of the essential image.

## Main definitions

* `TauCeti.AbelianK0.devissageEquiv`: the isomorphism `K₀(B) ≃+ K₀(A)`.
* `TauCeti.AbelianK0.devissageEquivFullSubcategory`: the isomorphism `K₀(B) ≃+ K₀(Q)`, where `Q` is
  an abelian subcategory of `A` closed under subobjects and quotients whose objects have finite
  filtrations with factors from `B`. No condition is imposed on the other objects of `A`.

## Main results

* `TauCeti.AbelianK0.map_bijective_of_hasFiniteFlag` and
  `TauCeti.AbelianK0.map_ι_bijective_of_hasFiniteFlag`: dévissage for `F`, and for the inclusion of
  a full subcategory.
* `TauCeti.AbelianK0.devissageEquiv_symm_of_eq_sum` and
  `TauCeti.AbelianK0.devissageEquivFullSubcategory_symm_of_eq_sum`: the inverses as sums over a
  filtration.

## References

* D. Quillen, *Higher algebraic K-theory: I*, §5, Theorem 4, for the statement about `K`-theory
  spaces.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Theorem 6.3, for
  `K₀`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure

namespace TauCeti.AbelianK0

universe w w' w''

variable {A B : Type*} [Category* A] [Abelian A] [EssentiallySmall.{w} A] [Category* B] [Abelian B]
  [EssentiallySmall.{w'} B] (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- If every object of `A` has a finite flag whose factors are in the essential image of an exact
functor `F : B ⥤ A`, then `K₀(B) → K₀(A)` is surjective. -/
theorem map_surjective_of_hasFiniteFlag (h : ∀ X, (abelian A).hasFiniteFlag F.essImage X) :
    Function.Surjective (map F : AbelianK0.{w'} B →+ AbelianK0.{w} A) := by
  refine surjective_of_forall_of_mem_range fun X ↦ ?_
  refine (h X).induction_on (motive := fun X ↦ of X ∈ Set.range (map F))
    (fun hZ ↦ ⟨0, by rw [map_zero, of_eq_zero_of_isZero hZ]⟩) ?_
  rintro S hS ⟨x, hx⟩ ⟨Y, ⟨e⟩⟩
  exact ⟨x + of Y, by
    rw [map_add, hx, map_of, of_congr e, of_shortExact ((abelian_conflation _).mp hS)]⟩

section Devissage

variable [F.Full] [F.Faithful]

/-- **Dévissage for `K₀`.** Let `F : B ⥤ A` be a fully faithful exact functor between abelian
categories. If every object of `A` has a finite flag whose factors are in the essential image of
`F`, then `K₀(B) → K₀(A)` is bijective. -/
theorem map_bijective_of_hasFiniteFlag (h : ∀ X, (abelian A).hasFiniteFlag F.essImage X) :
    Function.Bijective (map F : AbelianK0.{w'} B →+ AbelianK0.{w} A) := by
  classical
  -- The essential image is closed under kernels and cokernels, so under subobjects and quotients.
  have : F.essImage.IsClosedUnderKernels :=
    ObjectProperty.isClosedUnderKernels_of_isClosedUnderLimitsOfShape _
  have : F.essImage.IsClosedUnderCokernels :=
    ObjectProperty.isClosedUnderCokernels_of_isClosedUnderColimitsOfShape _
  have := isClosedUnderSubobjects_of_hasFiniteFlag h
  have := isClosedUnderQuotients_of_hasFiniteFlag h
  refine ⟨?_, map_surjective_of_hasFiniteFlag F h⟩
  -- The class in `K₀(B)` of an object of the essential image is additive, so it extends to `A`.
  let v : A → AbelianK0.{w'} B := fun X ↦ if hX : F.essImage X then of hX.witness else 0
  have hv {X : A} {Y : B} (e : F.obj Y ≅ X) : v X = of Y :=
    have hX : F.essImage X := ⟨Y, ⟨e⟩⟩
    (dite_eq_left hX).trans (of_congr (F.preimageIso (hX.getIso ≪≫ e.symm)))
  have hadd : F.essImage.IsAdditiveOn v := (F.essImage.isAdditiveOn_iff v).mpr <| by
    rintro S hS ⟨Y₁, ⟨e₁⟩⟩ ⟨Y₂, ⟨e₂⟩⟩ ⟨Y₃, ⟨e₃⟩⟩
    let T := ShortComplex.mk (F.preimage (e₁.hom ≫ S.f ≫ e₂.inv))
      (F.preimage (e₂.hom ≫ S.g ≫ e₃.inv)) (F.map_injective (by simp))
    have hT : T.ShortExact := ShortExact.reflects_shortExact_of_faithful F <|
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁.symm e₂.symm e₃.symm
        (by simp [T]) (by simp [T])) hS
    rw [hv e₁, hv e₂, hv e₃, of_shortExact hT]
  obtain ⟨u, hu, huv, -⟩ := hadd.exists_isAdditiveOn_hasFiniteFlag
  let a : AdditiveInvariant A (AbelianK0.{w'} B) :=
    ⟨u, fun _ hS ↦ hu.map_shortExact hS (h _) (h _) (h _)⟩
  have ha : (lift a).comp (map F) = AddMonoidHom.id _ := hom_ext fun Y ↦ by
    simpa using (huv _ (F.obj_mem_essImage Y)).trans (hv (Iso.refl _))
  exact Function.LeftInverse.injective (g := lift a) (DFunLike.congr_fun ha)

/-- Dévissage for a full subcategory: if `P` contains zero and is closed under kernels, cokernels
and finite products, and every object of `A` has a finite flag with factors in `P`, then the
inclusion of the abelian category of objects with `P` induces a bijection on `K₀`. -/
theorem map_ι_bijective_of_hasFiniteFlag (P : ObjectProperty A) [P.ContainsZero]
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
    [EssentiallySmall.{w'} P.FullSubcategory] (h : ∀ X, (abelian A).hasFiniteFlag P X) :
    Function.Bijective (map P.ι : AbelianK0.{w'} P.FullSubcategory →+ AbelianK0.{w} A) :=
  map_bijective_of_hasFiniteFlag P.ι (by rwa [P.essImage_ι, P.isoClosure_eq_self])

/-- **The dévissage isomorphism** `K₀(B) ≃+ K₀(A)` induced by a fully faithful exact functor
`F : B ⥤ A`, when every object of `A` has a finite flag with factors in the essential image. -/
noncomputable def devissageEquiv (h : ∀ X, (abelian A).hasFiniteFlag F.essImage X) :
    AbelianK0.{w'} B ≃+ AbelianK0.{w} A :=
  .ofBijective (map F) (map_bijective_of_hasFiniteFlag F h)

variable (h : ∀ X, (abelian A).hasFiniteFlag F.essImage X)

@[simp]
theorem devissageEquiv_apply (x : AbelianK0.{w'} B) : devissageEquiv F h x = map F x := (rfl)

@[simp]
theorem devissageEquiv_symm_of_obj (Y : B) :
    (devissageEquiv F h).symm (of (F.obj Y)) = (of Y : AbelianK0.{w'} B) := by
  rw [AddEquiv.symm_apply_eq, devissageEquiv_apply, map_of]

/-- The inverse of the dévissage isomorphism sends the class of `X` to the sum of the classes of the
factors of any finite flag on `X` with factors in the essential image of `F`. -/
theorem devissageEquiv_symm_of_eq_sum {X : A} {P : ObjectProperty A} {n : ℕ}
    (f : FiniteFlag (abelian A) P X n) (Y : Fin n → B) (e : ∀ i, F.obj (Y i) ≅ f.piece i) :
    (devissageEquiv F h).symm (of X) = (∑ i, of (Y i) : AbelianK0.{w'} B) := by
  rw [AddEquiv.symm_apply_eq, map_sum]
  simp_rw [devissageEquiv_apply, map_of, of_congr (e _)]
  exact f.obj_eq_sum_piece (G := AbelianK0.{w} A)
    ⟨of, fun _ hS ↦ of_shortExact ((abelian_conflation _).mp hS)⟩

section FullSubcategory

variable (Q : ObjectProperty A) [Q.ContainsZero] [Q.IsClosedUnderSubobjects]
  [Q.IsClosedUnderQuotients] [Q.IsClosedUnderFiniteProducts]
  [EssentiallySmall.{w''} Q.FullSubcategory] (hF : ∀ Y, Q (F.obj Y))
  (hQ : ∀ X, Q X → (abelian A).hasFiniteFlag F.essImage X)

/-- **The dévissage isomorphism of a full subcategory.** Let `F : B ⥤ A` be a fully faithful exact
functor. Let `Q` be closed under subobjects, quotients and finite products, contain the values of
`F`, and consist of objects with a finite flag with factors in the essential image of `F`. Then `F`
induces an isomorphism from `K₀(B)` to the `K₀` of the abelian category of objects with `Q`. -/
noncomputable def devissageEquivFullSubcategory :
    AbelianK0.{w'} B ≃+ AbelianK0.{w''} Q.FullSubcategory :=
  have : PreservesFiniteLimits (Q.lift F hF) := ⟨fun _ _ _ ↦ inferInstance⟩
  have : PreservesFiniteColimits (Q.lift F hF) := ⟨fun _ _ _ ↦ inferInstance⟩
  devissageEquiv (Q.lift F hF) fun X ↦ by
    rw [Q.essImage_lift]
    exact hasFiniteFlag_inverseImage_ι (hQ _ X.property)

omit [EssentiallySmall.{w} A] in
@[simp]
theorem devissageEquivFullSubcategory_of (Y : B) :
    devissageEquivFullSubcategory F Q hF hQ (of Y : AbelianK0.{w'} B) =
      (of ((Q.lift F hF).obj Y) : AbelianK0.{w''} Q.FullSubcategory) := by
  rw [devissageEquivFullSubcategory, devissageEquiv_apply, map_of]

omit [EssentiallySmall.{w} A] in
@[simp]
theorem devissageEquivFullSubcategory_symm_of_lift_obj (Y : B) :
    (devissageEquivFullSubcategory F Q hF hQ).symm (of ((Q.lift F hF).obj Y)) =
      (of Y : AbelianK0.{w'} B) := by
  rw [AddEquiv.symm_apply_eq, devissageEquivFullSubcategory_of]

omit [EssentiallySmall.{w} A] in
/-- The inverse of the dévissage isomorphism of a full subcategory sends the class of `X` to the sum
of the classes of the factors of any finite flag on `X` in the ambient category with factors in the
essential image of `F`. -/
theorem devissageEquivFullSubcategory_symm_of_eq_sum {X : Q.FullSubcategory} {P : ObjectProperty A}
    {n : ℕ} (f : FiniteFlag (abelian A) P X.obj n) (Y : Fin n → B)
    (e : ∀ i, F.obj (Y i) ≅ f.piece i) :
    (devissageEquivFullSubcategory F Q hF hQ).symm (of X) =
      (∑ i, of (Y i) : AbelianK0.{w'} B) := by
  have : PreservesFiniteLimits (Q.lift F hF) := ⟨fun _ _ _ ↦ inferInstance⟩
  have : PreservesFiniteColimits (Q.lift F hF) := ⟨fun _ _ _ ↦ inferInstance⟩
  obtain ⟨g, hg⟩ := f.exists_inverseImage_ι
  rw [devissageEquivFullSubcategory]
  exact devissageEquiv_symm_of_eq_sum _ _ g Y fun i ↦ Q.isoMk (e i ≪≫ eqToIso (hg i).symm)

end FullSubcategory

end Devissage

end TauCeti.AbelianK0
