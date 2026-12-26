/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Class
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Exact.ThreeByThree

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
from a statement about additive functions which involves no Grothendieck group. Let `P` be a
property of objects of `A` closed under subobjects and quotients, and `v` a function on objects,
with values in an abelian group, that is additive on the short exact sequences in `P`. Then `v`
extends uniquely to a function additive on the short exact sequences of objects with a finite
filtration with factors in `P`.

## Implementation notes

Filtrations are not refined. Instead we consider the values obtained by adding up `v` along
_iterated_ extensions of objects of `P`, bracketed in any way. Two short exact sequences with the
same middle term cross in a `3 × 3` diagram, so a total of `v` over the middle term is the sum of
totals over a subobject and over the quotient by it. Hence an object has only one total.

## Main definitions

* `TauCeti.AbelianK0.devissageEquiv`: the isomorphism `K₀(B) ≃+ K₀(A)`.
* `TauCeti.AbelianK0.devissageEquivFullSubcategory`: the isomorphism `K₀(B) ≃+ K₀(Q)`, where `Q` is
  an abelian subcategory of `A` closed under subobjects and quotients whose objects have finite
  filtrations with factors from `B`. No condition is imposed on the other objects of `A`.

## Main results

* `CategoryTheory.ObjectProperty.IsAdditiveOn.exists_isAdditiveOn_hasFiniteFlag` and
  `CategoryTheory.ObjectProperty.IsAdditiveOn.eq_of_hasFiniteFlag`: extension of additive functions
  from `P` to the objects with finite flags with factors in `P`, and its uniqueness.
* `CategoryTheory.ObjectProperty.IsAdditiveOn.sum_piece_eq_sum_piece`: two finite flags on the same
  object have the same sum of values of `v` on their factors.
* `TauCeti.ExactStructure.hasFiniteFlag_inverseImage_ι`: a finite flag of an object of a full
  subcategory closed under subobjects, quotients and finite products lies in the subcategory.
* `TauCeti.AbelianK0.map_bijective_of_hasFiniteFlag` and
  `TauCeti.AbelianK0.map_ι_bijective_of_hasFiniteFlag`: dévissage for `F`, and for the inclusion of
  a full subcategory.
* `TauCeti.AbelianK0.devissageEquiv_symm_of_eq_sum`: the inverse as a sum over a filtration.

## References

* D. Quillen, *Higher algebraic K-theory: I*, §5, Theorem 4, for the statement about `K`-theory
  spaces.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Theorem 6.3, for
  `K₀`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure

namespace CategoryTheory.ObjectProperty

variable {A : Type*} [Category* A] [Abelian A] {P : ObjectProperty A} {G : Type*} [AddCommGroup G]
  {v : A → G}

/-- `IsFactorSum P v X c` says that `c` is a total of the values of `v` on the factors of some way
of building `X` from objects of `P` by iterated extensions. -/
private inductive IsFactorSum (P : ObjectProperty A) (v : A → G) : A → G → Prop
  | zero {Z : A} (hZ : IsZero Z) : IsFactorSum P v Z 0
  | of {X : A} (hX : P X) : IsFactorSum P v X (v X)
  | ext {S : ShortComplex A} (hS : S.ShortExact) {a b : G} (ha : IsFactorSum P v S.X₁ a)
      (hb : IsFactorSum P v S.X₃ b) : IsFactorSum P v S.X₂ (a + b)

namespace IsFactorSum

private theorem of_iso {X Y : A} {c : G} (h : IsFactorSum P v X c) (e : X ≅ Y) :
    IsFactorSum P v Y c := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := A)
  have hS : (ShortComplex.mk (0 : Z ⟶ Y) e.inv zero_comp).ShortExact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso _ hZ (inferInstanceAs (IsIso e.inv))).shortExact
  simpa using ext hS (zero hZ) h

/-- The sum of the values of `v` on the factors of a finite flag is a total. -/
private theorem sum_piece {X : A} {n : ℕ} (F : FiniteFlag (abelian A) P X n) :
    IsFactorSum P v X (∑ i, v (F.piece i)) := by
  have h (i : Fin (n + 1)) :
      IsFactorSum P v (F.filtration.obj i) (Fin.partialSum (fun i ↦ v (F.piece i)) i) := by
    induction i using Fin.induction with
    | zero => simpa using zero F.bottom
    | succ i ih =>
      rw [Fin.partialSum_succ]
      exact ext ((abelian_conflation _).mp (F.conflation i)) ih (of (F.factor i))
  have := F.top
  simpa [Fin.partialSum, List.take_of_length_le, List.sum_ofFn] using
    (h (Fin.last n)).of_iso (asIso (F.filtration.ι.app (Fin.last n)))

/-- The only total over a zero object is zero. -/
private theorem eq_zero_of_isZero [P.IsClosedUnderIsomorphisms] (hv : P.IsAdditiveOn v) {X : A}
    {c : G} (h : IsFactorSum P v X c) (hX : IsZero X) : c = 0 := by
  induction h with
  | zero _ => rfl
  | of h =>
    have : P.ContainsZero := ⟨_, hX, h⟩
    exact hv.eq_zero_of_isZero hX
  | @ext S hS _ _ _ _ iha ihb =>
    have := hS.mono_f
    have := hS.epi_g
    rw [iha (hX.of_mono S.f), ihb (hX.of_epi S.g), add_zero]

variable [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]

/-- A total over the middle term of a short exact sequence is a total over the subobject plus a
total over the quotient. -/
private theorem exists_add (hv : P.IsAdditiveOn v) {X : A} {c : G} (h : IsFactorSum P v X c)
    {K Q : A} {i : K ⟶ X} {p : X ⟶ Q} {w : i ≫ p = 0} (hS : (ShortComplex.mk i p w).ShortExact) :
    ∃ a b, IsFactorSum P v K a ∧ IsFactorSum P v Q b ∧ c = a + b := by
  induction h generalizing K Q with
  | zero hZ =>
    have := hS.mono_f
    have := hS.epi_g
    exact ⟨0, 0, zero (hZ.of_mono i), zero (hZ.of_epi p), (add_zero 0).symm⟩
  | of hX =>
    have h₁ := P.prop_X₁_of_shortExact hS hX
    have h₃ := P.prop_X₃_of_shortExact hS hX
    exact ⟨_, _, of h₁, of h₃, hv.map_shortExact hS h₁ hX h₃⟩
  | ext hT _ _ iha ihb =>
    -- The rows of the diagram are extensions, and the induction hypotheses apply to its outer
    -- columns.
    obtain ⟨T₁, T₃, φ, ψ, w, e₁, e₃, h₁, h₃, h, -, -⟩ := hT.exists_shortExact_of_shortExact hS
    obtain ⟨a₁, a₃, ha₁, ha₃, rfl⟩ := iha (h.map_of_exact ShortComplex.π₁)
    obtain ⟨b₁, b₃, hb₁, hb₃, rfl⟩ := ihb (h.map_of_exact ShortComplex.π₃)
    exact ⟨a₁ + b₁, a₃ + b₃, (ext h₁ ha₁ hb₁).of_iso e₁, (ext h₃ ha₃ hb₃).of_iso e₃,
      add_add_add_comm ..⟩

/-- An object has at most one total. -/
private theorem unique (hv : P.IsAdditiveOn v) {X : A} {c d : G} (h : IsFactorSum P v X c)
    (h' : IsFactorSum P v X d) : c = d := by
  induction h' generalizing c with
  | zero hZ => exact h.eq_zero_of_isZero hv hZ
  | of hX =>
    induction h with
    | zero hZ => exact ((of hX).eq_zero_of_isZero hv hZ).symm
    | of _ => rfl
    | ext hS _ _ iha ihb =>
      have h₁ := P.prop_X₁_of_shortExact hS hX
      have h₃ := P.prop_X₃_of_shortExact hS hX
      rw [iha h₁, ihb h₃, hv.map_shortExact hS h₁ hX h₃]
  | ext hS _ _ iha ihb =>
    obtain ⟨a, b, ha, hb, rfl⟩ := h.exists_add hv hS
    rw [iha ha, ihb hb]

end IsFactorSum

variable [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]

/-- **Independence of the filtration.** Let `P` be closed under subobjects and quotients, and `v`
additive on short exact sequences in `P`. Then the sum of the values of `v` on the factors of a
finite flag with factors in `P` depends only on the filtered object. -/
theorem IsAdditiveOn.sum_piece_eq_sum_piece (hv : P.IsAdditiveOn v) {X : A} {m n : ℕ}
    (F : FiniteFlag (abelian A) P X m) (F' : FiniteFlag (abelian A) P X n) :
    ∑ i, v (F.piece i) = ∑ i, v (F'.piece i) :=
  (IsFactorSum.sum_piece F).unique hv (IsFactorSum.sum_piece F')

/-- **Extension of additive functions along finite flags.** Let `P` be closed under subobjects and
quotients. A function that is additive on short exact sequences in `P` extends to one that is
additive on short exact sequences of objects with a finite flag with factors in `P`, by summing over
the factors of any flag. The extension is unique by
`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_of_hasFiniteFlag`. -/
theorem IsAdditiveOn.exists_isAdditiveOn_hasFiniteFlag (hv : P.IsAdditiveOn v) :
    ∃ u : A → G, ((abelian A).hasFiniteFlag P).IsAdditiveOn u ∧ (∀ X, P X → u X = v X) ∧
      ∀ ⦃X : A⦄ ⦃n : ℕ⦄ (F : FiniteFlag (abelian A) P X n), u X = ∑ i, v (F.piece i) := by
  have (X : A) : ∃ c, (abelian A).hasFiniteFlag P X → IsFactorSum P v X c := by
    by_cases hX : (abelian A).hasFiniteFlag P X
    · obtain ⟨n, ⟨F⟩⟩ := (prop_hasFiniteFlag_iff ..).mp hX
      exact ⟨_, fun _ ↦ .sum_piece F⟩
    · exact ⟨0, fun h ↦ (hX h).elim⟩
  choose u hu using this
  exact ⟨u, (isAdditiveOn_iff ..).mpr fun S hS h₁ h₂ h₃ ↦
      (hu _ h₂).unique hv (.ext hS (hu _ h₁) (hu _ h₃)),
    fun X hX ↦ (hu X (le_hasFiniteFlag _ _ _ hX)).unique hv (.of hX),
    fun X n F ↦ (hu X F.hasFiniteFlag).unique hv (.sum_piece F)⟩

omit [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] in
/-- Two functions that are additive on short exact sequences of objects with a finite flag with
factors in `P` agree on these objects if they agree on `P`. -/
theorem IsAdditiveOn.eq_of_hasFiniteFlag {u u' : A → G}
    (hu : ((abelian A).hasFiniteFlag P).IsAdditiveOn u)
    (hu' : ((abelian A).hasFiniteFlag P).IsAdditiveOn u') (h : ∀ X, P X → u X = u' X) {X : A}
    (hX : (abelian A).hasFiniteFlag P X) : u X = u' X := by
  suffices (abelian A).hasFiniteFlag P X ∧ u X = u' X from this.2
  refine hX.induction_on (motive := fun X ↦ (abelian A).hasFiniteFlag P X ∧ u X = u' X)
    (fun hZ ↦ ⟨prop_of_isZero _ hZ, by rw [hu.eq_zero_of_isZero hZ, hu'.eq_zero_of_isZero hZ]⟩) ?_
  intro S hS ⟨h₁, e₁⟩ h₃
  have hS := (abelian_conflation _).mp hS
  have h₃' := le_hasFiniteFlag (abelian A) P _ h₃
  have h₂ := prop_X₂_of_shortExact _ hS h₁ h₃'
  exact ⟨h₂, by rw [hu.map_shortExact hS h₁ h₂ h₃', hu'.map_shortExact hS h₁ h₂ h₃', e₁, h _ h₃]⟩

end CategoryTheory.ObjectProperty

namespace TauCeti.ExactStructure

section Closure

variable {A : Type*} [Category* A] [Abelian A] {P : ObjectProperty A} [P.IsClosedUnderCokernels]

/-- Let `P` be closed under cokernels, and `M` an object with `P`. If `Y` has a finite flag with
factors in `P`, then the cokernel of every morphism `Y ⟶ M` has `P`. -/
theorem prop_cokernel_of_hasFiniteFlag {Y M : A} (i : Y ⟶ M)
    (hY : (abelian A).hasFiniteFlag P Y) (hM : P M) : P (cokernel i) := by
  revert i
  refine hY.induction_on (motive := fun Y ↦ ∀ i : Y ⟶ M, P (cokernel i)) ?_ ?_
  · intro Z hZ i
    obtain rfl := hZ.eq_zero_of_src i
    exact P.prop_of_iso (asIso (cokernel.π 0)) hM
  · intro S hS ih h₃ i
    have hS := (abelian_conflation S).mp hS
    have := hS.epi_g
    -- The cokernel of `i` is also the cokernel of the map `u` which `i` induces from the last
    -- factor `S.X₃` to the cokernel of the restriction of `i` to the preceding stage `S.X₁`.
    have hw : S.f ≫ i ≫ cokernel.π (S.f ≫ i) = 0 := by
      rw [← Category.assoc, cokernel.condition]
    let u : S.X₃ ⟶ cokernel (S.f ≫ i) := hS.exact.desc _ hw
    have hu : S.g ≫ u = i ≫ cokernel.π (S.f ≫ i) := hS.exact.g_desc _ hw
    let q : cokernel (S.f ≫ i) ⟶ cokernel i := cokernel.desc _ (cokernel.π i) (by simp)
    have hq : u ≫ q = 0 := by
      rw [← cancel_epi S.g, ← Category.assoc, hu]
      simp [q]
    refine (P.prop_of_isColimit_cokernelCofork (CokernelCofork.IsColimit.ofπ q hq
      (fun t ht ↦ cokernel.desc i (cokernel.π _ ≫ t) ?_) (fun t ht ↦ ?_) fun t ht m hm ↦ ?_)
      h₃ (ih (S.f ≫ i)) :)
    · rw [← Category.assoc, ← hu, Category.assoc, ht, comp_zero]
    · simp [← cancel_epi (cokernel.π (S.f ≫ i)), q]
    · simp [← cancel_epi (cokernel.π i), ← hm, q]

/-- If `P` is closed under cokernels, and every object has a finite flag with factors in `P`, then
`P` is closed under quotients. -/
theorem isClosedUnderQuotients_of_hasFiniteFlag (h : ∀ X, (abelian A).hasFiniteFlag P X) :
    P.IsClosedUnderQuotients where
  prop_of_epi f _ hM :=
    P.prop_of_iso ((colimit.isColimit _).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f)))
      (prop_cokernel_of_hasFiniteFlag (kernel.ι f) (h _) hM)

/-- If `P` is closed under kernels and cokernels, and every object has a finite flag with factors in
`P`, then `P` is closed under subobjects. -/
theorem isClosedUnderSubobjects_of_hasFiniteFlag [P.IsClosedUnderKernels]
    (h : ∀ X, (abelian A).hasFiniteFlag P X) : P.IsClosedUnderSubobjects where
  prop_of_mono f _ hM :=
    P.prop_of_isLimit_kernelFork (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f)) hM
      (prop_cokernel_of_hasFiniteFlag f (h _) hM)

end Closure

variable {A : Type*} [Category* A] [Abelian A] {P Q : ObjectProperty A} [Q.ContainsZero]
  [Q.IsClosedUnderSubobjects] [Q.IsClosedUnderQuotients] [Q.IsClosedUnderFiniteProducts]

/-- If a full subcategory of an abelian category is closed under subobjects, quotients and finite
products, then a finite flag of one of its objects lies in the subcategory. -/
theorem hasFiniteFlag_inverseImage_ι {X : Q.FullSubcategory}
    (hX : (abelian A).hasFiniteFlag P X.obj) :
    (abelian Q.FullSubcategory).hasFiniteFlag (P.inverseImage Q.ι) X := by
  suffices ∀ Y, (abelian A).hasFiniteFlag P Y → ∀ hQ : Q Y,
      (abelian Q.FullSubcategory).hasFiniteFlag (P.inverseImage Q.ι) ⟨Y, hQ⟩ from
    this _ hX X.property
  intro Y hY
  refine hY.induction_on (motive := fun X ↦ ∀ hQ : Q X,
    (abelian Q.FullSubcategory).hasFiniteFlag (P.inverseImage Q.ι) ⟨X, hQ⟩)
    (fun hZ _ ↦ ObjectProperty.prop_of_isZero _ (IsZero.of_full_of_faithful_of_isZero Q.ι _ hZ)) ?_
  intro S hS ih h₃ hQ
  have hS := (abelian_conflation S).mp hS
  have h₁ := Q.prop_X₁_of_shortExact hS hQ
  let T : ShortComplex Q.FullSubcategory :=
    .mk (X₁ := ⟨_, h₁⟩) (X₂ := ⟨_, hQ⟩) (X₃ := ⟨_, Q.prop_X₃_of_shortExact hS hQ⟩) (Q.homMk S.f)
      (Q.homMk S.g) (Q.hom_ext S.zero)
  have hT : T.ShortExact := ShortExact.reflects_shortExact_of_faithful Q.ι hS
  exact ObjectProperty.prop_X₂_of_shortExact _ hT (ih h₁) (le_hasFiniteFlag _ _ _ h₃)

end TauCeti.ExactStructure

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

end FullSubcategory

end Devissage

end TauCeti.AbelianK0
