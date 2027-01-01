/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Extension
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.ThreeByThree
import TauCeti.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Objects with finite flags

For an exact structure `E`, the objects admitting a finite flag with factors in `P` form the
least class containing zero and `P` and closed under extensions for `E`. A flag whose factors
themselves admit such flags can be refined to a single flag with factors in `P`.

Binary biproducts are split extensions in every exact structure. Together with the empty flag,
this gives closure under finite coproducts of objects admitting finite flags with factors in `P`.

In an abelian category, every class that contains zero and `P` and is closed under extensions
contains the objects with such flags (`hasFiniteFlag_le_of_isClosedUnderExtensions`).

If every subobject of an object with `P` in an abelian category has a finite flag with factors in
`P`, then so does every subobject of an object with such a flag (`hasFiniteFlag_of_mono`), and the
same holds for quotients (`hasFiniteFlag_of_epi`). A simple object with a finite flag with factors
in `P` has `P`, if `P` is closed under isomorphisms (`hasFiniteFlag.prop_of_simple`).

Suppose that every object of an abelian category has a finite flag with factors in `P`. If `P` is
closed under kernels, then it is closed under subobjects
(`isClosedUnderSubobjects_of_hasFiniteFlag`). If `P` is closed under cokernels, then it is closed
under quotients (`isClosedUnderQuotients_of_hasFiniteFlag`).

Let `Q` be a full subcategory closed under kernels, cokernels and finite products. If an object of
`Q` has a finite flag in the ambient category whose factors lie in `Q`, then it has a finite flag in
`Q` with the same factors (`FiniteFlag.exists_inverseImage_ι`, `hasFiniteFlag_inverseImage_ι`).

For a family `L` of objects of an abelian category and a set `s` of indices, `filteredBy L s` is the
class of the objects with a finite filtration whose factors are isomorphic to objects `L σ` with
`σ ∈ s`. It is the least class that contains zero and these `L σ` and is closed under extensions
(`filteredBy_le_iff`). A simple object in it is isomorphic to one of these `L σ`
(`exists_iso_of_filteredBy`).

For minimality see Enomoto, *Schur’s lemma for exact categories implies abelian*, Lemma 3.3.
The empty flag accounts for the zero object even if the allowed class is empty.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q : ObjectProperty C} {X : C}

/-- The object property of admitting a finite flag for `E` all of whose factors satisfy `P`. -/
def hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ n, Nonempty (FiniteFlag E P X n)

/-- Forget the length and the particular choice of flag. -/
lemma FiniteFlag.hasFiniteFlag {n : ℕ} (F : FiniteFlag E P X n) : E.hasFiniteFlag P X :=
  ⟨n, ⟨F⟩⟩

/-- A witness for the flag property gives a length and a flag of that length. -/
lemma prop_hasFiniteFlag_iff (E : ExactStructure C) (P : ObjectProperty C) (X : C) :
    E.hasFiniteFlag P X ↔ ∃ n, Nonempty (FiniteFlag E P X n) := Iff.rfl

instance (E : ExactStructure C) (P : ObjectProperty C) : (E.hasFiniteFlag P).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (FiniteFlag.nil E P (isZero_zero C)).hasFiniteFlag⟩

/-- Enlarging the class of allowed factors preserves the existence of a flag. -/
lemma hasFiniteFlag_monotone (E : ExactStructure C) : Monotone (E.hasFiniteFlag) := by
  rintro P Q h X ⟨n, ⟨F⟩⟩
  exact (F.ofLE h).hasFiniteFlag

/-- Extensivity of `hasFiniteFlag`. For the one-step flag itself, see `FiniteFlag.single`. -/
@[simp]
lemma le_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    P ≤ E.hasFiniteFlag P :=
  fun _ hX ↦ (FiniteFlag.single E hX).hasFiniteFlag

/-- If each chosen factor of the given flag has a flag by `Q`, so does the whole object. -/
lemma FiniteFlag.hasFiniteFlag_of_factors {n : ℕ} (F : FiniteFlag E P X n)
    (h : ∀ i, E.hasFiniteFlag Q (F.piece i)) : E.hasFiniteFlag Q X := by
  choose k hk using h
  exact (F.refinement (fun i ↦ (hk i).some)).hasFiniteFlag

/-- To prove a property for all objects filtered by `P`, start with zero objects and
extend a previously treated object by one factor in `P`. -/
@[elab_as_elim]
lemma hasFiniteFlag.induction_on {motive : C → Prop} (hX : E.hasFiniteFlag P X)
    (zero : ∀ {Z : C}, IsZero Z → motive Z)
    (step : ∀ {S : ShortComplex C}, E.Conflation S →
      motive S.X₁ → P S.X₃ → motive S.X₂) : motive X := by
  obtain ⟨n, ⟨F⟩⟩ := hX
  exact F.induction_on (motive := fun _ ↦ motive) zero (fun hS ↦ step hS)

/-- Objects admitting flags with factors in `P` are closed under extensions for `E`. -/
lemma isExtensionClosed_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    E.IsExtensionClosed (E.hasFiniteFlag P) where
  prop_X₂ := by
    rintro S hS ⟨m, ⟨F⟩⟩ ⟨n, ⟨G⟩⟩
    exact (F.append hS G).hasFiniteFlag

instance (E : ExactStructure C) (P : ObjectProperty C) :
    (E.hasFiniteFlag P).IsClosedUnderIsomorphisms :=
  (E.isExtensionClosed_hasFiniteFlag P).isClosedUnderIsomorphisms

/-- This closure supplies the binary biproducts for the induced exact structure on
the full subcategory of filtered objects. -/
instance (E : ExactStructure C) (P : ObjectProperty C) :
    (E.hasFiniteFlag P).IsClosedUnderBinaryProducts :=
  (E.isExtensionClosed_hasFiniteFlag P).isClosedUnderBinaryProducts

/-- Finite coproducts of filtered objects are filtered. -/
instance (E : ExactStructure C) (P : ObjectProperty C) :
    (E.hasFiniteFlag P).IsClosedUnderFiniteCoproducts :=
  (E.isExtensionClosed_hasFiniteFlag P).isClosedUnderFiniteCoproducts

section

attribute [local instance] hasFiniteBiproducts_of_hasBinaryBiproducts

/-- A finite biproduct of allowed factors admits a flag, as does any isomorphic object. -/
theorem hasFiniteFlag_of_iso_biproduct (E : ExactStructure C) (P : ObjectProperty C)
    {ι : Type*} [Finite ι] {Y : ι → C}
    {X : C} (e : X ≅ ⨁ Y) (hY : ∀ i, P (Y i)) : E.hasFiniteFlag P X :=
  (E.hasFiniteFlag P).prop_of_iso e.symm
    ((E.hasFiniteFlag P).prop_of_isColimit_cofan (biproduct.isColimit Y)
      fun i ↦ E.le_hasFiniteFlag P _ (hY i))

end

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

/-- For the canonical abelian exact structure, a flag of prescribed length exists precisely
when there is an exhaustive filtration from zero whose successive cokernels satisfy `P`.
Isomorphism closure allows the chosen factors to be replaced by these cokernels. -/
theorem FiniteFlag.nonempty_abelian_iff {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    {Y : A} {n : ℕ} :
    Nonempty (FiniteFlag (ExactStructure.abelian A) P Y n) ↔
      ∃ F : Filtration Y (Fin (n + 1)), IsZero (F.obj 0) ∧ IsIso (F.ι.app (Fin.last n)) ∧
        ∀ i : Fin n, P (cokernel (F.flagStep i)) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.filtration, F.bottom, F.top, fun i ↦ ?_⟩
    have h := (ExactStructure.abelian A).isKernelCokernelPair _ (F.conflation i)
    let e := h.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel (F.filtration.flagStep i))
    exact P.prop_of_iso e (F.factor i)
  · rintro ⟨F, h₀, h₁, h⟩
    have (i : Fin n) : Mono (F.flagStep i) := mono_of_mono_fac (F.flagStep_ι_app i)
    exact ⟨⟨F, h₀, h₁, fun i ↦ cokernel (F.flagStep i), fun i ↦ cokernel.π (F.flagStep i),
      fun i ↦ cokernel.condition _, fun i ↦ ExactStructure.abelian_conflation_of_mono _, h⟩⟩

/-- The usual short exact sequences preserve existence of flags in an abelian category. -/
instance (P : ObjectProperty A) :
    ((ExactStructure.abelian A).hasFiniteFlag P).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).mp
    ((ExactStructure.abelian A).isExtensionClosed_hasFiniteFlag P)

/-- If every subobject of an object with `P` has a finite flag with factors in `P`, then so does
every subobject of an object with such a flag. -/
theorem hasFiniteFlag_of_mono {P : ObjectProperty A}
    (hsub : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Mono f], P Y → (abelian A).hasFiniteFlag P X)
    {X Y : A} (f : X ⟶ Y) [Mono f] (hY : (abelian A).hasFiniteFlag P Y) :
    (abelian A).hasFiniteFlag P X := by
  revert X
  refine hY.induction_on (motive := fun Y => ∀ {X : A} (f : X ⟶ Y) [Mono f],
    (abelian A).hasFiniteFlag P X) ?_ ?_
  · intro Z hZ X f _
    exact ObjectProperty.prop_of_isZero _ (hZ.of_mono f)
  · intro S hS ih h₃ X f _
    -- Cross `S` with `f` and its cokernel: the top row filters `X`, and embeds into `S`.
    obtain ⟨S₁, S₃, φ, ψ, _, e₁, -, h₁, -, -, hc₁, hc₃, -, -⟩ :=
      ((abelian_conflation S).mp hS).exists_shortExact_of_shortExact (cokernelSequence_shortExact f)
    have := hc₁.mono_f
    have := hc₃.mono_f
    exact ObjectProperty.prop_of_iso _ e₁
      (ObjectProperty.prop_X₂_of_shortExact _ h₁ (ih φ.τ₁) (hsub φ.τ₃ h₃))

/-- If every quotient of an object with `P` has a finite flag with factors in `P`, then so does
every quotient of an object with such a flag. -/
theorem hasFiniteFlag_of_epi {P : ObjectProperty A}
    (hquot : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Epi f], P X → (abelian A).hasFiniteFlag P Y)
    {X Y : A} (f : X ⟶ Y) [Epi f] (hX : (abelian A).hasFiniteFlag P X) :
    (abelian A).hasFiniteFlag P Y := by
  revert Y
  refine hX.induction_on (motive := fun X => ∀ {Y : A} (f : X ⟶ Y) [Epi f],
    (abelian A).hasFiniteFlag P Y) ?_ ?_
  · intro Z hZ Y f _
    exact ObjectProperty.prop_of_isZero _ (hZ.of_epi f)
  · intro S hS ih h₃ Y f _
    -- Cross `S` with `f` and its kernel: the bottom row filters `Y`, and is a quotient of `S`.
    obtain ⟨S₁, S₃, φ, ψ, _, -, e₃, -, h₁, -, hc₁, hc₃, -, -⟩ :=
      ((abelian_conflation S).mp hS).exists_shortExact_of_shortExact (kernelSequence_shortExact f)
    have := hc₁.epi_g
    have := hc₃.epi_g
    exact ObjectProperty.prop_of_iso _ e₃
      (ObjectProperty.prop_X₂_of_shortExact _ h₁ (ih ψ.τ₁) (hquot ψ.τ₃ h₃))

/-- A simple object with a finite flag with factors in `P` has `P`, if `P` is closed under
isomorphisms. -/
theorem hasFiniteFlag.prop_of_simple {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    {X : A} [hX : Simple X] (h : (abelian A).hasFiniteFlag P X) : P X := by
  refine h.induction_on (motive := fun X => Simple X → P X) ?_ ?_ hX
  · intro Z hZ _
    exact absurd hZ (Simple.not_isZero _)
  · intro S hS ih h₃ _
    have hS := (abelian_conflation S).mp hS
    by_cases hg : S.g = 0
    · have := hS.mono_f
      have := hS.exact.epi_f hg
      have := isIso_of_mono_of_epi S.f
      have : Simple S.X₁ := .of_iso (asIso S.f)
      exact P.prop_of_iso (asIso S.f) (ih this)
    · have := hS.epi_g
      have := isIso_of_epi_of_ne_zero hg
      exact P.prop_of_iso (asIso S.g).symm h₃

end Abelian

section ClosedUnderCokernels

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
    have sq : IsPushout i S.g (cokernel.π (S.f ≫ i)) u :=
      .of_isColimit_cokernelCofork_comp hS.gIsCokernel (hc := cokernel.condition _)
        (cokernelIsCokernel _) hu.symm
    have := isIso_cokernel_map_of_isPushout sq
    exact P.prop_of_iso (asIso (cokernel.map _ _ _ _ sq.w.symm)).symm
      (P.prop_cokernel u h₃ (ih _))

/-- If `P` is closed under cokernels, and every object has a finite flag with factors in `P`, then
`P` is closed under quotients. -/
theorem isClosedUnderQuotients_of_hasFiniteFlag (h : ∀ X, (abelian A).hasFiniteFlag P X) :
    P.IsClosedUnderQuotients where
  prop_of_epi f _ hM :=
    P.prop_of_iso ((colimit.isColimit _).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f)))
      (prop_cokernel_of_hasFiniteFlag (kernel.ι f) (h _) hM)

end ClosedUnderCokernels

section ClosedUnderKernels

variable {A : Type*} [Category* A] [Abelian A] {P : ObjectProperty A} [P.IsClosedUnderKernels]

/-- Let `P` be closed under kernels, and `M` an object with `P`. If `Y` has a finite flag with
factors in `P`, then the kernel of every morphism `M ⟶ Y` has `P`. -/
theorem prop_kernel_of_hasFiniteFlag {M Y : A} (p : M ⟶ Y)
    (hY : (abelian A).hasFiniteFlag P Y) (hM : P M) : P (kernel p) := by
  revert M
  refine hY.induction_on (motive := fun Y ↦ ∀ {M : A} (p : M ⟶ Y), P M → P (kernel p)) ?_ ?_
  · intro Z hZ M p hM
    obtain rfl := hZ.eq_zero_of_tgt p
    exact P.prop_of_iso (asIso (kernel.ι 0)).symm hM
  · intro S hS ih h₃ M p hM
    have hS := (abelian_conflation S).mp hS
    have := hS.mono_f
    -- The kernel of `p` is also the kernel of the map `u` which `p` induces from the kernel of
    -- `p ≫ S.g` to the preceding stage `S.X₁`.
    have hw : (kernel.ι (p ≫ S.g) ≫ p) ≫ S.g = 0 := by simp
    let u : kernel (p ≫ S.g) ⟶ S.X₁ := hS.exact.lift _ hw
    have hu : u ≫ S.f = kernel.ι (p ≫ S.g) ≫ p := hS.exact.lift_f _ hw
    have sq : IsPullback u (kernel.ι (p ≫ S.g)) S.f p :=
      .of_isLimit_kernelFork_comp hS.fIsKernel (hk := kernel.condition _) (kernelIsKernel _) hu
    have := isIso_kernel_map_of_isPullback sq
    exact P.prop_of_iso (asIso (kernel.map _ _ _ _ sq.w)) (ih u (P.prop_kernel _ hM h₃))

/-- If `P` is closed under kernels, and every object has a finite flag with factors in `P`, then
`P` is closed under subobjects. -/
theorem isClosedUnderSubobjects_of_hasFiniteFlag (h : ∀ X, (abelian A).hasFiniteFlag P X) :
    P.IsClosedUnderSubobjects where
  prop_of_mono f _ hM :=
    P.prop_of_iso ((limit.isLimit _).conePointUniqueUpToIso
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f)))
      (prop_kernel_of_hasFiniteFlag (cokernel.π f) (h _) hM)

end ClosedUnderKernels

section FullSubcategory

variable {A : Type*} [Category* A] [Abelian A] {P Q : ObjectProperty A} [Q.ContainsZero]
  [Q.IsClosedUnderKernels] [Q.IsClosedUnderCokernels] [Q.IsClosedUnderFiniteProducts]

/-- Let a full subcategory of an abelian category be closed under kernels, cokernels and finite
products. If one of its objects has a finite flag in the ambient category whose factors lie in the
subcategory, then it has a finite flag in the subcategory with the same factors. -/
theorem FiniteFlag.exists_inverseImage_ι {X : Q.FullSubcategory} {n : ℕ}
    (F : FiniteFlag (abelian A) P X.obj n) (hF : ∀ i, Q (F.piece i)) :
    ∃ G : FiniteFlag (abelian Q.FullSubcategory) (P.inverseImage Q.ι) X n,
      ∀ i, (G.piece i).obj = F.piece i := by
  have hS (i : Fin n) := (abelian_conflation _).mp (F.conflation i)
  have := F.top
  have hQ (i : Fin (n + 1)) : Q (F.filtration.obj i) := by
    induction i using Fin.reverseInduction with
    | last => exact Q.prop_of_iso (asIso (F.filtration.ι.app (Fin.last n))).symm X.property
    | cast i ih => exact Q.prop_of_isLimit_kernelFork (hS i).fIsKernel ih (hF i)
  let K : FilteredObject A (Fin (n + 1)) := .mk X.obj F.filtration
  have hK {i j : Fin (n + 1)} (f : i ⟶ j) :
      K.stepMap f ≫ F.filtration.ι.app j = F.filtration.ι.app i := by
    simpa only [← FilteredObject.filtration_ι_app] using K.stepMap_stepι f
  let D : Fin (n + 1) ⥤ MonoOver X :=
    { obj i := MonoOver.mk (Q.homMk (F.filtration.ι.app i) : ⟨_, hQ i⟩ ⟶ X)
      map f := MonoOver.homMk (Q.homMk (K.stepMap f)) (Q.hom_ext (hK f)) }
  have hD (i : Fin n) : (⟨D⟩ : Filtration X (Fin (n + 1))).flagStep i =
      Q.homMk (F.filtration.flagStep i) := by
    rw [Filtration.flagStep_def F.filtration]
    exact Filtration.flagStep_mk D i
  exact ⟨{
    filtration := ⟨D⟩
    bottom := IsZero.of_full_of_faithful_of_isZero Q.ι _ F.bottom
    -- The last stage inclusion is by definition `homMk` of the last stage inclusion of `F`.
    top := (Q.isoMk (X := ⟨_, hQ (Fin.last n)⟩) (Y := X)
      (asIso (F.filtration.ι.app (Fin.last n)))).isIso_hom
    piece i := ⟨F.piece i, hF i⟩
    π i := Q.homMk (F.π i)
    zero i := by
      rw [hD]
      exact Q.hom_ext (F.zero i)
    conflation i := by
      simp_rw [hD]
      -- The inclusion `Q.ι` maps `homMk f` to `f` by definition.
      exact (abelian_conflation _).mpr (ShortExact.reflects_shortExact_of_faithful Q.ι (hS i))
    factor := F.factor }, fun _ ↦ rfl⟩

/-- Let a full subcategory of an abelian category be closed under kernels, cokernels and finite
products, and contain the objects with `P`. If an object of it has a finite flag with factors in `P`
in the ambient category, then it has one in the subcategory. For the factors see
`TauCeti.ExactStructure.FiniteFlag.exists_inverseImage_ι`. -/
theorem hasFiniteFlag_inverseImage_ι (hPQ : P ≤ Q) {X : Q.FullSubcategory}
    (hX : (abelian A).hasFiniteFlag P X.obj) :
    (abelian Q.FullSubcategory).hasFiniteFlag (P.inverseImage Q.ι) X := by
  obtain ⟨n, ⟨F⟩⟩ := hX
  obtain ⟨G, -⟩ := F.exists_inverseImage_ι fun i ↦ hPQ _ (F.factor i)
  exact G.hasFiniteFlag

end FullSubcategory

/-- Every extension-closed class containing zero and the allowed factors contains
all objects filtered by those factors. -/
lemma hasFiniteFlag_le [Q.ContainsZero] (hQ : E.IsExtensionClosed Q) (h : P ≤ Q) :
    E.hasFiniteFlag P ≤ Q := by
  have := hQ.isClosedUnderIsomorphisms
  intro X hX
  exact hX.induction_on (motive := Q) Q.prop_of_isZero
    (fun hS h₁ h₃ ↦ hQ.prop_X₂ hS h₁ (h _ h₃))

/-- In an abelian category, a class that contains zero, is closed under extensions and contains the
objects with `P` contains every object with a finite flag with factors in `P`. -/
theorem hasFiniteFlag_le_of_isClosedUnderExtensions {A : Type*} [Category* A] [Abelian A]
    {P Q : ObjectProperty A} [Q.ContainsZero] [Q.IsClosedUnderExtensions] (h : P ≤ Q) :
    (abelian A).hasFiniteFlag P ≤ Q :=
  hasFiniteFlag_le ((isExtensionClosed_abelian_iff Q).mpr inferInstance) h

/-- Finite flags generate the least extension-closed class containing zero and `P`. -/
lemma hasFiniteFlag_le_iff [Q.ContainsZero] (hQ : E.IsExtensionClosed Q) :
    E.hasFiniteFlag P ≤ Q ↔ P ≤ Q :=
  ⟨(E.le_hasFiniteFlag P).trans, hasFiniteFlag_le hQ⟩

/-- An extension-closed class containing zero is unchanged by taking finite flags. -/
lemma hasFiniteFlag_eq_self (E : ExactStructure C) (P : ObjectProperty C) [P.ContainsZero]
    (hP : E.IsExtensionClosed P) : E.hasFiniteFlag P = P :=
  le_antisymm (hasFiniteFlag_le hP le_rfl) (E.le_hasFiniteFlag P)

/-- Allowing isomorphic copies of factors does not change the filtered objects. -/
@[simp]
lemma hasFiniteFlag_isoClosure (E : ExactStructure C) (P : ObjectProperty C) :
    E.hasFiniteFlag P.isoClosure = E.hasFiniteFlag P :=
  le_antisymm (hasFiniteFlag_le (E.isExtensionClosed_hasFiniteFlag P)
    ((P.isoClosure_le_iff _).mpr (E.le_hasFiniteFlag P)))
    (E.hasFiniteFlag_monotone P.le_isoClosure)

/-- Idempotence of `hasFiniteFlag`. For refinement of a given flag with specified flags
on its factors, see `FiniteFlag.refinement`. -/
@[simp]
lemma hasFiniteFlag_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    E.hasFiniteFlag (E.hasFiniteFlag P) = E.hasFiniteFlag P :=
  E.hasFiniteFlag_eq_self (E.hasFiniteFlag P) (E.isExtensionClosed_hasFiniteFlag P)

namespace hasFiniteFlag

variable {ι κ : Type*} {Θ : ι → C} {Ψ : κ → C}

/-- Each member of a family admits a flag by that family. -/
theorem of_label (E : ExactStructure C) (Θ : ι → C) (i : ι) :
    E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure (Θ i) :=
  E.le_hasFiniteFlag _ _ ((ObjectProperty.ofObj Θ).le_isoClosure _ ⟨i⟩)

/-- Pass from a flag by `Θ` to a flag by `Ψ` by filtering the representatives. -/
theorem of_factors (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hf : ∀ i, E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure (Θ i)) :
    E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure X := by
  apply hasFiniteFlag_le (E.isExtensionClosed_hasFiniteFlag _) _ X hX
  rwa [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]

end hasFiniteFlag

/-! ### Objects filtered by the members of a family -/

section Family

variable {A I : Type*} [Category* A] [Abelian A] {L : I → A} {s t : Set I}

/-- The objects of an abelian category with a finite filtration whose factors are isomorphic to
objects `L σ` with `σ ∈ s`. -/
abbrev filteredBy (L : I → A) (s : Set I) : ObjectProperty A :=
  (abelian A).hasFiniteFlag (ObjectProperty.ofObjOn L s)

/-- `filteredBy L s` grows with `s`. -/
theorem filteredBy_mono (h : s ⊆ t) : filteredBy L s ≤ filteredBy L t :=
  hasFiniteFlag_monotone _ (ObjectProperty.ofObjOn_monotone L h)

/-- The object `L σ` is filtered by the members of the family with index in `s`, for `σ ∈ s`. -/
theorem filteredBy_apply {σ : I} (hσ : σ ∈ s) : filteredBy L s (L σ) :=
  le_hasFiniteFlag _ _ _ (ObjectProperty.ofObjOn_apply L hσ)

/-- A class that contains zero and is closed under extensions contains the objects filtered by the
`L σ` with `σ ∈ s` if and only if it contains these `L σ`. -/
theorem filteredBy_le_iff {Q : ObjectProperty A} [Q.ContainsZero] [Q.IsClosedUnderExtensions] :
    filteredBy L s ≤ Q ↔ ∀ σ ∈ s, Q (L σ) := by
  have hQ : (abelian A).IsExtensionClosed Q := (isExtensionClosed_abelian_iff Q).mpr inferInstance
  have := hQ.isClosedUnderIsomorphisms
  rw [hasFiniteFlag_le_iff hQ, ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff,
    Subtype.forall]

/-- A simple object that is filtered by the `L σ` with `σ ∈ s` is isomorphic to one of them. -/
theorem exists_iso_of_filteredBy {X : A} [Simple X] (h : filteredBy L s X) :
    ∃ σ ∈ s, Nonempty (X ≅ L σ) :=
  (ObjectProperty.ofObjOn_iff L).mp h.prop_of_simple

end Family

end TauCeti.ExactStructure
