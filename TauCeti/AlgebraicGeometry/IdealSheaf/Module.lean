/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Kernel
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The ideal sheaf as a sheaf of modules

Mathlib's `Scheme.IdealSheafData` records an ideal sheaf `I ⊆ 𝒪_X` through its ideals
`I(U) ⊆ Γ(X, U)` on the affine opens `U` only. This file turns it into an `𝒪_X`-submodule of the
structure sheaf. Over an arbitrary open `U`, its sections are the regular functions on `U` that
vanish on the closed subscheme `V(I)`, that is, the kernel of the restriction
`Γ(X, U) ⟶ Γ(V(I), U ∩ V(I))` along the closed immersion `I.subschemeι`. Over an affine open this
kernel is the ideal `I(U)` (Mathlib's `Scheme.IdealSheafData.ker_subschemeι_app`). Vanishing on
`V(I)` is a local condition, so these ideals form a submodule of the sheaf `𝒪_X`.

## Main declarations

* `Scheme.IdealSheafData.sections I U`: the ideal of sections of `I` over an open `U`, with
  `mem_sections_iff` and `sections_eq_ideal` describing it on arbitrary and on affine opens,
  `sections_ofIdealTop_top` computing it for the ideal sheaf of an ideal on an affine scheme,
  `mem_sections_of_forall_affineOpens` and `map_mem_ideal` comparing it with the ideals `I(V)` on
  the affine opens `V`, and `sections_mono` and `sections_inf` relating it to the order on ideal
  sheaves;
* `Scheme.IdealSheafData.submodule I`: the submodule `I ⊆ 𝒪_X` of the sheaf of modules `𝒪_X`;
* `Scheme.IdealSheafData.sheaf I`: the ideal sheaf as an `𝒪_X`-module, with its inclusion
  `Scheme.IdealSheafData.sheafι I : I ⟶ 𝒪_X`, which is injective on sections
  (`sheafι_app_injective`) with image `sections I U` over `U` (`range_sheafι_app`), the ideal
  `I(U)ⁿ` for the power `Iⁿ` over an affine open `U` (`range_sheafι_app_pow`), and
  `Scheme.IdealSheafData.sectionMk` building a section of `I` from an element of `sections I U`,
  compatibly with equality, addition, scalar multiplication and inclusions of ideals
  (`sectionMk_inj`, `sectionMk_add`, `smul_sectionMk`, `sheafHomOfLE_app_sectionMk`);
* `Scheme.IdealSheafData.sheafLift`: a morphism into `𝒪_X` whose sections lie in `I` factors
  through `I`;
* `Scheme.Hom.app_eq_zero_of_mem_sections`: the sections of an ideal sheaf contained in the kernel
  of a morphism pull back to zero along it;
* `Scheme.Hom.sub_mem_ker_sections_of_comp_eq`: two maps agreeing after precomposition with a
  quasi-compact morphism pull back functions to sections equal modulo its kernel ideal;
* `Scheme.Hom.pullbackKerPow δ n` restricts the `n`th power of the kernel ideal of `δ` along `δ`.
* `Scheme.IdealSheafData.isIso_sheafι_top`: the unit ideal sheaf, which cuts out the empty closed
  subscheme, is the whole structure sheaf;
* `Scheme.IdealSheafData.isZero_sheaf_bot`: the zero ideal sheaf, which cuts out all of `X`, is the
  zero module.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.9: the ideal sheaf of a closed subscheme
  is a quasi-coherent sheaf of ideals.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The sections over an open `U` of the ideal sheaf `I`: the regular functions on `U` vanishing on
the closed subscheme cut out by `I`, i.e. the kernel of `Γ(X, U) ⟶ Γ(V(I), U ∩ V(I))`. Over an
affine open `U` this is the ideal `I.ideal U` (`sections_eq_ideal`). -/
def sections (U : X.Opens) : Ideal Γ(X, U) :=
  RingHom.ker (I.subschemeι.app U).hom

/-- A section lies in `I` exactly when it restricts to zero on the closed subscheme `V(I)`. -/
lemma mem_sections_iff {U : X.Opens} {s : Γ(X, U)} :
    s ∈ I.sections U ↔ I.subschemeι.app U s = 0 :=
  RingHom.mem_ker

/-- The unit function belongs to an ideal sheaf on an open exactly when the open misses its
support. -/
@[simp]
theorem one_mem_sections_iff_le_support_compl (U : X.Opens) :
    (1 : Γ(X, U)) ∈ I.sections U ↔ U ≤ I.support.compl := by
  rw [I.mem_sections_iff, map_one]
  constructor
  · intro h x hx hxI
    rw [← I.range_subschemeι] at hxI
    obtain ⟨z, rfl⟩ := hxI
    have hg := congrArg (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ U) z hx) h
    rw [map_one, map_zero] at hg
    exact one_ne_zero hg
  · intro h
    have hpre : I.subschemeι ⁻¹ᵁ U = ⊥ := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim⟩
      exact h hz (by rw [← I.range_subschemeι]; exact ⟨z, rfl⟩)
    rw [hpre]
    exact Subsingleton.elim _ _

/-- Over an affine open, the sections of the ideal sheaf are the ideal it records there. -/
@[simp]
lemma sections_eq_ideal (U : X.affineOpens) : I.sections U = I.ideal U :=
  I.ker_subschemeι_app U

/-- On an affine scheme, the global sections of the ideal sheaf generated by an ideal `J` of
global sections are `J`. -/
@[simp]
theorem sections_ofIdealTop_top [IsAffine X] (J : Ideal Γ(X, ⊤)) :
    (ofIdealTop J).sections ⊤ = J := by
  rw [sections_eq_ideal (I := ofIdealTop _) ⟨⊤, isAffineOpen_top _⟩]
  simp

/-- Sections of the ideal sheaf restrict to sections of the ideal sheaf. -/
lemma map_mem_sections {U V : X.Opens} (i : V ⟶ U) {s : Γ(X, U)} (hs : s ∈ I.sections U) :
    X.presheaf.map i.op s ∈ I.sections V := by
  rw [mem_sections_iff] at hs ⊢
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.naturality, ConcreteCategory.comp_apply, hs,
    map_zero]

/-- Membership in the ideal sheaf is local: a section whose restrictions to the members of an open
cover of `U` lie in `I` lies in `I`. -/
lemma mem_sections_of_forall_exists {U : X.Opens} {s : Γ(X, U)}
    (hs : ∀ x ∈ U, ∃ (V : X.Opens) (i : V ⟶ U), x ∈ V ∧ X.presheaf.map i.op s ∈ I.sections V) :
    s ∈ I.sections U := by
  rw [mem_sections_iff]
  refine I.subscheme.IsSheaf.section_ext fun z hz ↦ ?_
  obtain ⟨V, i, hxV, hV⟩ := hs (I.subschemeι z) hz
  refine ⟨I.subschemeι ⁻¹ᵁ V, I.subschemeι.preimage_mono i.le, hxV, ?_⟩
  rw [mem_sections_iff] at hV
  rw [map_zero, ← hV, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    Scheme.Hom.naturality]
  -- Both sides restrict along the inclusion `I.subschemeι ⁻¹ᵁ V ≤ I.subschemeι ⁻¹ᵁ U`; the two
  -- morphisms of opens agree since morphisms in a preorder are unique.
  rfl

/-- A regular function lies in `I` as soon as its restriction to every affine open inside its
domain lies in the ideal `I` records there. -/
lemma mem_sections_of_forall_affineOpens {I : X.IdealSheafData} {U : X.Opens}
    {s : Γ(X, U)}
    (hs : ∀ (V : X.affineOpens) (i : (V : X.Opens) ⟶ U), X.presheaf.map i.op s ∈ I.ideal V) :
    s ∈ I.sections U :=
  I.mem_sections_of_forall_exists fun x hx ↦ by
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    refine ⟨V, homOfLE hVU, hxV, ?_⟩
    have := I.sections_eq_ideal ⟨V, hV⟩
    exact this ▸ hs ⟨V, hV⟩ (homOfLE hVU)

/-- The restriction of a section of `I` to an affine open lies in the ideal `I` records there. -/
lemma map_mem_ideal {I : X.IdealSheafData} {U : X.Opens} {s : Γ(X, U)}
    (hs : s ∈ I.sections U) (V : X.affineOpens) (i : (V : X.Opens) ⟶ U) :
    X.presheaf.map i.op s ∈ I.ideal V := by
  rw [← sections_eq_ideal]
  exact I.map_mem_sections i hs

/-- Sections of a smaller ideal sheaf are sections of a larger one. -/
lemma sections_mono {I J : X.IdealSheafData} (h : I ≤ J) (U : X.Opens) :
    I.sections U ≤ J.sections U := fun _ hs ↦
  mem_sections_of_forall_affineOpens fun V i ↦ h V (map_mem_ideal hs V i)

/-- The sections of `I ⊓ J` are the regular functions that are sections of both `I` and `J`. -/
@[simp]
lemma sections_inf {I J : X.IdealSheafData} (U : X.Opens) :
    (I ⊓ J).sections U = I.sections U ⊓ J.sections U :=
  le_antisymm (le_inf (sections_mono inf_le_left U) (sections_mono inf_le_right U))
    fun _ ⟨hI, hJ⟩ ↦ mem_sections_of_forall_affineOpens fun V i ↦
      ⟨map_mem_ideal hI V i, map_mem_ideal hJ V i⟩

/-- The ideal sheaf `I ⊆ 𝒪_X` as a submodule of the sheaf of modules `𝒪_X`. -/
def submodule : (SheafOfModules.unit X.ringCatSheaf).Submodule :=
  Sheaf.idealKernel
    (J := Opens.grothendieckTopology X)
    (R := X.sheaf) (S := (TopCat.Sheaf.pushforward CommRingCat I.subschemeι.base).obj
      I.subscheme.sheaf) ⟨I.subschemeι.c⟩

/-- The component of the submodule `I ⊆ 𝒪_X` at an open is `sections I`. -/
@[simp]
lemma submodule_obj (U : X.Opensᵒᵖ) : I.submodule.toSubmodule.obj U = I.sections U.unop := by
  rw [submodule, sections]
  exact Sheaf.idealKernel_obj _ U

/-- The ideal sheaf `I ⊆ 𝒪_X` as an `𝒪_X`-module. -/
def sheaf : X.Modules :=
  I.submodule.toSheafOfModules

/-- The inclusion `I ⟶ 𝒪_X` of the ideal sheaf into the structure sheaf. -/
def sheafι : I.sheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  I.submodule.ι

instance : Mono I.sheafι :=
  SheafOfModules.Submodule.instMonoι I.submodule

/-- A regular function lying in `sections I U`, as a section of the ideal sheaf over `U`. -/
def sectionMk {U : X.Opens} (s : Γ(X, U)) (hs : s ∈ I.sections U) : Γ(I.sheaf, U) :=
  ⟨s, by
    rw [submodule_obj]
    exact hs⟩

/-- Including a section built from a regular function recovers that function. -/
@[simp]
lemma sheafι_app_sectionMk {U : X.Opens} (s : Γ(X, U)) (hs : s ∈ I.sections U) :
    Scheme.Modules.Hom.app I.sheafι U (I.sectionMk s hs) = s :=
  (rfl)

/-- Sections built from regular functions are equal exactly when the functions are. -/
@[simp]
lemma sectionMk_inj {U : X.Opens} {s t : Γ(X, U)} (hs : s ∈ I.sections U)
    (ht : t ∈ I.sections U) : I.sectionMk s hs = I.sectionMk t ht ↔ s = t :=
  ⟨congrArg (Scheme.Modules.Hom.app I.sheafι U), fun h ↦ by subst h; rfl⟩

/-- The section built from a sum of regular functions is the sum of the sections built from
them. -/
lemma sectionMk_add {U : X.Opens} {s t : Γ(X, U)} (hs : s ∈ I.sections U)
    (ht : t ∈ I.sections U) :
    I.sectionMk (s + t) (add_mem hs ht) = I.sectionMk s hs + I.sectionMk t ht :=
  (rfl)

/-- Scaling the section built from a regular function `s` by `r` gives the section built from
`r * s`. -/
lemma smul_sectionMk {U : X.Opens} (r : Γ(X, U)) {s : Γ(X, U)} (hs : s ∈ I.sections U) :
    r • I.sectionMk s hs = I.sectionMk (r * s) (Ideal.mul_mem_left _ r hs) :=
  (rfl)

/-- The inclusion `I ⟶ 𝒪_X` commutes with restriction to a smaller open. -/
@[simp]
lemma sheafι_app_map {U V : X.Opens} (i : V ⟶ U) (t : Γ(I.sheaf, U)) :
    Scheme.Modules.Hom.app I.sheafι V (I.sheaf.presheaf.map i.op t) =
      X.presheaf.map i.op (Scheme.Modules.Hom.app I.sheafι U t) :=
  (rfl)

/-- The inclusion `I ⟶ 𝒪_X` sends a section of the ideal sheaf over `U` into `sections I U`. -/
lemma sheafι_app_mem (U : X.Opens) (t : Γ(I.sheaf, U)) :
    Scheme.Modules.Hom.app I.sheafι U t ∈ I.sections U := by
  have ht : Scheme.Modules.Hom.app I.sheafι U t ∈ I.submodule.toSubmodule.obj (op U) :=
    t.property
  rwa [submodule_obj] at ht

/-- A section of the ideal sheaf vanishes on the closed subscheme it defines. -/
@[simp]
lemma subschemeι_app_sheafι_app (U : X.Opens) (t : Γ(I.sheaf, U)) :
    I.subschemeι.app U (Scheme.Modules.Hom.app I.sheafι U t) = 0 :=
  (I.mem_sections_iff).mp (I.sheafι_app_mem U t)

/-- Rebuilding a section of `I` from its image in `Γ(X, U)` gives back the section. -/
@[simp]
lemma sectionMk_sheafι_app {U : X.Opens} (t : Γ(I.sheaf, U)) :
    I.sectionMk (Scheme.Modules.Hom.app I.sheafι U t) (I.sheafι_app_mem U t) = t :=
  (rfl)

/-- The inclusion of the ideal sheaf into `𝒪_X` is injective on sections. -/
lemma sheafι_app_injective (U : X.Opens) : Function.Injective (Scheme.Modules.Hom.app I.sheafι U) :=
  Subtype.val_injective

/-- Sections of the ideal sheaf over `U` are linearly equivalent to the ideal of regular functions
on `U` that vanish on the closed subscheme. -/
def sheafSectionsEquiv (U : X.Opens) : Γ(I.sheaf, U) ≃ₗ[Γ(X, U)] I.sections U :=
  LinearEquiv.ofEq _ _ (I.submodule_obj (op U))

/-- The equivalence on sections sends each section to its image in the structure sheaf. -/
@[simp]
lemma coe_sheafSectionsEquiv_apply (U : X.Opens) (t : Γ(I.sheaf, U)) :
    (I.sheafSectionsEquiv U t : Γ(X, U)) = Scheme.Modules.Hom.app I.sheafι U t :=
  (rfl)

/-- The inverse equivalence regards a regular function in the ideal as a section of the sheaf. -/
@[simp]
lemma sheafSectionsEquiv_symm_apply (U : X.Opens) (t : I.sections U) :
    (I.sheafSectionsEquiv U).symm t = I.sectionMk t t.property :=
  (rfl)

/-- The image of the sections of the ideal sheaf in `Γ(X, U)` is `sections I U`. -/
@[simp]
lemma range_sheafι_app (U : X.Opens) :
    Set.range (Scheme.Modules.Hom.app I.sheafι U) = (I.sections U : Set Γ(X, U)) := by
  rw [← I.submodule_obj (op U)]
  exact I.submodule.toSubmodule.range_ι_app (op U)

/-- Over an affine open `U`, the sections of `Iⁿ` are the regular functions in the ideal
`I(U)ⁿ`. -/
theorem range_sheafι_app_pow (U : X.affineOpens) (n : ℕ) :
    Set.range (Scheme.Modules.Hom.app (I ^ n).sheafι U) = ((I.ideal U ^ n : Ideal Γ(X, U)) :
      Set Γ(X, U)) := by
  rw [range_sheafι_app, sections_eq_ideal, ideal_pow, Pi.pow_apply]

/-- A morphism `M ⟶ 𝒪_X` all of whose sections lie in `I` factors through the ideal sheaf `I`. -/
def sheafLift {M : X.Modules} (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (hφ : ∀ (U : X.Opens) (s : Γ(M, U)), Scheme.Modules.Hom.app φ U s ∈ I.sections U) :
    M ⟶ I.sheaf :=
  I.submodule.lift φ fun U s ↦ by
    rw [submodule_obj]
    exact hφ U.unop s

/-- `sheafLift` factors `φ` through `I`: composing it with the inclusion `I ⟶ 𝒪_X` recovers
`φ`. -/
@[simp, reassoc]
lemma sheafLift_ι {M : X.Modules} (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (hφ : ∀ (U : X.Opens) (s : Γ(M, U)), Scheme.Modules.Hom.app φ U s ∈ I.sections U) :
    I.sheafLift φ hφ ≫ I.sheafι = φ :=
  SheafOfModules.Submodule.lift_ι _ _ _

/-- The inclusion of ideal sheaves as modules for `I ≤ J`. -/
def sheafHomOfLE {J : X.IdealSheafData} (h : I ≤ J) : I.sheaf ⟶ J.sheaf :=
  SheafOfModules.Submodule.homOfLE (N₁ := I.submodule) (N₂ := J.submodule) <|
    SheafOfModules.Submodule.le_iff.mpr fun U ↦ by
      rw [I.submodule_obj U, J.submodule_obj U]
      exact sections_mono h U.unop

/-- Inclusion into a larger ideal sheaf preserves the inclusion into the structure sheaf. -/
@[simp, reassoc]
lemma sheafHomOfLE_sheafι {J : X.IdealSheafData} (h : I ≤ J) :
    I.sheafHomOfLE h ≫ J.sheafι = I.sheafι :=
  SheafOfModules.Submodule.homOfLE_ι _

/-- The inclusion of an ideal sheaf into itself is the identity. -/
@[simp]
lemma sheafHomOfLE_refl : I.sheafHomOfLE le_rfl = 𝟙 _ :=
  (cancel_mono I.sheafι).mp ((I.sheafHomOfLE_sheafι le_rfl).trans (Category.id_comp _).symm)

/-- Inclusions of ideal sheaves compose. -/
@[reassoc (attr := simp)]
lemma sheafHomOfLE_comp {J K : X.IdealSheafData} (h : I ≤ J) (h' : J ≤ K) :
    I.sheafHomOfLE h ≫ J.sheafHomOfLE h' = I.sheafHomOfLE (h.trans h') :=
  (cancel_mono K.sheafι).mp <| (Category.assoc _ _ _).trans <| by
    rw [sheafHomOfLE_sheafι, sheafHomOfLE_sheafι, sheafHomOfLE_sheafι]

/-- The inclusion into a larger ideal sheaf is a monomorphism. -/
instance mono_sheafHomOfLE {J : X.IdealSheafData} (h : I ≤ J) :
    Mono (I.sheafHomOfLE h) :=
  mono_of_mono_fac (I.sheafHomOfLE_sheafι h)

/-- Including a section into a larger ideal sheaf preserves its underlying regular function. -/
@[simp]
lemma sheafι_app_sheafHomOfLE_app {J : X.IdealSheafData} (h : I ≤ J) (U : X.Opens)
    (s : Γ(I.sheaf, U)) :
    Scheme.Modules.Hom.app J.sheafι U (Scheme.Modules.Hom.app (I.sheafHomOfLE h) U s) =
      Scheme.Modules.Hom.app I.sheafι U s :=
  ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U) (I.sheafHomOfLE_sheafι h)) s

/-- The inclusion into a larger ideal carries a section represented by a function
to the section represented by the same function. -/
@[simp]
lemma sheafHomOfLE_app_sectionMk {J : X.IdealSheafData} (h : I ≤ J) {U : X.Opens}
    {s : Γ(X, U)} (hs : s ∈ I.sections U) :
    Scheme.Modules.Hom.app (I.sheafHomOfLE h) U (I.sectionMk s hs) =
      J.sectionMk s (sections_mono h U hs) := by
  apply J.sheafι_app_injective
  rw [sheafι_app_sheafHomOfLE_app, sheafι_app_sectionMk, sheafι_app_sectionMk]

/-- A section of a larger ideal sheaf comes from the smaller one precisely when its underlying
regular function belongs to the smaller ideal of sections. -/
lemma mem_range_sheafHomOfLE_app_iff {J : X.IdealSheafData} (h : I ≤ J) (U : X.Opens)
    (s : Γ(J.sheaf, U)) :
    s ∈ Set.range (Scheme.Modules.Hom.app (I.sheafHomOfLE h) U) ↔
      Scheme.Modules.Hom.app J.sheafι U s ∈ I.sections U := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [I.sheafι_app_sheafHomOfLE_app h]
    exact I.sheafι_app_mem U t
  · intro hs
    exact ⟨I.sectionMk _ hs, (I.sheafHomOfLE_app_sectionMk h hs).trans
      (J.sectionMk_sheafι_app s)⟩

/-- Every regular function is a section of the unit ideal sheaf, which cuts out the empty closed
subscheme. -/
@[simp]
lemma sections_top (U : X.Opens) : (⊤ : X.IdealSheafData).sections U = ⊤ :=
  -- The closed subscheme cut out by `⊤` is empty, so its rings of sections are zero.
  eq_top_iff.mpr fun _ _ ↦ (mem_sections_iff _).mpr (Subsingleton.elim _ _)

/-- The inclusion of the unit ideal sheaf into `𝒪_X` is an isomorphism. -/
instance isIso_sheafι_top : IsIso (⊤ : X.IdealSheafData).sheafι := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨sheafι_app_injective _ U, fun s ↦ ⟨sectionMk _ s ?_, rfl⟩⟩
  rw [sections_top]
  exact Submodule.mem_top

/-- Only the zero function is a section of the zero ideal sheaf, which cuts out all of `X`. -/
@[simp]
lemma sections_bot (U : X.Opens) : (⊥ : X.IdealSheafData).sections U = ⊥ := by
  have := (isIso_subschemeι_iff_eq_bot (⊥ : X.IdealSheafData)).mpr rfl
  -- The closed immersion `V(⊥) ⟶ X` is an isomorphism, so it is injective on sections.
  refine eq_bot_iff.mpr fun s hs ↦ (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    ((⊥ : X.IdealSheafData).subschemeι.app U)).1).mp ((mem_sections_iff _).mp hs)

/-- The zero ideal sheaf is the zero module. -/
theorem isZero_sheaf_bot : Limits.IsZero (⊥ : X.IdealSheafData).sheaf := by
  refine (Limits.IsZero.iff_id_eq_zero _).mpr
    (Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app, ConcreteCategory.id_apply,
    AddCommGrpCat.hom_zero, zero_apply]
  have ht : Scheme.Modules.Hom.app (⊥ : X.IdealSheafData).sheafι U t ∈ (⊥ : Ideal Γ(X, U)) :=
    sections_bot U ▸ sheafι_app_mem _ U t
  exact sheafι_app_injective _ U (((Ideal.mem_bot (R := Γ(X, U))).mp ht).trans (map_zero _).symm)

end

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The sections of an ideal sheaf contained in the kernel of a morphism pull back to zero. -/
lemma app_eq_zero_of_mem_sections (f : X ⟶ Y) {I : Y.IdealSheafData} (h : I ≤ f.ker)
    {U : Y.Opens} {s : Γ(Y, U)} (hs : s ∈ I.sections U) : f.app U s = 0 := by
  have hs' : f.imageι.app U s = 0 :=
    f.ker.mem_sections_iff.mp (IdealSheafData.sections_mono h U hs)
  rw [Scheme.Hom.congr_app f.toImage_imageι.symm U, Scheme.Hom.comp_app]
  simp [hs']

/-- Sections of the kernel ideal sheaf of a quasi-compact morphism are exactly the regular
functions whose pullback to its source vanishes. -/
@[simp]
lemma mem_ker_sections_iff (f : X ⟶ Y) [QuasiCompact f]
    {U : Y.Opens} {s : Γ(Y, U)} :
    s ∈ f.ker.sections U ↔ f.app U s = 0 := by
  refine ⟨f.app_eq_zero_of_mem_sections le_rfl, fun hs ↦
    IdealSheafData.mem_sections_of_forall_affineOpens fun V i ↦ ?_⟩
  rw [f.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, f.naturality,
    CommRingCat.comp_apply, hs, map_zero]

/-- If two maps agree after precomposition with a quasi-compact morphism, the difference
of their pullbacks of a regular function belongs to the kernel ideal of that morphism. -/
lemma sub_mem_ker_sections_of_comp_eq
    {Z P X : Scheme.{u}} (δ : Z ⟶ P) [QuasiCompact δ] {g f : P ⟶ X}
    (h : δ ≫ g = δ ≫ f) {U : X.Opens} {V : P.Opens}
    (hg : V ≤ g ⁻¹ᵁ U) (hf : V ≤ f ⁻¹ᵁ U) (a : Γ(X, U)) :
    g.appLE U V hg a - f.appLE U V hf a ∈ δ.ker.sections V := by
  rw [δ.mem_ker_sections_iff, map_sub, sub_eq_zero]
  have sq : CommSq δ δ g f := ⟨h⟩
  simpa only [ConcreteCategory.comp_apply, Scheme.Hom.appLE_eq_app] using
    ConcreteCategory.congr_hom
      (sq.appLE_comp_appLE_eq U V V (δ ⁻¹ᵁ V) le_rfl hg le_rfl hf) a

/-- The restriction of the `n`th power of the kernel ideal of `δ` along `δ`. -/
noncomputable abbrev pullbackKerPow {P : Scheme.{u}} (δ : X ⟶ P) (n : ℕ) : X.Modules :=
  (Scheme.Modules.pullback δ).obj (δ.ker ^ n).sheaf

end AlgebraicGeometry.Scheme.Hom
