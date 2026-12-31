/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# Kernels of group schemes

This file constructs the scheme-theoretic kernel of an arbitrary homomorphism of group schemes
over an arbitrary base. It is the categorical kernel in `Grp (Over S)`, equivalently the fibre of
the homomorphism over the identity section. No affineness, finiteness, or flatness hypothesis is
imposed. Its points with values in any `Z` over the base are the points of the source killed by the
homomorphism, as a group, and it is commutative when the source is.

Formation of this kernel commutes with arbitrary base change. Categorically, this follows because
pullback of schemes over a base preserves limits, limits of group objects are created by the
forgetful functor, and that functor reflects limits. The comparison isomorphism is Mathlib's
canonical `PreservesKernel.iso`; its compatibility with inclusions and maps between kernels is
recorded explicitly for downstream use.

## Main declarations

* `TauCeti.GroupScheme.isPullback_kernel`: a group-scheme kernel is the fibre over the identity.
* `TauCeti.GroupScheme.kernelPointsMulEquiv`: the points of a kernel with values in `Z` are the
  kernel of the induced homomorphism on points with values in `Z`.
* `TauCeti.GroupScheme.kernel_ι_comp_eq_zero_iff`: a homomorphism vanishes on the kernel of `f`
  exactly when it kills every point that `f` kills.
* `TauCeti.GroupScheme.isPullback_hom_of_isLimit_kernelFork`: any kernel of a homomorphism of
  group schemes is the fibre over the unit section.
* `TauCeti.GroupScheme.isPullback_kernel_left`: on underlying schemes, the kernel with its
  structure morphism is the fibre over the identity section.
* `TauCeti.GroupScheme.isFinite_kernel_hom`, `TauCeti.GroupScheme.isAffineHom_kernel_hom`,
  `TauCeti.GroupScheme.flat_kernel_hom`, `TauCeti.GroupScheme.locallyOfFiniteType_kernel_hom` and
  `TauCeti.GroupScheme.locallyOfFinitePresentation_kernel_hom`: the kernel of a homomorphism that
  is finite, affine, flat, locally of finite type, or locally of finite presentation has the same
  property over the base.
* `TauCeti.GroupScheme.isClosedImmersion_kernel_ι_hom_hom_left`: the kernel of a homomorphism into
  a separated group scheme is a closed subscheme of the source.
* `TauCeti.GroupScheme.isCommMonObj_kernel`: the kernel of a homomorphism out of a commutative
  group scheme is commutative.
* `TauCeti.GroupScheme.kernelBaseChangeIso`: the canonical isomorphism from the base change of a
  kernel to the kernel of the base-changed homomorphism.
* `TauCeti.GroupScheme.kernelMap_comp_kernelBaseChangeIso_inv`: naturality of the comparison
  isomorphism with respect to commutative squares.

The categorical kernel and comparison constructions are provided by
`Mathlib.CategoryTheory.Limits.Shapes.Kernels` and
`Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry

universe u

/-- The canonical isomorphism from the base change of a scheme-theoretic kernel to the kernel of
the base-changed homomorphism. -/
noncomputable def kernelBaseChangeIso {S T : Scheme.{u}} (s : T ⟶ S)
    {G H : Grp (Over S)} (f : G ⟶ H) :
    (Over.pullback s).mapGrp.obj (kernel f) ≅
      kernel ((Over.pullback s).mapGrp.map f) :=
  PreservesKernel.iso (Over.pullback s).mapGrp f

/-- The forward base-change comparison intertwines the two kernel inclusions. -/
@[reassoc (attr := simp)]
lemma kernelBaseChangeIso_hom_comp_ι {S T : Scheme.{u}} (s : T ⟶ S)
    {G H : Grp (Over S)} (f : G ⟶ H) :
    (kernelBaseChangeIso s f).hom ≫
        kernel.ι ((Over.pullback s).mapGrp.map f) =
      (Over.pullback s).mapGrp.map (kernel.ι f) := by
  simp [kernelBaseChangeIso, PreservesKernel.iso_hom]

/-- The kernel comparison still intertwines inclusions after identifying the base-changed
homomorphism with an equal one. -/
@[reassoc]
lemma kernelBaseChangeIso_hom_comp_kernelIsoOfEq_hom_comp_ι {S T : Scheme.{u}} (s : T ⟶ S)
    {G H : Grp (Over S)} (f : G ⟶ H)
    {g : (Over.pullback s).mapGrp.obj G ⟶ (Over.pullback s).mapGrp.obj H}
    (h : (Over.pullback s).mapGrp.map f = g) :
    ((kernelBaseChangeIso s f).hom ≫ (kernelIsoOfEq h).hom) ≫ kernel.ι g =
      (Over.pullback s).mapGrp.map (kernel.ι f) := by
  rw [Category.assoc, kernelIsoOfEq_hom_comp_ι, kernelBaseChangeIso_hom_comp_ι]

/-- The inverse base-change comparison intertwines the two kernel inclusions. -/
@[reassoc (attr := simp)]
lemma kernelBaseChangeIso_inv_comp_ι {S T : Scheme.{u}} (s : T ⟶ S)
    {G H : Grp (Over S)} (f : G ⟶ H) :
    (kernelBaseChangeIso s f).inv ≫
        (Over.pullback s).mapGrp.map (kernel.ι f) =
      kernel.ι ((Over.pullback s).mapGrp.map f) :=
  PreservesKernel.iso_inv_ι (Over.pullback s).mapGrp f

/-- The base-change comparison for kernels is natural in commutative squares of group-scheme
homomorphisms. -/
@[reassoc]
lemma kernelMap_comp_kernelBaseChangeIso_inv {S T : Scheme.{u}} (s : T ⟶ S)
    {G₁ H₁ G₂ H₂ : Grp (Over S)} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂)
    (g : G₁ ⟶ G₂) (h : H₁ ⟶ H₂) (w : f₁ ≫ h = g ≫ f₂) :
    kernel.map ((Over.pullback s).mapGrp.map f₁) ((Over.pullback s).mapGrp.map f₂)
        ((Over.pullback s).mapGrp.map g) ((Over.pullback s).mapGrp.map h)
          (by rw [← Functor.map_comp, w, Functor.map_comp]) ≫
        (kernelBaseChangeIso s f₂).inv =
      (kernelBaseChangeIso s f₁).inv ≫
        (Over.pullback s).mapGrp.map (kernel.map f₁ f₂ g h w) :=
  kernelMap_comp_preservesKernelIso_inv (Over.pullback s).mapGrp f₁ f₂ g h w

/-- The categorical kernel of a group-scheme homomorphism is its fibre over the identity section.
The horizontal maps are the kernel inclusion and the identity section; the other map from the
kernel is the unique morphism to the trivial group scheme. -/
theorem isPullback_kernel {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H) :
    IsPullback (kernel.ι f)
      (0 : kernel f ⟶ Grp.trivial (Over S)) f
      (0 : Grp.trivial (Over S) ⟶ H) :=
  (IsPullback.kernel_ι f).of_iso (Iso.refl _) (Iso.refl _)
    ((isZero_zero _).iso (Grp.isZero_trivial _)) (Iso.refl _) (by simp) (by simp) (by simp)
    (by simp)

/-! ### Points of a kernel -/

section Points

open MonObj

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)

/-- A homomorphism of group schemes kills its kernel: the composite of the kernel inclusion and
the homomorphism is the unit point. -/
@[reassoc (attr := simp)]
theorem kernel_ι_comp_hom : (kernel.ι f).hom.hom ≫ f.hom.hom = 1 :=
  congrArg (fun g ↦ g.hom.hom) (kernel.condition f)

/-- The categorical kernel of a homomorphism of group schemes, as a square of `Over S`: it is the
fibre of the homomorphism over the unit section. -/
theorem isPullback_kernel_hom :
    IsPullback (kernel.ι f).hom.hom (CartesianMonoidalCategory.toUnit _) f.hom.hom η[H.X] :=
  (isPullback_kernel f).map (Grp.forget _)

variable {f} in
/-- A kernel of a homomorphism of group schemes, as a square of `Over S`: a homomorphism
`i : K ⟶ G` which is a kernel of `f` is the fibre of `f` over the unit section. -/
theorem isPullback_hom_of_isLimit_kernelFork {K : Grp (Over S)} {i : K ⟶ G} {w : i ≫ f = 0}
    (hk : IsLimit (KernelFork.ofι i w)) :
    IsPullback i.hom.hom (CartesianMonoidalCategory.toUnit _) f.hom.hom η[H.X] := by
  -- compare `i` with the categorical kernel, which is the fibre over the unit section
  let e := hk.conePointUniqueUpToIso (kernelIsKernel f)
  have he : e.inv ≫ i = kernel.ι f := by
    rw [Iso.inv_comp_eq]
    exact (hk.conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero).symm
  exact (isPullback_kernel_hom f).of_iso ((Grp.forget _).mapIso e.symm) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simpa using (congrArg (fun f ↦ f.hom.hom) he).symm) (by simp) (by simp)
    (by simp)

/-- The inclusion of the kernel of a homomorphism of group schemes is a monomorphism of
`Over S`. -/
instance mono_kernel_ι_hom : Mono (kernel.ι f).hom.hom :=
  inferInstanceAs (Mono ((Grp.forget _).map (kernel.ι f)))

/-- On underlying schemes, the kernel of a homomorphism of group schemes, with its structure
morphism to the base, is the fibre of the homomorphism over the identity section. -/
theorem isPullback_kernel_left :
    IsPullback (kernel.ι f).hom.hom.left (kernel f).X.hom f.hom.hom.left η[H.X].left :=
  (isPullback_kernel_hom f).map (Over.forget S)

/-- The kernel of a finite homomorphism of group schemes is finite over the base. -/
instance isFinite_kernel_hom [IsFinite f.hom.hom.left] : IsFinite (kernel f).X.hom :=
  MorphismProperty.of_isPullback (isPullback_kernel_left f) ‹_›

/-- The kernel of an affine homomorphism of group schemes is affine over the base. -/
instance isAffineHom_kernel_hom [IsAffineHom f.hom.hom.left] : IsAffineHom (kernel f).X.hom :=
  MorphismProperty.of_isPullback (isPullback_kernel_left f) ‹_›

/-- The kernel of a flat homomorphism of group schemes is flat over the base. -/
instance flat_kernel_hom [Flat f.hom.hom.left] : Flat (kernel f).X.hom :=
  MorphismProperty.of_isPullback (isPullback_kernel_left f) ‹_›

/-- The kernel of a homomorphism of group schemes locally of finite type is locally of finite
type over the base. -/
instance locallyOfFiniteType_kernel_hom [LocallyOfFiniteType f.hom.hom.left] :
    LocallyOfFiniteType (kernel f).X.hom :=
  MorphismProperty.of_isPullback (isPullback_kernel_left f) ‹_›

/-- The kernel of a homomorphism of group schemes locally of finite presentation is locally of
finite presentation over the base. -/
instance locallyOfFinitePresentation_kernel_hom [LocallyOfFinitePresentation f.hom.hom.left] :
    LocallyOfFinitePresentation (kernel f).X.hom :=
  MorphismProperty.of_isPullback (isPullback_kernel_left f) ‹_›

/-- The kernel of a homomorphism into a separated group scheme is a closed subscheme of the
source: it is the base change of the identity section of the target, which is a closed
immersion. -/
instance isClosedImmersion_kernel_ι_hom_hom_left [IsSeparated H.X.hom] :
    IsClosedImmersion (kernel.ι f).hom.hom.left :=
  MorphismProperty.of_isPullback (isPullback_kernel_left f).flip inferInstance

variable {f} {Z : Over S}

/-- The point of the kernel of `f` given by a point `x` of `G` with values in `Z` which is killed
by `f`. -/
noncomputable def kernelLift (x : Z ⟶ G.X) (hx : x ≫ f.hom.hom = 1) : Z ⟶ (kernel f).X :=
  (isPullback_kernel_hom f).lift x (CartesianMonoidalCategory.toUnit Z) (by rw [hx, Hom.one_def])

/-- The point `kernelLift x hx` of the kernel maps to `x` in `G`. -/
@[reassoc (attr := simp)]
theorem kernelLift_ι (x : Z ⟶ G.X) (hx : x ≫ f.hom.hom = 1) :
    kernelLift x hx ≫ (kernel.ι f).hom.hom = x :=
  IsPullback.lift_fst _ _ _ _

/-- Two points of the kernel of `f` agree if their images in `G` do. -/
theorem kernel_hom_ext {y y' : Z ⟶ (kernel f).X}
    (h : y ≫ (kernel.ι f).hom.hom = y' ≫ (kernel.ι f).hom.hom) : y = y' :=
  (cancel_mono _).1 h

variable (f) in
/-- The point `a⁻¹ * b` of the kernel for two points with the same image. -/
noncomputable def kernelDifference {T : Over S} (a b : T ⟶ G.X)
    (hab : a ≫ f.hom.hom = b ≫ f.hom.hom) : T ⟶ (kernel f).X :=
  kernelLift (a⁻¹ * b) (by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hab, inv_mul_cancel])

variable (f) in
/-- The kernel inclusion sends the difference point to the quotient of the two lifts. -/
@[reassoc (attr := simp)]
theorem kernelDifference_ι {T : Over S} (a b : T ⟶ G.X) (hab) :
    kernelDifference f a b hab ≫ (kernel.ι f).hom.hom = a⁻¹ * b :=
  kernelLift_ι _ _

variable (f) in
/-- A group-scheme homomorphism whose kernel is isomorphic to the base via its structure
morphism is a monomorphism on underlying schemes. -/
theorem scheme_mono_of_iso_kernel_structure [IsIso (kernel f).X.hom] :
    Mono f.hom.hom.left := by
  have : Mono f.hom.hom := by
    constructor
    intro T a b hab
    have hr : kernelDifference f a b hab = 1 := by
      apply Over.OverMorphism.ext
      apply (cancel_mono (kernel f).X.hom).mp
      rw [Over.w, Over.w]
    have h := kernelDifference_ι f a b hab
    rw [hr, MonObj.one_comp] at h
    exact inv_mul_eq_one.mp h.symm
  exact Over.mono_left_of_mono f.hom.hom

/-- A point `x` of `G` with values in `Z` factors through the kernel of `f` if and only if `f`
kills it. -/
theorem exists_comp_kernel_ι_hom_iff (x : Z ⟶ G.X) :
    (∃ y, y ≫ (kernel.ι f).hom.hom = x) ↔ x ≫ f.hom.hom = 1 := by
  refine ⟨?_, fun hx ↦ ⟨kernelLift x hx, kernelLift_ι x hx⟩⟩
  rintro ⟨y, rfl⟩
  rw [Category.assoc, kernel_ι_comp_hom, comp_one]

variable (f) in
/-- A homomorphism `g` out of `G` vanishes on the kernel of `f` if and only if it kills every
point of `G`, with values in any scheme over the base, that `f` kills. -/
theorem kernel_ι_comp_eq_zero_iff {H' : Grp (Over S)} (g : G ⟶ H') :
    kernel.ι f ≫ g = 0 ↔
      ∀ (Z : Over S) (x : Z ⟶ G.X), x ≫ f.hom.hom = 1 → x ≫ g.hom.hom = 1 := by
  have hzero : (0 : kernel f ⟶ H').hom.hom = 1 := by
    rw [Grp.zero_hom, Mon.zero_hom, Hom.one_def]
  refine ⟨fun h Z x hx ↦ ?_, fun h ↦ Grp.hom_ext _ _ ?_⟩
  · rw [← kernelLift_ι x hx, Category.assoc, ← Grp.comp_hom_hom, h, hzero, comp_one]
  · rw [Grp.comp_hom_hom, hzero]
    exact h _ _ (kernel_ι_comp_hom f)

variable (f Z)

/-- **The points of a kernel.** The points of the kernel of a homomorphism `f : G ⟶ H` of group
schemes with values in `Z` form the kernel of the induced homomorphism from the points of `G` to
the points of `H` with values in `Z`. -/
noncomputable def kernelPointsMulEquiv :
    (Z ⟶ (kernel f).X) ≃* (IsMonHom.monoidHom f.hom.hom Z).ker where
  toFun y := ⟨y ≫ (kernel.ι f).hom.hom, by simp⟩
  invFun x := kernelLift x.val (MonoidHom.mem_ker.1 x.property :)
  left_inv y := kernel_hom_ext (kernelLift_ι _ _)
  right_inv x := Subtype.ext (kernelLift_ι _ _)
  map_mul' y y' := Subtype.ext (MonObj.mul_comp _ _ _)

/-- A point of the kernel corresponds to its image in `G`. -/
@[simp]
theorem coe_kernelPointsMulEquiv_apply (y : Z ⟶ (kernel f).X) :
    (kernelPointsMulEquiv f Z y : Z ⟶ G.X) = y ≫ (kernel.ι f).hom.hom :=
  (rfl)

/-- The point of the kernel corresponding to a point `x` of `G` killed by `f` maps to `x` in
`G`. -/
@[simp]
theorem kernelPointsMulEquiv_symm_apply_ι (x : (IsMonHom.monoidHom f.hom.hom Z).ker) :
    (kernelPointsMulEquiv f Z).symm x ≫ (kernel.ι f).hom.hom = x :=
  kernelLift_ι x.val (MonoidHom.mem_ker.1 x.property :)

/-- **The kernel of a homomorphism out of a commutative group scheme is commutative**: its group
law is the restriction of that of the source. -/
instance isCommMonObj_kernel [IsCommMonObj G.X] : IsCommMonObj (kernel f).X :=
  (isCommMonObj_iff_isMulCommutative _).2 fun _ ↦ ⟨⟨fun y y' ↦ kernel_hom_ext (by
    simp only [MonObj.mul_comp, mul_comm])⟩⟩

end Points

/-- The underlying-scheme isomorphism from the base change of a scheme-theoretic kernel to the
kernel of the base-changed homomorphism. -/
noncomputable def kernelBaseChangeSchemeIso {S T : Scheme.{u}} (s : T ⟶ S)
    {G H : Grp (Over S)} (f : G ⟶ H) :
    ((Over.pullback s).mapGrp.obj (kernel f)).X.left ≅
      (kernel ((Over.pullback s).mapGrp.map f)).X.left :=
  (Grp.forget (Over T) ⋙ Over.forget T).mapIso (kernelBaseChangeIso s f)

/-- The forward underlying-scheme comparison intertwines the two kernel inclusions. -/
@[reassoc (attr := simp)]
lemma kernelBaseChangeSchemeIso_hom_comp_ι {S T : Scheme.{u}} (s : T ⟶ S)
    {G H : Grp (Over S)} (f : G ⟶ H) :
    (kernelBaseChangeSchemeIso s f).hom ≫
        (kernel.ι ((Over.pullback s).mapGrp.map f)).hom.hom.left =
      ((Over.pullback s).mapGrp.map (kernel.ι f)).hom.hom.left :=
  congrArg (fun k ↦ k.hom.hom.left) (kernelBaseChangeIso_hom_comp_ι s f)

/-- The inverse underlying-scheme comparison intertwines the two kernel inclusions. -/
@[reassoc (attr := simp)]
lemma kernelBaseChangeSchemeIso_inv_comp_ι {S T : Scheme.{u}} (s : T ⟶ S)
    {G H : Grp (Over S)} (f : G ⟶ H) :
    (kernelBaseChangeSchemeIso s f).inv ≫
        (pullback.lift
          (pullback.fst (kernel f).X.hom s ≫ (kernel.ι f).hom.hom.left)
          (pullback.snd (kernel f).X.hom s)
          ((Category.assoc _ _ _).trans <|
            (congrArg (pullback.fst (kernel f).X.hom s ≫ ·)
              (kernel.ι f).hom.hom.w).trans pullback.condition) :
          ((Over.pullback s).mapGrp.obj (kernel f)).X.left ⟶
            ((Over.pullback s).mapGrp.obj G).X.left) =
      (kernel.ι ((Over.pullback s).mapGrp.map f)).hom.hom.left := by
  refine (Iso.inv_comp_eq _).2 ((kernelBaseChangeSchemeIso_hom_comp_ι s f).trans ?_).symm
  rw [Functor.mapGrp_map_hom_hom]
  exact Over.pullback_map_left s (kernel f).X

end TauCeti.GroupScheme
