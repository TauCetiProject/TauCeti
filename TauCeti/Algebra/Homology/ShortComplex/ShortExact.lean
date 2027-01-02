/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.Algebra.Homology.ShortComplex.Biproduct
import TauCeti.CategoryTheory.Preadditive.Injective.Basic
import TauCeti.Algebra.Homology.ShortComplex.Exact
import TauCeti.CategoryTheory.Exact.KernelCokernelPair

/-!
# Short exact kernel and cokernel sequences

This file records that the canonical kernel sequence of an epimorphism and the canonical cokernel
sequence of a monomorphism are short exact, and that a short complex of functors with values in
an abelian category is short exact as soon as it is short exact objectwise. Componentwise binary
direct sums also preserve short exactness. The two maps of a short exact sequence split
simultaneously.

## Main statements

* `CategoryTheory.ShortComplex.ShortExact.isSplitMono_f_iff_isSplitEpi_g`: the initial map splits
  if and only if the final map splits.
* `CategoryTheory.ShortComplex.Exact.isIso_cokernelDesc`: in an exact sequence with epimorphic
  final map, the final map induces an isomorphism from the cokernel of the initial map.
* `TauCeti.kernelSequence_shortExact`: the kernel sequence of an epimorphism is short exact.
* `TauCeti.cokernelSequence_shortExact`: the cokernel sequence of a monomorphism is short exact.
* `TauCeti.cokernelCompSequence`: the sequence `cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` of
  composable `a` and `b`, with `TauCeti.cokernelCompSequence_shortExact` its short exactness when
  `b` is a monomorphism.
* `TauCeti.kernelCokernelCompSequence_snakeInput_L₀_shortExact`: for composable `a` and `b` with
  `a` an epimorphism, `kernel a ⟶ kernel (a ≫ b) ⟶ kernel b` is short exact.
* `TauCeti.kernelCokernelCompSequence_shortExact_of_mono_of_epi`: for composable `a` and `b` with
  `a` a monomorphism and `a ≫ b` an epimorphism, `kernel (a ≫ b) ⟶ kernel b ⟶ cokernel a` is
  short exact.
* `TauCeti.cokernelOfLEKernelSubobjectIso`: for an epimorphism `a`, the quotient of the kernel of
  `a ≫ b` by the kernel of `a` is the kernel of `b`.
* `TauCeti.cokernelKernelSubobjectArrowIso`: for an epimorphism `a`, the quotient by the kernel of
  `a` is the target of `a`.
* `TauCeti.cokernelSequenceToCokernelCompSequence`: the morphism from `Y ⟶ Z ⟶ cokernel b` to
  that sequence.
* `TauCeti.cokernelCompSequenceMap`: the morphism between two such sequences induced by a
  commutative ladder between the composable pairs.
* `CategoryTheory.ShortComplex.shortExact_iff_forall_evaluation`: a short complex of functors is
  short exact if and only if it is short exact after evaluation at every object, with
  `CategoryTheory.ShortComplex.shortExact_of_forall_evaluation` the backward direction.
* `CategoryTheory.ShortComplex.Exact.shortExact_factorThruImage`: an exact sequence
  `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` gives the short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ image (X₂ ⟶ X₃) ⟶ 0`.
* `CategoryTheory.ShortComplex.shortExact_image_ι_cokernel_π`: the sequence
  `0 ⟶ image g ⟶ Y ⟶ cokernel g ⟶ 0` of a morphism `g : X ⟶ Y` is short exact.
* `CategoryTheory.ShortComplex.ShortExact.biprod`: a componentwise binary direct sum of short
  exact sequences is short exact.
* `CategoryTheory.ShortComplex.ShortExact.biprod_map_id`: adding an object to the first two terms
  of a short exact sequence keeps it short exact.
* `CategoryTheory.ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono`: precomposing the first map
  of an exact sequence with an epimorphism and postcomposing the second with a monomorphism keeps
  it exact.
* `CategoryTheory.ShortComplex.ShortExact.of_isColimit_cokernelCofork`: the cokernel of a morphism
  of short exact sequences whose third component is a monomorphism is short exact; the source
  only needs to be exact with an epimorphic second map.
* `CategoryTheory.ShortComplex.ShortExact.of_isLimit_kernelFork`: dually, the kernel of a morphism
  of short exact sequences whose first component is an epimorphism is short exact; the target only
  needs to be exact with a monomorphic first map.
* `CategoryTheory.Functor.cokernelMapFToMapX₃`: for a functor `G` and a short complex
  `X ⟶ I ⟶ Q`, the morphism `coker (G X ⟶ G I) ⟶ G Q`, with
  `CategoryTheory.Functor.shortExact_cokernelMapFToMapX₃` the short exactness of
  `0 ⟶ coker (G X ⟶ G I) ⟶ G Q ⟶ coker (G I ⟶ G Q) ⟶ 0` when `G` is left exact and `X ⟶ I ⟶ Q`
  is short exact.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The second map in the kernel sequence of an epimorphism is an epimorphism. -/
instance epi_kernelSequence_g {X Y : C} (f : X ⟶ Y) [Epi f] :
    Epi (ShortComplex.kernelSequence f).g :=
  (inferInstance : Epi f)

/-- The kernel sequence of an epimorphism is short exact. -/
lemma kernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Epi f] :
    (ShortComplex.kernelSequence f).ShortExact :=
  { exact := ShortComplex.kernelSequence_exact _ }

/-- In an abelian category with split monomorphisms, every epimorphism splits. -/
theorem splitEpiCategory_of_splitMonoCategory [SplitMonoCategory C] : SplitEpiCategory C where
  isSplitEpi_of_epi {X Y} f _ := by
    let (Z : C) : Injective Z := CategoryTheory.injective_of_splitMonoCategory Z
    exact (kernelSequence_shortExact f).splittingOfInjective.isSplitEpi_g

/-- The first map in the cokernel sequence of a monomorphism is a monomorphism. -/
instance mono_cokernelSequence_f {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (ShortComplex.cokernelSequence f).f :=
  (inferInstance : Mono f)

/-- The cokernel sequence of a monomorphism is short exact. -/
lemma cokernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.cokernelSequence f).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact _ }

section Comp

variable {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)

/-- The sequence `cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` of the composable pair `(a, b)`,
whose maps are induced by `b` and by `𝟙 Z`. It is the last row of Mathlib's
`kernelCokernelCompSequence.snakeInput a b` (`TauCeti.cokernelCompSequence_eq`), with its objects
written as cokernels. -/
@[simps]
noncomputable abbrev cokernelCompSequence : ShortComplex C :=
  ShortComplex.mk (cokernel.map a (a ≫ b) (𝟙 _) b (by simp))
    (cokernel.map (a ≫ b) b a (𝟙 _) (by simp)) (by ext; simp)

/-- The sequence `TauCeti.cokernelCompSequence a b` is the last row of Mathlib's
`kernelCokernelCompSequence.snakeInput a b`. -/
lemma cokernelCompSequence_eq :
    cokernelCompSequence a b = (kernelCokernelCompSequence.snakeInput a b).L₃ :=
  rfl

/-- The sequence `cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` is short exact when `b` is a
monomorphism. -/
lemma cokernelCompSequence_shortExact [Mono b] : (cokernelCompSequence a b).ShortExact := by
  have hE := kernelCokernelCompSequence_exact a b
  refine ShortComplex.ShortExact.mk' (kernelCokernelCompSequence.snakeInput a b).L₃_exact ?_ ?_
  · exact (hE.exact 2).mono_g (by
      dsimp
      rw [kernelCokernelCompSequence.δ_fac, kernel.ι_of_mono, zero_comp, neg_zero])
  · have : Epi (kernelCokernelCompSequence.snakeInput a b).L₂.g :=
      inferInstanceAs (Epi (biprod.snd : Y ⊞ Z ⟶ Z))
    exact (kernelCokernelCompSequence.snakeInput a b).epi_L₃_g

/-- The sequence `kernel a ⟶ kernel (a ≫ b) ⟶ kernel b`, the first row of Mathlib's
`kernelCokernelCompSequence.snakeInput a b`, is short exact when `a` is an epimorphism. -/
lemma kernelCokernelCompSequence_snakeInput_L₀_shortExact [Epi a] :
    (kernelCokernelCompSequence.snakeInput a b).L₀.ShortExact := by
  refine ShortComplex.ShortExact.mk' (kernelCokernelCompSequence.snakeInput a b).L₀_exact ?_ ?_
  · exact (inferInstance : Mono (kernel.map a (a ≫ b) (𝟙 _) b (by simp)))
  · exact ((kernelCokernelCompSequence_exact a b).exact 1).epi_f
      ((isZero_cokernel_of_epi a).eq_of_tgt _ _)

/-- The sequence `kernel (a ≫ b) ⟶ kernel b ⟶ cokernel a`, whose second map is
`kernel.ι b ≫ cokernel.π a`, is short exact when `a` is a monomorphism and `a ≫ b` is an
epimorphism. Up to the sign of its second map, it is the middle of Mathlib's
`kernelCokernelCompSequence a b`, whose two outer terms `kernel a` and `cokernel (a ≫ b)` then
vanish. -/
lemma kernelCokernelCompSequence_shortExact_of_mono_of_epi [Mono a] [Epi (a ≫ b)] :
    (ShortComplex.mk (kernel.map (a ≫ b) b a (𝟙 _) (by simp)) (kernel.ι b ≫ cokernel.π a)
      (by simp)).ShortExact := by
  have hE := kernelCokernelCompSequence_exact a b
  -- The middle of Mathlib's sequence, whose second map is the connecting map
  -- `δ = -(kernel.ι b ≫ cokernel.π a)`.
  have hS : ((kernelCokernelCompSequence a b).sc hE.toIsComplex 1).ShortExact :=
    ShortComplex.ShortExact.mk' (hE.exact 1)
      ((hE.exact 0).mono_g ((isZero_kernel_of_mono a).eq_of_src _ _))
      ((hE.exact 2).epi_f ((isZero_cokernel_of_epi (a ≫ b)).eq_of_tgt _ _))
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := (kernelCokernelCompSequence a b).sc hE.toIsComplex 1) (Iso.refl _) (Iso.refl _)
    { hom := -𝟙 _, inv := -𝟙 _ } ?_ ?_) hS
  · simp
  · dsimp
    rw [kernelCokernelCompSequence.δ_fac]
    simp

variable {a b} in
/-- The short complex `S ⟶ T ⟶ kernel b` for subobjects `S = kernelSubobject a` and
`T = kernelSubobject (a ≫ b)`, the second map being induced by `a`. -/
private noncomputable abbrev ofLEKernelSubobjectShortComplex {S T : Subobject X}
    (hS : S = kernelSubobject a) (hT : T = kernelSubobject (a ≫ b)) (h : S ≤ T) :
    ShortComplex C :=
  ShortComplex.mk (Subobject.ofLE S T h)
    (kernel.lift b (T.arrow ≫ a)
      (by subst hT; rw [Category.assoc]; exact kernelSubobject_arrow_comp _)) (by
      subst hS hT
      rw [← cancel_mono (kernel.ι b)]
      simp)

variable {a b} in
private lemma ofLEKernelSubobjectShortComplex_shortExact [Epi a] {S T : Subobject X}
    (hS : S = kernelSubobject a) (hT : T = kernelSubobject (a ≫ b)) (h : S ≤ T) :
    (ofLEKernelSubobjectShortComplex hS hT h).ShortExact := by
  subst hS hT
  exact ShortComplex.shortExact_of_iso (S₁ := (kernelCokernelCompSequence.snakeInput a b).L₀)
    (ShortComplex.isoMk (kernelSubobjectIso a).symm (kernelSubobjectIso (a ≫ b)).symm (Iso.refl _)
      (by simp [← cancel_mono (kernelSubobject (a ≫ b)).arrow,
        kernelCokernelCompSequence.snakeInput])
      (by simp [← cancel_mono (kernel.ι b), kernelCokernelCompSequence.snakeInput]))
    (kernelCokernelCompSequence_snakeInput_L₀_shortExact a b)

/-- For an epimorphism `a`, the cokernel of the inclusion of the kernel of `a` into the kernel of
`a ≫ b` is the kernel of `b`, the isomorphism being induced by `a`
(`TauCeti.π_cokernelOfLEKernelSubobjectIso_hom_ι`). The two subobjects are given up to equality,
for flexibility. -/
noncomputable def cokernelOfLEKernelSubobjectIso [Epi a] {S T : Subobject X}
    (hS : S = kernelSubobject a) (hT : T = kernelSubobject (a ≫ b)) (h : S ≤ T) :
    cokernel (Subobject.ofLE S T h) ≅ kernel b :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (ofLEKernelSubobjectShortComplex_shortExact hS hT h).gIsCokernel

/-- The isomorphism `TauCeti.cokernelOfLEKernelSubobjectIso` is induced by `a`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEKernelSubobjectIso_hom_ι [Epi a] {S T : Subobject X}
    (hS : S = kernelSubobject a) (hT : T = kernelSubobject (a ≫ b)) (h : S ≤ T) :
    cokernel.π (Subobject.ofLE S T h) ≫ (cokernelOfLEKernelSubobjectIso a b hS hT h).hom ≫
      kernel.ι b = T.arrow ≫ a := by
  have := (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom
    (ofLEKernelSubobjectShortComplex_shortExact hS hT h).gIsCokernel WalkingParallelPair.one
  dsimp at this
  rw [cokernelOfLEKernelSubobjectIso, reassoc_of% this, kernel.lift_ι]

/-- For an epimorphism `a`, the cokernel of the inclusion of the kernel of `a` is the target of
`a`, the isomorphism being induced by `a` (`TauCeti.π_cokernelKernelSubobjectArrowIso_hom`). The
subobject is given up to equality, for flexibility. -/
noncomputable def cokernelKernelSubobjectArrowIso [Epi a] {S : Subobject X}
    (hS : S = kernelSubobject a) : cokernel S.arrow ≅ Y :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (Abelian.epiIsCokernelOfKernel _ (IsKernel.isoKernel _ _ (kernelIsKernel a)
      ((Subobject.isoOfEq _ _ hS).trans (kernelSubobjectIso a)) (by subst hS; simp)))

/-- The isomorphism `TauCeti.cokernelKernelSubobjectArrowIso` is induced by `a`. -/
@[reassoc (attr := simp)]
lemma π_cokernelKernelSubobjectArrowIso_hom [Epi a] {S : Subobject X}
    (hS : S = kernelSubobject a) :
    cokernel.π S.arrow ≫ (cokernelKernelSubobjectArrowIso a hS).hom = a :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one

/-- The morphism of short complexes from `Y ⟶ Z ⟶ cokernel b` to
`cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` given by the cokernel projections of `a` and
`a ≫ b` and the identity of `cokernel b`. -/
noncomputable def cokernelSequenceToCokernelCompSequence :
    ShortComplex.cokernelSequence b ⟶ cokernelCompSequence a b where
  τ₁ := cokernel.π a
  τ₂ := cokernel.π (a ≫ b)
  τ₃ := 𝟙 _
  comm₁₂ := cokernel.π_desc _ _ _
  comm₂₃ := (cokernel.π_desc _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
lemma cokernelSequenceToCokernelCompSequence_τ₁ :
    (cokernelSequenceToCokernelCompSequence a b).τ₁ = cokernel.π a := by
  rw [cokernelSequenceToCokernelCompSequence]

@[simp]
lemma cokernelSequenceToCokernelCompSequence_τ₂ :
    (cokernelSequenceToCokernelCompSequence a b).τ₂ = cokernel.π (a ≫ b) := by
  rw [cokernelSequenceToCokernelCompSequence]

@[simp]
lemma cokernelSequenceToCokernelCompSequence_τ₃ :
    (cokernelSequenceToCokernelCompSequence a b).τ₃ = 𝟙 _ := by
  rw [cokernelSequenceToCokernelCompSequence]

variable {a b} {X' Y' Z' : C} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} (u₁ : X ⟶ X') (u₂ : Y ⟶ Y')
  (u₃ : Z ⟶ Z') (w₁ : u₁ ≫ a' = a ≫ u₂) (w₂ : u₂ ≫ b' = b ≫ u₃)

/-- A commutative ladder `u₁, u₂, u₃` from the composable pair `(a, b)` to the composable pair
`(a', b')` induces a morphism of short complexes from
`cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` to `cokernel a' ⟶ cokernel (a' ≫ b') ⟶ cokernel b'`,
whose components are the maps of cokernels induced by the ladder. -/
noncomputable def cokernelCompSequenceMap :
    cokernelCompSequence a b ⟶ cokernelCompSequence a' b' where
  τ₁ := cokernel.map a a' u₁ u₂ w₁
  τ₂ := cokernel.map (a ≫ b) (a' ≫ b') u₁ u₃ (by rw [Category.assoc, ← w₂, reassoc_of% w₁])
  τ₃ := cokernel.map b b' u₂ u₃ w₂
  comm₁₂ := by
    ext
    simp [reassoc_of% w₂]
  comm₂₃ := by
    ext
    simp

@[simp]
lemma cokernelCompSequenceMap_τ₁ :
    (cokernelCompSequenceMap u₁ u₂ u₃ w₁ w₂).τ₁ = cokernel.map a a' u₁ u₂ w₁ := by
  rw [cokernelCompSequenceMap]

@[simp]
lemma cokernelCompSequenceMap_τ₂ :
    (cokernelCompSequenceMap u₁ u₂ u₃ w₁ w₂).τ₂ =
      cokernel.map (a ≫ b) (a' ≫ b') u₁ u₃ (by rw [Category.assoc, ← w₂, reassoc_of% w₁]) := by
  rw [cokernelCompSequenceMap]

@[simp]
lemma cokernelCompSequenceMap_τ₃ :
    (cokernelCompSequenceMap u₁ u₂ u₃ w₁ w₂).τ₃ = cokernel.map b b' u₂ u₃ w₂ := by
  rw [cokernelCompSequenceMap]

end Comp

end TauCeti

namespace CategoryTheory.ShortComplex

open Limits

/-- In a short exact sequence, the initial map is a split monomorphism exactly when the final
map is a split epimorphism. -/
theorem ShortExact.isSplitMono_f_iff_isSplitEpi_g {C : Type u} [Category.{v} C] [Preadditive C]
    [Balanced C] {S : ShortComplex C} (hS : S.ShortExact) :
    IsSplitMono S.f ↔ IsSplitEpi S.g := by
  constructor
  · intro hf
    exact (Splitting.ofExactOfRetraction S hS.exact
      (retraction S.f) (IsSplitMono.id S.f) hS.epi_g).isSplitEpi_g
  · intro hg
    exact (Splitting.ofExactOfSection S hS.exact
      (section_ S.g) (IsSplitEpi.id S.g) hS.mono_f).isSplitMono_f

end CategoryTheory.ShortComplex

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category with split epimorphisms, every monomorphism splits. -/
theorem splitMonoCategory_of_splitEpiCategory [SplitEpiCategory C] : SplitMonoCategory C where
  isSplitMono_of_mono f _ :=
    (CategoryTheory.ShortComplex.ShortExact.isSplitMono_f_iff_isSplitEpi_g
      (cokernelSequence_shortExact f)).2
      (CategoryTheory.isSplitEpi_of_epi (cokernel.π f))

end TauCeti

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an exact sequence whose final map is an epimorphism, the final map induces an isomorphism
from the cokernel of the initial map. -/
lemma Exact.isIso_cokernelDesc {S : ShortComplex C} (hS : S.Exact) [Epi S.g] :
    IsIso (cokernel.desc S.f S.g S.zero) := by
  have := hS.mono_cokernelDesc
  have : Epi (cokernel.desc S.f S.g S.zero) := epi_of_epi_fac (cokernel.π_desc S.f S.g S.zero)
  exact isIso_of_mono_of_epi _

/-- An exact five-term sequence induces a short exact sequence from the cokernel of its
first map to the kernel of its last map, through its middle object. -/
lemma Exact.shortExact_cokernelDesc_kernelLift {D : Type u} [Category.{v} D] [Preadditive D]
    {S : ShortComplex D} (hS : S.Exact) {A E : D} {a : A ⟶ S.X₁} {e : S.X₃ ⟶ E}
    [HasCokernel a] [HasKernel e] (wa : a ≫ S.f = 0) (we : S.g ≫ e = 0)
    (ha : (ShortComplex.mk a S.f wa).Exact) (he : (ShortComplex.mk S.g e we).Exact) :
    (ShortComplex.mk (cokernel.desc a S.f wa) (kernel.lift e S.g we)
      (by ext; simp)).ShortExact := by
  let := ha.hasHomology
  let := he.hasHomology
  have h₁ : cokernel.desc a S.f wa ≫ S.g = 0 := by
    rw [← cancel_epi (cokernel.π a)]
    simp
  refine ShortExact.mk' ?_ ha.mono_cokernelDesc he.epi_kernelLift
  apply (exact_mk_comp_mono_iff _ _ (kernel.ι e) (by simpa using h₁) _).1
  simp only [kernel.lift_ι]
  apply (exact_mk_epi_comp_iff (cokernel.π a) _ _ (by simp) h₁).1
  simpa only [cokernel.π_desc] using hS

omit [Abelian C] in
/-- A componentwise direct sum of short exact sequences in a balanced preadditive category is
short exact. -/
lemma ShortExact.biprod [Preadditive C] [Balanced C] [HasBinaryBiproducts C]
    {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) : (S.biprod T).ShortExact := by
  -- The homology of the exact sequence `S` is a zero object.
  obtain ⟨_, hz⟩ := hS.exact.condition
  have := hz.hasZeroObject
  have h := (TauCeti.IsKernelCokernelPair.of_shortExact hS).biprod
    (TauCeti.IsKernelCokernelPair.of_shortExact hT)
  have := h.hasHomology
  exact h.shortExact

omit [Abelian C] in
/-- Adding an object `U` to the first two terms of a short exact sequence `0 → X₁ → X₂ → X₃ → 0`
gives the short exact sequence `0 → X₁ ⊞ U → X₂ ⊞ U → X₃ → 0`: it is the direct sum with the
split sequence `0 → U → U → 0 → 0`. -/
lemma ShortExact.biprod_map_id [Preadditive C] [Balanced C] [HasBinaryBiproducts C]
    {S : ShortComplex C} (hS : S.ShortExact) (U : C) :
    (ShortComplex.mk (biprod.map S.f (𝟙 U)) (biprod.fst ≫ S.g) (by ext <;> simp)).ShortExact := by
  -- The homology `h.left.H` of the exact sequence `S` is a zero object.
  obtain ⟨h, hz⟩ := hS.exact.condition
  have := hz.hasZeroObject
  have hB : (ShortComplex.mk (biprod.map S.f (𝟙 U)) (biprod.map S.g (0 : U ⟶ h.left.H))
      (by ext <;> simp)).ShortExact := hS.biprod (Splitting.ofIsIsoOfIsZero
    (ShortComplex.mk (𝟙 U) (0 : U ⟶ h.left.H) (by simp)) inferInstance hz).shortExact
  refine shortExact_of_iso ?_ hB
  exact isoMk (Iso.refl _) (Iso.refl _) (isoBiprodZero hz).symm (by simp) (by simp)

/-- Exactness of a short complex of functors is checked objectwise. -/
lemma exact_of_forall_evaluation {J : Type*} [Category* J] (S : ShortComplex (J ⥤ C))
    (h : ∀ j, (S.map ((evaluation J C).obj j)).Exact) : S.Exact := by
  rw [exact_iff_isZero_homology]
  exact Functor.isZero _ fun j ↦ ((exact_iff_isZero_homology _).1 (h j)).of_iso
    (S.mapHomologyIso ((evaluation J C).obj j)).symm

/-- **Short exactness of functors is checked objectwise.** A short complex of functors with values
in an abelian category is short exact if it becomes short exact after evaluation at every object.
-/
lemma shortExact_of_forall_evaluation {J : Type*} [Category* J] (S : ShortComplex (J ⥤ C))
    (h : ∀ j, (S.map ((evaluation J C).obj j)).ShortExact) : S.ShortExact := by
  have (j : J) : Mono (S.f.app j) := (h j).mono_f
  have (j : J) : Epi (S.g.app j) := (h j).epi_g
  have : Mono S.f := NatTrans.mono_of_mono_app S.f
  have : Epi S.g := NatTrans.epi_of_epi_app S.g
  exact ShortExact.mk' (exact_of_forall_evaluation S fun j ↦ (h j).exact)
    inferInstance inferInstance

/-- **Short exactness of functors is objectwise.** A short complex of functors with values in an
abelian category is short exact if and only if it is short exact after evaluation at every
object. -/
lemma shortExact_iff_forall_evaluation {J : Type*} [Category* J] (S : ShortComplex (J ⥤ C)) :
    S.ShortExact ↔ ∀ j, (S.map ((evaluation J C).obj j)).ShortExact :=
  ⟨fun h _ ↦ h.map_of_exact _, shortExact_of_forall_evaluation S⟩

/-- If `X₁ ⟶ X₂ ⟶ X₃` is exact and `X₁ ⟶ X₂` is a monomorphism, then
`0 ⟶ X₁ ⟶ X₂ ⟶ image (X₂ ⟶ X₃) ⟶ 0` is short exact. -/
lemma Exact.shortExact_factorThruImage {S : ShortComplex C} (hS : S.Exact) [Mono S.f] :
    (ShortComplex.mk S.f (factorThruImage S.g) (comp_factorThruImage_eq_zero S.zero)).ShortExact
    where
  exact := exact_of_g_is_cokernel _ hS.isColimitImage

/-- For a morphism `g : X ⟶ Y`, the sequence `0 ⟶ image g ⟶ Y ⟶ cokernel g ⟶ 0` is short
exact. -/
lemma shortExact_image_ι_cokernel_π {X Y : C} (g : X ⟶ Y) :
    (ShortComplex.mk (image.ι g) (cokernel.π g)
      (image_ι_comp_eq_zero (cokernel.condition g))).ShortExact where
  exact := exact_of_f_is_kernel _ (exact_cokernel g).isLimitImage'

/-- **The cokernel of a morphism into a short exact sequence.** Let `v : L₁ ⟶ L₂` be a morphism
from an exact sequence `L₁` whose second map is an epimorphism to a short exact sequence `L₂`, and
suppose that the third component of `v` is a monomorphism. Then the cokernel `L₃` of `v`, computed
componentwise, is short exact. This is the snake lemma in the case where the kernel of the third
component, and hence the connecting morphism, vanishes. -/
lemma ShortExact.of_isColimit_cokernelCofork {L₁ L₂ L₃ : ShortComplex C} (h₂ : L₂.ShortExact)
    (h₁ : L₁.Exact) [Epi L₁.g] (v : L₁ ⟶ L₂) [Mono v.τ₃] (π : L₂ ⟶ L₃) (w : v ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) : L₃.ShortExact := by
  have := h₂.epi_g
  let S : SnakeInput C :=
    { L₀ := kernel v
      L₁ := L₁
      L₂ := L₂
      L₃ := L₃
      v₀₁ := kernel.ι v
      v₁₂ := v
      v₂₃ := π
      h₀ := kernelIsKernel v
      h₃ := hπ
      L₁_exact := h₁
      epi_L₁_g := inferInstance
      L₂_exact := h₂.exact
      mono_L₂_f := h₂.mono_f }
  have hδ : S.δ = 0 := (KernelFork.IsLimit.isZero_of_mono S.h₀τ₃).eq_of_src _ _
  exact ShortExact.mk' S.L₃_exact (S.L₂'_exact.mono_g hδ) S.epi_L₃_g

/-- **The kernel of a morphism from a short exact sequence.** Let `v : L₁ ⟶ L₂` be a morphism from a
short exact sequence `L₁` to an exact sequence `L₂` whose first map is a monomorphism, and suppose
that the first component of `v` is an epimorphism. Then the kernel `L₀` of `v`, computed
componentwise, is short exact. This is the snake lemma in the case where the cokernel of the first
component, and hence the connecting morphism, vanishes. -/
lemma ShortExact.of_isLimit_kernelFork {L₀ L₁ L₂ : ShortComplex C} (h₁ : L₁.ShortExact)
    (h₂ : L₂.Exact) [Mono L₂.f] (v : L₁ ⟶ L₂) [Epi v.τ₁] (i : L₀ ⟶ L₁) (w : i ≫ v = 0)
    (hi : IsLimit (KernelFork.ofι i w)) : L₀.ShortExact := by
  have := h₁.mono_f
  let S : SnakeInput C :=
    { L₀ := L₀
      L₁ := L₁
      L₂ := L₂
      L₃ := cokernel v
      v₀₁ := i
      v₁₂ := v
      v₂₃ := cokernel.π v
      h₀ := hi
      h₃ := cokernelIsCokernel v
      L₁_exact := h₁.exact
      epi_L₁_g := h₁.epi_g
      L₂_exact := h₂
      mono_L₂_f := inferInstance }
  have hδ : S.δ = 0 := (CokernelCofork.IsColimit.isZero_of_epi S.h₃τ₁).eq_of_tgt _ _
  exact ShortExact.mk' S.L₀_exact S.mono_L₀_f (S.L₁'_exact.epi_f hδ)

/-- An exact sequence `A₁ ⟶ X₂ ⟶ A₂` stays exact after precomposing its first map with an
epimorphism `X₁ ⟶ A₁` and postcomposing its second map with a monomorphism `A₂ ⟶ X₃`. -/
lemma exact_of_eq_epi_comp_of_eq_comp_mono {X₁ A₁ X₂ A₂ X₃ : C} {f : X₁ ⟶ X₂}
    {g : X₂ ⟶ X₃} (zero : f ≫ g = 0) (e : X₁ ⟶ A₁) (i : A₁ ⟶ X₂) (g' : X₂ ⟶ A₂)
    (m : A₂ ⟶ X₃) [Epi e] [Mono m] (hf : f = e ≫ i)
    (hg : g = g' ≫ m) (w : i ≫ g' = 0) (h : (ShortComplex.mk i g' w).Exact) :
    (ShortComplex.mk f g zero).Exact := by
  subst hf hg
  have h₁ : (ShortComplex.mk (e ≫ i) g' (by simp [w])).Exact :=
    (exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk (e ≫ i) g' (by simp [w])) (S₂ := ShortComplex.mk i g' w)
      { τ₁ := e, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }).2 h
  exact (exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk (e ≫ i) g' (by simp [w]))
    (S₂ := ShortComplex.mk (e ≫ i) (g' ≫ m) zero) { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := m }).1 h₁

/-- A left exact additive functor between abelian categories preserves a short exact sequence
as soon as the image of its final map is an epimorphism. -/
lemma ShortExact.map_of_epi {D : Type*} [Category* D] [Abelian D]
    {S : ShortComplex C} (hS : S.ShortExact) (F : C ⥤ D) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Epi (F.map S.g)] : (S.map F).ShortExact := by
  obtain ⟨h, hf⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).1
    inferInstance S hS
  exact { exact := h, mono_f := hf, epi_g := (inferInstance : Epi (F.map S.g)) }

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

open Limits

section CokernelComparison

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [PreservesFiniteLimits G] {S : ShortComplex C} (hS : S.ShortExact)

variable (S) in
/-- For a short complex `X ⟶ I ⟶ Q`, the morphism `coker (G X ⟶ G I) ⟶ G Q` induced by
`G I ⟶ G Q`. -/
noncomputable def cokernelMapFToMapX₃ : cokernel (G.map S.f) ⟶ G.obj S.X₃ :=
  cokernel.desc _ (G.map S.g) (by rw [← G.map_comp, S.zero, G.map_zero])

omit [PreservesFiniteLimits G] in
/-- `coker (G X ⟶ G I) ⟶ G Q` restricts to `G I ⟶ G Q` along the projection. -/
@[reassoc (attr := simp)]
lemma π_cokernelMapFToMapX₃ :
    cokernel.π (G.map S.f) ≫ G.cokernelMapFToMapX₃ S = G.map S.g :=
  cokernel.π_desc _ _ _

variable (S) in
omit [PreservesFiniteLimits G] in
/-- `coker (G X ⟶ G I) ⟶ G Q ⟶ coker (G I ⟶ G Q)` is zero. -/
@[reassoc (attr := simp)]
lemma cokernelMapFToMapX₃_comp_π :
    G.cokernelMapFToMapX₃ S ≫ cokernel.π (G.map S.g) = 0 := by
  rw [← cancel_epi (cokernel.π (G.map S.f)), π_cokernelMapFToMapX₃_assoc]
  simp

include hS in
/-- For a left exact functor `G` and a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0`, the sequence
`0 ⟶ coker (G X ⟶ G I) ⟶ G Q ⟶ coker (G I ⟶ G Q) ⟶ 0` is short exact. -/
lemma shortExact_cokernelMapFToMapX₃ :
    (ShortComplex.mk (G.cokernelMapFToMapX₃ S) (cokernel.π (G.map S.g))
      (G.cokernelMapFToMapX₃_comp_π S)).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := inferInstanceAs (Epi (cokernel.π _)) }
  · -- It has the same image as `G I ⟶ G Q`, through the epimorphism `G I ⟶ coker (G X ⟶ G I)`.
    let φ : ShortComplex.mk (G.map S.g) (cokernel.π (G.map S.g)) (cokernel.condition _) ⟶
        ShortComplex.mk (G.cokernelMapFToMapX₃ S) (cokernel.π (G.map S.g))
          (G.cokernelMapFToMapX₃_comp_π S) :=
      { τ₁ := cokernel.π (G.map S.f), τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
      (ShortComplex.cokernelSequence_exact _)
  · exact (hS.exact.map_of_mono_of_preservesKernel G hS.mono_f inferInstance).mono_cokernelDesc

end CokernelComparison

end CategoryTheory.Functor
