/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.Subobject.Lattice
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import TauCeti.CategoryTheory.MorphismProperty.Colimits

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import TauCeti.Algebra.Homology.ShortComplex.LeftHomology
import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# Stability of quasi-isomorphisms

Monomorphic quasi-isomorphisms of complexes in an abelian category are stable under
pushouts. If coproducts are exact, they are stable under coproducts, and if filtered colimits are
exact, they are also stable under transfinite composition. These closure properties allow cell
attachments by monomorphic quasi-isomorphisms in the construction of injective resolutions of
unbounded complexes.

Epimorphic quasi-isomorphisms are also stable under pullbacks, by the acyclicity of their
kernels and Mathlib's kernel comparison isomorphism. The epimorphism hypothesis is essential:
for the acyclic two-term cochain complex `D = (K --id--> K)` in degrees zero and one,
`0 → D` is a quasi-isomorphism. Its pullback along the inclusion of the degree-one
cycle complex `K[−1] → D` is `0 → K[−1]`, which is not a quasi-isomorphism for nonzero `K`.

The pushout assertion uses the acyclicity of the cokernel and the canonical
isomorphism between the cokernels of parallel arrows of a pushout square.

An arbitrary quasi-isomorphism pushed out along a monomorphism is a quasi-isomorphism
(`CategoryTheory.IsPushout.quasiIso_inl_of_mono_of_quasiIso`): the two parallel monomorphisms of
the square have isomorphic cokernels, and two out of three applies to the long exact homology
sequences of the cokernel sequences. Dually, an arbitrary quasi-isomorphism pulled back along an
epimorphism is a quasi-isomorphism (`CategoryTheory.IsPullback.quasiIso_snd_of_epi_of_quasiIso`).
These are the left and right properness of model structures on complexes whose cofibrations are
monomorphisms and whose fibrations are epimorphisms.

The colimit assertion uses preservation of homology by exact colimits; it applies
to quasi-isomorphisms without a monomorphism hypothesis. The filtered-colimit
instances combine with Mathlib's generic transfinite-composition instance, so no
separate transfinite induction is needed here. In a Grothendieck abelian category, the
supremum of a directed family of subcomplexes is their colimit, so it is included by a
quasi-isomorphism when they all are (`HomologicalComplex.quasiIso_iSup_arrow`). A commutative
square of quasi-isomorphisms between two monomorphisms induces a quasi-isomorphism of their
cokernels (`HomologicalComplex.quasiIso_cokernel_map`), by the five lemma on the long exact
homology sequences of the cokernel sequences.

A map of nonnegative cochain complexes that induces isomorphisms in degree-zero cohomology
before and after an additive functor transports the property that the functor preserves the
kernel of the differential from degree zero to degree one
(`CochainComplex.isIso_kernelComparison_d_zero_one_of_quasiIsoAt_zero`); the two comparison maps
are isomorphic as arrows (`CategoryTheory.Functor.kernelComparisonArrowIsoOfQuasiIsoAtZero`).

## References

* J. Lurie, *Higher Algebra*, §1.3.5, Proposition 1.3.5.3.

The proofs use Mathlib's cokernel comparison for pushouts and transfinite-composition
API, and Tau Ceti's homology-sequence and exact-colimit comparisons.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w w' u v

/-- Naturally isomorphic functors to complexes send a morphism to quasi-isomorphisms
simultaneously. -/
theorem CategoryTheory.NatIso.quasiIso_map_iff {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms D] {ι : Type*} {c : ComplexShape ι} {F G : C ⥤ HomologicalComplex D c}
    (e : F ≅ G) {K L : C} [∀ i, (F.obj K).HasHomology i] [∀ i, (F.obj L).HasHomology i]
    [∀ i, (G.obj K).HasHomology i] [∀ i, (G.obj L).HasHomology i]
    (φ : K ⟶ L) : QuasiIso (F.map φ) ↔ QuasiIso (G.map φ) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk' _ _ (e.app K) (e.app L) (e.hom.naturality φ).symm)

namespace CategoryTheory.IsPushout

variable {C I : Type*} [Category* C] [Abelian C] {c : ComplexShape I}
  {A B D E : HomologicalComplex C c} {f : A ⟶ B} {g : A ⟶ D}
  {i : B ⟶ E} {j : D ⟶ E}

/-- Pushing out a monomorphic quasi-isomorphism gives a quasi-isomorphism. -/
lemma quasiIso_inr_of_mono_of_quasiIso (sq : IsPushout f g i j) [Mono f] [QuasiIso f] :
    QuasiIso j := by
  have : Mono j := Abelian.mono_inr_of_isColimit _ _ sq.isColimit
  have hIso : IsIso (cokernel.map f j g i sq.w.symm) := isIso_cokernel_map_of_isPushout sq
  let e := asIso (cokernel.map f j g i sq.w.symm)
  have h := (TauCeti.cokernelSequence_shortExact f).quasiIso_f_iff.mp ‹QuasiIso f›
  apply (TauCeti.cokernelSequence_shortExact j).quasiIso_f_iff.mpr
  intro n
  exact (h n).of_iso e

/-- Pushing out a quasi-isomorphism along a monomorphism gives a quasi-isomorphism: in a pushout
square `IsPushout f g i j` with `f` a monomorphism and `g` a quasi-isomorphism, the map `i`
parallel to `g` is a quasi-isomorphism. -/
lemma quasiIso_inl_of_mono_of_quasiIso (sq : IsPushout f g i j) [Mono f] [QuasiIso g] :
    QuasiIso i := by
  have : Mono j := Abelian.mono_inr_of_isColimit _ _ sq.isColimit
  have : IsIso (cokernel.map f j g i sq.w.symm) := isIso_cokernel_map_of_isPushout sq
  -- Synthesized here: instance search does not see through the projection `τ₃` below.
  have h₃ : QuasiIso (cokernel.map f j g i sq.w.symm) := inferInstance
  -- `i` is the middle map of a morphism between the cokernel sequences of `f` and `j`, whose
  -- left map is `g` and whose right map is an isomorphism.
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂
    (S₁ := ShortComplex.cokernelSequence f) (S₂ := ShortComplex.cokernelSequence j)
    { τ₁ := g
      τ₂ := i
      τ₃ := cokernel.map f j g i sq.w.symm
      comm₁₂ := sq.w.symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
    (TauCeti.cokernelSequence_shortExact f) (TauCeti.cokernelSequence_shortExact j) ‹_› h₃

end CategoryTheory.IsPushout

namespace CategoryTheory.IsPullback

variable {C I : Type*} [Category* C] [Abelian C] {c : ComplexShape I}
  {A B D E : HomologicalComplex C c} {t : A ⟶ B} {l : A ⟶ D}
  {r : B ⟶ E} {b : D ⟶ E}

/-- Pulling back an epimorphic quasi-isomorphism gives a quasi-isomorphism. -/
lemma quasiIso_fst_of_epi_of_quasiIso (sq : IsPullback t l r b) [Epi b] [QuasiIso b] :
    QuasiIso t := by
  have : Epi t := Abelian.epi_fst_of_isLimit _ _ sq.isLimit
  have hIso : IsIso (kernel.map t b l r sq.w) := isIso_kernel_map_of_isPullback sq
  let e := asIso (kernel.map t b l r sq.w)
  have h := (TauCeti.kernelSequence_shortExact b).quasiIso_g_iff.mp ‹QuasiIso b›
  apply (TauCeti.kernelSequence_shortExact t).quasiIso_g_iff.mpr
  intro n
  exact (h n).of_iso e.symm

/-- Pulling back a quasi-isomorphism along an epimorphism gives a quasi-isomorphism: in a pullback
square `IsPullback t l r b` with `b` an epimorphism and `r` a quasi-isomorphism, the map `l`
parallel to `r` is a quasi-isomorphism. -/
lemma quasiIso_snd_of_epi_of_quasiIso (sq : IsPullback t l r b) [Epi b] [QuasiIso r] :
    QuasiIso l := by
  have : Epi t := Abelian.epi_fst_of_isLimit _ _ sq.isLimit
  have : IsIso (kernel.map t b l r sq.w) := isIso_kernel_map_of_isPullback sq
  -- Synthesized here: instance search does not see through the projection `τ₁` below.
  have h₁ : QuasiIso (kernel.map t b l r sq.w) := inferInstance
  -- `l` is the middle map of a morphism between the kernel sequences of `t` and `b`, whose left
  -- map is an isomorphism and whose right map is `r`.
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂
    (S₁ := ShortComplex.kernelSequence t) (S₂ := ShortComplex.kernelSequence b)
    { τ₁ := kernel.map t b l r sq.w
      τ₂ := l
      τ₃ := r
      comm₁₂ := kernel.lift_ι _ _ _
      comm₂₃ := sq.w.symm }
    (TauCeti.kernelSequence_shortExact t) (TauCeti.kernelSequence_shortExact b) h₁ ‹_›

end CategoryTheory.IsPullback

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {I : Type*} (c : ComplexShape I)

variable {c} in
/-- Quasi-isomorphisms between the sources and targets of epimorphisms induce a
quasi-isomorphism between their kernels. -/
lemma quasiIso_kernel_map {K₁ L₁ K₂ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂) [Epi f₁] [Epi f₂] (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (w : f₁ ≫ b = a ≫ f₂) [QuasiIso a] [QuasiIso b] :
    QuasiIso (kernel.map f₁ f₂ a b w) :=
  HomologySequence.quasiIso_τ₁
    (S₁ := ShortComplex.kernelSequence f₁) (S₂ := ShortComplex.kernelSequence f₂)
    { τ₁ := kernel.map f₁ f₂ a b w
      τ₂ := a
      τ₃ := b
      comm₁₂ := kernel.lift_ι _ _ _
      comm₂₃ := w.symm }
    (TauCeti.kernelSequence_shortExact f₁) (TauCeti.kernelSequence_shortExact f₂) ‹_› ‹_›

variable {c} in
/-- **Quasi-isomorphisms of subcomplexes and ambient complexes induce a quasi-isomorphism of the
quotients.** Given monomorphisms of complexes `f₁ : K₁ ⟶ L₁` and `f₂ : K₂ ⟶ L₂` and a commutative
square of quasi-isomorphisms `a : K₁ ⟶ K₂`, `b : L₁ ⟶ L₂`, the induced map of cokernels is a
quasi-isomorphism. -/
lemma quasiIso_cokernel_map {K₁ L₁ K₂ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂) [Mono f₁] [Mono f₂] (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (w : f₁ ≫ b = a ≫ f₂)
    [QuasiIso a] [QuasiIso b] :
    QuasiIso (cokernel.map f₁ f₂ a b w.symm) :=
  HomologySequence.quasiIso_τ₃
    (S₁ := ShortComplex.cokernelSequence f₁) (S₂ := ShortComplex.cokernelSequence f₂)
    { τ₁ := a
      τ₂ := b
      τ₃ := cokernel.map f₁ f₂ a b w.symm
      comm₁₂ := w.symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
    (TauCeti.cokernelSequence_shortExact f₁) (TauCeti.cokernelSequence_shortExact f₂) ‹_› ‹_›

/-- Monomorphic quasi-isomorphisms are stable under pushout, without any exactness
assumption on infinite colimits. -/
instance : (MorphismProperty.monomorphisms (HomologicalComplex C c) ⊓
    quasiIso C c).IsStableUnderCobaseChange where
  of_isPushout sq hf := by
    have : Mono _ := hf.1
    have : QuasiIso _ := hf.2
    exact ⟨Abelian.mono_inr_of_isColimit _ _ sq.flip.isColimit,
      sq.flip.quasiIso_inr_of_mono_of_quasiIso⟩

/-- Epimorphic quasi-isomorphisms are stable under pullback in an abelian category. -/
instance : (MorphismProperty.epimorphisms (HomologicalComplex C c) ⊓
    quasiIso C c).IsStableUnderBaseChange where
  of_isPullback sq hb := by
    have : Epi _ := hb.1
    have : QuasiIso _ := hb.2
    exact ⟨Abelian.epi_fst_of_isLimit _ _ sq.flip.isLimit,
      sq.flip.quasiIso_fst_of_epi_of_quasiIso⟩

/-- Quasi-isomorphisms are stable under colimits of any shape for which colimits
in the coefficient category exist and are exact. -/
instance {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] :
    (quasiIso C c).IsStableUnderColimitsOfShape J where
  condition F G s t hs ht f hf φ hφ := by
    rw [mem_quasiIso_iff, _root_.quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h := MorphismProperty.IsStableUnderColimitsOfShape.condition
      (W := (MorphismProperty.isomorphisms C).inverseImage (homologyFunctor C c n))
      F G s t hs ht f
    simp only [MorphismProperty.inverseImage_iff, homologyFunctor_map] at h
    exact h (fun j ↦ by
      have : QuasiIso (f.app j) := hf j
      exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance) φ hφ

/-- Under AB4, quasi-isomorphisms are stable under coproducts. -/
instance [HasCoproducts.{w} C] [AB4OfSize.{w} C] :
    MorphismProperty.IsStableUnderCoproducts.{w} (quasiIso C c) where

/-- Under AB5, quasi-isomorphisms are stable under filtered colimits. -/
instance [HasFilteredColimitsOfSize.{w', w} C] [AB5OfSize.{w', w} C] :
    MorphismProperty.IsStableUnderFilteredColimits.{w', w} (quasiIso C c) where
  isStableUnderColimitsOfShape J _ _ := by infer_instance

variable {c} in
attribute [local instance] IsFiltered.isConnected in
/-- In a Grothendieck abelian category, the supremum of a directed family of subcomplexes of `M`
whose inclusions into `M` are quasi-isomorphisms is again included in `M` by a
quasi-isomorphism. -/
lemma quasiIso_iSup_arrow [IsGrothendieckAbelian.{w} C] [c.HasNoLoop] [Small.{w} I]
    {M : HomologicalComplex C c} {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (A : ι → Subobject M) (hA : Monotone A)
    (h : ∀ i, QuasiIso (A i).arrow) : QuasiIso (⨆ i, A i).arrow := by
  let F : ι ⥤ MonoOver M := hA.functor ⋙ Subobject.representative
  have hF (i : ι) : (⨆ i, A i).Factors (F.obj i).arrow :=
    Subobject.factors_of_le _ (le_iSup A i) (by simpa [F] using (A i).factors_self)
  let s : Cocone (F ⋙ MonoOver.forget M) :=
    { pt := Over.mk (⨆ i, A i).arrow
      ι :=
        { app i := Over.homMk (Subobject.factorThru _ _ (hF i)) (by simp)
          naturality _ _ g := by
            ext : 1
            rw [← cancel_mono (⨆ i, A i).arrow]
            simp } }
  have : Mono s.pt.hom := by
    dsimp only [s, Over.mk_hom]
    infer_instance
  have hs := IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup F s
    ((Subobject.mk_arrow _).trans (iSup_congr fun i ↦ (Subobject.mk_arrow (A i)).symm))
  let f : F ⋙ MonoOver.forget M ⋙ Over.forget M ⟶ (Functor.const ι).obj M :=
    { app i := (F.obj i).arrow
      naturality _ _ g := by simp }
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition (W := quasiIso C c)
    _ _ _ _ hs (isColimitConstCocone ι M) f (fun i ↦ by simpa [f, F] using h i) (⨆ i, A i).arrow
    fun _ ↦ by simp [s, f]

end HomologicalComplex

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
  {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIsoAt f 0]
  [QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map f) 0] [K.IsStrictlyGE 0] [L.IsStrictlyGE 0]

/-- A chain map of nonnegative cochain complexes inducing isomorphisms in degree-zero cohomology
before and after applying an additive functor `F` identifies, as arrows, the comparison maps of
`F` on the kernels of the differentials from degree zero to degree one. So `F` preserves one of
these kernels, or preserves it up to an epimorphism, exactly when it does so for the other. -/
noncomputable def kernelComparisonArrowIsoOfQuasiIsoAtZero :
    Arrow.mk (kernelComparison (K.d 0 1) F) ≅ Arrow.mk (kernelComparison (L.d 0 1) F) := by
  have hK : K.d (-1) 0 = 0 := (K.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  have hL : L.d (-1) 0 = 0 := (L.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  let Fₗ := F.mapHomologicalComplex (.up ℤ)
  have hFK : (Fₗ.obj K).d (-1) 0 = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d, hK, F.map_zero]
  have hFL : (Fₗ.obj L).d (-1) 0 = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d, hL, F.map_zero]
  have := (quasiIsoAt_iff' f (-1) 0 1 (by simp) (by simp)).1 inferInstance
  have := (quasiIsoAt_iff' (Fₗ.map f) (-1) 0 1 (by simp) (by simp)).1 inferInstance
  -- In degrees `-1, 0, 1` the short complexes have zero first differential, so the
  -- quasi-isomorphisms are isomorphisms on the kernels of the differentials out of degree zero.
  have : IsIso (kernel.map (K.d 0 1) (L.d 0 1) (f.f 0) (f.f 1) (f.comm 0 1).symm) :=
    ShortComplex.isIso_kernel_map_of_quasiIso_of_f_eq_zero
      ((HomologicalComplex.shortComplexFunctor' C (.up ℤ) (-1) 0 1).map f) hK hL
  have : IsIso (kernel.map (F.map (K.d 0 1)) (F.map (L.d 0 1)) (F.map (f.f 0)) (F.map (f.f 1))
      (by rw [← F.map_comp, (f.comm 0 1).symm, F.map_comp])) :=
    ShortComplex.isIso_kernel_map_of_quasiIso_of_f_eq_zero
      ((HomologicalComplex.shortComplexFunctor' D (.up ℤ) (-1) 0 1).map (Fₗ.map f)) hFK hFL
  exact kernelComparisonArrowIso F (K.d 0 1) (L.d 0 1) (f.f 0) (f.f 1) (f.comm 0 1).symm

@[simp]
lemma kernelComparisonArrowIsoOfQuasiIsoAtZero_hom_left :
    (F.kernelComparisonArrowIsoOfQuasiIsoAtZero f).hom.left =
      F.map (kernel.map (K.d 0 1) (L.d 0 1) (f.f 0) (f.f 1) (f.comm 0 1).symm) := by
  simp [kernelComparisonArrowIsoOfQuasiIsoAtZero]

@[simp]
lemma kernelComparisonArrowIsoOfQuasiIsoAtZero_hom_right :
    (F.kernelComparisonArrowIsoOfQuasiIsoAtZero f).hom.right =
      kernel.map (F.map (K.d 0 1)) (F.map (L.d 0 1)) (F.map (f.f 0)) (F.map (f.f 1))
        ((F.map_comp _ _).symm.trans ((congrArg F.map (f.comm 0 1).symm).trans
          (F.map_comp _ _))) := by
  simp [kernelComparisonArrowIsoOfQuasiIsoAtZero]

end CategoryTheory.Functor

namespace CochainComplex

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
  {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIsoAt f 0]
  [QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map f) 0] [K.IsStrictlyGE 0] [L.IsStrictlyGE 0]

include f in
/-- A chain map inducing isomorphisms in degree-zero cohomology before and after applying an
additive functor transports preservation of the kernel of the differential from degree zero to
degree one between nonnegative cochain complexes. -/
lemma isIso_kernelComparison_d_zero_one_of_quasiIsoAt_zero
    [IsIso (kernelComparison (K.d 0 1) F)] : IsIso (kernelComparison (L.d 0 1) F) :=
  ((MorphismProperty.isomorphisms D).arrow_mk_iso_iff
    (F.kernelComparisonArrowIsoOfQuasiIsoAtZero f)).1 ‹_›

end CochainComplex
