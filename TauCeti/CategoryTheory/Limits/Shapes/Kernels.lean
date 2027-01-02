/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.WeakLimits.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Tactic.Abel

/-!
# Colimits commute with cokernels

Let `α : F ⟶ G` and `π : G ⟶ H` be natural transformations of diagrams `J ⥤ D` such that each
component `π j` is a cokernel of `α j`.  If `F` and `G` have colimit cocones, then a cocone on `H`
whose apex is the cokernel of the map induced by `α` on the colimits is itself a colimit cocone
(`TauCeti.isColimitOfIsColimitCokernelCofork`).  No existence of colimits or cokernels in `D` is
assumed: all the relevant cocones and coforks are given.  This is the special case of
`TauCeti.isColimitOfIsColimitCofork` for coequalizers with the zero morphism.

This is how a quotient construction, such as relative chains as the quotient of the chains of a
space by those of a subspace, inherits a colimit description from the two objects it is formed
from.

Applying `Hom(W, -)` to a kernel or `Hom(-, W)` to a cokernel gives an exact pair of functions.

A functor preserves the kernel of `g` as soon as it preserves the kernel of `f` and a commutative
square from `f` to `g` induces isomorphisms on kernels before and after applying the functor
(`CategoryTheory.Limits.isIso_kernelComparison_of_isIso_kernel_map`); the two kernel comparison
maps are then isomorphic as arrows (`CategoryTheory.Limits.kernelComparisonArrowIso`).

In a preadditive category, a morphism of arrows that is a homotopy equivalence induces isomorphisms
of kernels and of cokernels (`CategoryTheory.Limits.kernel.mapIsoOfHomotopy`,
`CategoryTheory.Limits.cokernel.mapIsoOfHomotopy`).

The file also records that the square of a cokernel against a zero object is a pushout
(`CategoryTheory.IsPushout.of_isColimit_cokernelCofork`), and that so is the square comparing the
cokernels of `i` and of `i ≫ j` (`CategoryTheory.IsPushout.of_isColimit_cokernelCofork_comp`).
Dually, the square comparing the kernels of `p ≫ g` and of `g` is a pullback
(`CategoryTheory.IsPullback.of_isLimit_kernelFork_comp`).
A split epimorphism over a common target induces a pushout from a weak kernel to a kernel
(`CategoryTheory.IsPushout.of_isWeakLimit_kernelFork_of_isSplitEpi`).
-/

public section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace TauCeti

variable {J : Type u₁} [Category.{v₁} J] {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
  {F G H : J ⥤ D} {α : F ⟶ G} {π : G ⟶ H} {w : ∀ j, α.app j ≫ π.app j = 0}
  {cF : Cocone F} {cG : Cocone G} {cH : Cocone H} {f : cF.pt ⟶ cG.pt} {p : cG.pt ⟶ cH.pt}
  {wp : f ≫ p = 0}

/-- **Colimits commute with cokernels.**  Let `π j` be a cokernel of `α j` for every `j`, let `cF`
and `cG` be colimit cocones, and let `f` and `p` be maps of apexes compatible with `α` and `π`.
If `p` is a cokernel of `f`, then `cH` is a colimit cocone. -/
def isColimitOfIsColimitCokernelCofork (hπ : ∀ j, IsColimit (CokernelCofork.ofπ _ (w j)))
    (hF : IsColimit cF) (hG : IsColimit cG)
    (hf : ∀ j, cF.ι.app j ≫ f = α.app j ≫ cG.ι.app j)
    (hp : ∀ j, cG.ι.app j ≫ p = π.app j ≫ cH.ι.app j)
    (hcok : IsColimit (CokernelCofork.ofπ p wp)) : IsColimit cH :=
  isColimitOfIsColimitCofork (β := 0) (g := 0) hπ hF hG hf (fun _ ↦ by simp) hp hcok

end TauCeti

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Applying `Hom(W, -)` to a limiting kernel fork and its defining map gives an exact pair. -/
theorem IsLimit.exact_postcomp {Y Z : C} {g : Y ⟶ Z} {s : KernelFork g}
    (h : IsLimit s) (W : C) :
    Function.Exact (fun a : W ⟶ s.pt ↦ a ≫ s.ι) (fun b : W ⟶ Y ↦ b ≫ g) := by
  refine Function.Exact.of_comp_of_mem_range (funext fun a ↦ ?_) fun b hb ↦ ?_
  · simp [Category.assoc, s.condition]
  · obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' h b hb
    exact ⟨a, ha⟩

/-- Applying `Hom(-, W)` to a colimiting cokernel cofork and its defining map gives
an exact pair. -/
theorem IsColimit.exact_precomp {X Y : C} {f : X ⟶ Y} {s : CokernelCofork f}
    (h : IsColimit s) (W : C) :
    Function.Exact (fun a : s.pt ⟶ W ↦ s.π ≫ a) (fun b : Y ⟶ W ↦ f ≫ b) := by
  refine Function.Exact.of_comp_of_mem_range (funext fun a ↦ ?_) fun b hb ↦ ?_
  · simp [← Category.assoc, s.condition]
  · obtain ⟨a, ha⟩ := CokernelCofork.IsColimit.desc' h b hb
    exact ⟨a, ha⟩

section ArrowIso

variable {D : Type*} [Category* D] [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms]
  {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') [HasKernel f] [HasKernel (G.map f)] [HasKernel g]
  [HasKernel (G.map g)] (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)
  [IsIso (kernel.map f g p q hpq)]
  [IsIso (kernel.map (G.map f) (G.map g) (G.map p) (G.map q)
    ((G.map_comp f q).symm.trans ((congrArg G.map hpq).trans (G.map_comp p g))))]

/-- A commutative square from `f` to `g` whose induced maps on kernels, before and after applying
`G`, are isomorphisms identifies the kernel comparison maps of `f` and of `g` as arrows. So `G`
preserves the kernel of `f` up to an epimorphism, or a monomorphism, exactly when it does so for
`g`. -/
noncomputable def kernelComparisonArrowIso :
    Arrow.mk (kernelComparison f G) ≅ Arrow.mk (kernelComparison g G) :=
  Arrow.isoMk (G.mapIso (asIso (kernel.map f g p q hpq)))
    (asIso (kernel.map (G.map f) (G.map g) (G.map p) (G.map q) _))
    (kernelComparison_comp_kernel_map f G g p q hpq).symm

@[simp]
lemma kernelComparisonArrowIso_hom_left :
    (kernelComparisonArrowIso G f g p q hpq).hom.left = G.map (kernel.map f g p q hpq) := by
  simp [kernelComparisonArrowIso]

@[simp]
lemma kernelComparisonArrowIso_hom_right :
    (kernelComparisonArrowIso G f g p q hpq).hom.right =
      kernel.map (G.map f) (G.map g) (G.map p) (G.map q)
        ((G.map_comp f q).symm.trans ((congrArg G.map hpq).trans (G.map_comp p g))) := by
  simp [kernelComparisonArrowIso]

@[simp]
lemma kernelComparisonArrowIso_inv_left :
    (kernelComparisonArrowIso G f g p q hpq).inv.left = G.map (inv (kernel.map f g p q hpq)) := by
  simp [kernelComparisonArrowIso]

@[simp]
lemma kernelComparisonArrowIso_inv_right :
    (kernelComparisonArrowIso G f g p q hpq).inv.right =
      inv (kernel.map (G.map f) (G.map g) (G.map p) (G.map q)
        ((G.map_comp f q).symm.trans ((congrArg G.map hpq).trans (G.map_comp p g)))) := by
  simp [kernelComparisonArrowIso]

include p q hpq in
/-- Preservation of a kernel by a functor transfers along a commutative square whose induced maps
on kernels, before and after applying the functor, are isomorphisms. -/
theorem isIso_kernelComparison_of_isIso_kernel_map [IsIso (kernelComparison f G)] :
    IsIso (kernelComparison g G) :=
  ((MorphismProperty.isomorphisms D).arrow_mk_iso_iff
    (kernelComparisonArrowIso G f g p q hpq)).1 ‹_›

end ArrowIso

end CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
  {p : A ⟶ A'} {q : B ⟶ B'} {p' : A' ⟶ A} {q' : B' ⟶ B}

/-- A morphism `(p, q)` from an arrow `f` to an arrow `g` that has a morphism `(p', q')` back
such that `p ≫ p'` and `p' ≫ p` are homotopic to the identities induces an isomorphism of
kernels. -/
@[expose, simps]
noncomputable def kernel.mapIsoOfHomotopy [HasKernel f] [HasKernel g] (w : f ≫ q = p ≫ g)
    (w' : g ≫ q' = p' ≫ f) (h : B ⟶ A) (hh : f ≫ h = 𝟙 A - p ≫ p') (h' : B' ⟶ A')
    (hh' : g ≫ h' = 𝟙 A' - p' ≫ p) : kernel f ≅ kernel g where
  hom := kernel.map f g p q w
  inv := kernel.map g f p' q' w'
  hom_inv_id := by
    ext
    simp [show p ≫ p' = 𝟙 A - f ≫ h by rw [hh]; abel, Preadditive.comp_sub]
  inv_hom_id := by
    ext
    simp [show p' ≫ p = 𝟙 A' - g ≫ h' by rw [hh']; abel, Preadditive.comp_sub]

/-- A morphism `(p, q)` from an arrow `f` to an arrow `g` that has a morphism `(p', q')` back
such that `q ≫ q'` and `q' ≫ q` are homotopic to the identities induces an isomorphism of
cokernels. -/
@[expose, simps]
noncomputable def cokernel.mapIsoOfHomotopy [HasCokernel f] [HasCokernel g] (w : p ≫ g = f ≫ q)
    (w' : p' ≫ f = g ≫ q') (h : B ⟶ A) (hh : h ≫ f = 𝟙 B - q ≫ q') (h' : B' ⟶ A')
    (hh' : h' ≫ g = 𝟙 B' - q' ≫ q) : cokernel f ≅ cokernel g where
  hom := cokernel.map f g p q w
  inv := cokernel.map g f p' q' w'
  hom_inv_id := by
    ext
    simp only [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, Category.comp_id]
    rw [← Category.assoc, show q ≫ q' = 𝟙 B - h ≫ f by rw [hh]; abel]
    simp [Preadditive.sub_comp]
  inv_hom_id := by
    ext
    simp only [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, Category.comp_id]
    rw [← Category.assoc, show q' ≫ q = 𝟙 B' - h' ≫ g by rw [hh']; abel]
    simp [Preadditive.sub_comp]

end CategoryTheory.Limits

namespace CategoryTheory.IsPushout

open Limits

/-- **The square of a cokernel against a zero object is a pushout**: if `g : X₂ ⟶ X₃` is a
cokernel of `f : X₁ ⟶ X₂` and `Y` is a zero object, the square with `X₁ ⟶ Y ⟶ X₃` is a pushout
square. -/
theorem of_isColimit_cokernelCofork {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X₁ X₂ X₃ Y : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0}
    (hg : IsColimit (CokernelCofork.ofπ g w)) (hY : IsZero Y) :
    IsPushout f (0 : X₁ ⟶ Y) g (0 : Y ⟶ X₃) :=
  of_isColimit' ⟨by simp [w]⟩ (PushoutCocone.IsColimit.mk _
    (fun s ↦ (CokernelCofork.IsColimit.desc' hg s.inl (by simpa using s.condition)).val)
    (fun _ ↦ (CokernelCofork.IsColimit.desc' hg _ _).property) (fun _ ↦ hY.eq_of_src _ _)
    (fun _ _ hm _ ↦ Cofork.IsColimit.hom_ext hg
      (hm.trans (CokernelCofork.IsColimit.desc' hg _ _).property.symm)))

/-- **The cokernel square of a composite.** If `p : Y ⟶ Z` is a cokernel of `i : X ⟶ Y` and
`c : W ⟶ Q` is a cokernel of `i ≫ j`, then the square formed by `j`, `p`, `c` and a map
`α : Z ⟶ Q` with `j ≫ c = p ≫ α` (necessarily the map induced between the cokernels) is a
pushout. -/
theorem of_isColimit_cokernelCofork_comp {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y Z W Q : C} {i : X ⟶ Y} {p : Y ⟶ Z} {hip : i ≫ p = 0}
    (hp : IsColimit (CokernelCofork.ofπ p hip)) {j : Y ⟶ W} {c : W ⟶ Q} {hc : (i ≫ j) ≫ c = 0}
    (hc' : IsColimit (CokernelCofork.ofπ c hc)) {α : Z ⟶ Q} (hα : j ≫ c = p ≫ α) :
    IsPushout j p c α := by
  have hdesc : ∀ s : PushoutCocone j p, (i ≫ j) ≫ s.inl = 0 := fun s ↦ by
    rw [Category.assoc, s.condition, ← Category.assoc, hip, zero_comp]
  let d : ∀ s : PushoutCocone j p, { l : Q ⟶ s.pt // c ≫ l = s.inl } := fun s ↦
    CokernelCofork.IsColimit.desc' hc' s.inl (hdesc s)
  refine of_isColimit' ⟨hα⟩ (PushoutCocone.IsColimit.mk _ (fun s ↦ (d s).val)
    (fun s ↦ (d s).property) (fun s ↦ ?_) (fun s m hm _ ↦ ?_))
  · refine Cofork.IsColimit.hom_ext hp ?_
    simp [← reassoc_of% hα, (d s).property, s.condition]
  · refine Cofork.IsColimit.hom_ext hc' ?_
    rw [CokernelCofork.π_ofπ, hm, (d s).property]

section

open Category

variable {C : Type*} [Category* C] [Preadditive C]

/-- Let `p : B ⟶ Y` be a split epimorphism over `D`, let `i` be a weak kernel of `B ⟶ D`,
and let `j` be a monomorphism killed by `Y ⟶ D`. Then any commutative square
`i ≫ p = a ≫ j` is a pushout. -/
theorem of_isWeakLimit_kernelFork_of_isSplitEpi
    {A B D X Y : C} {i : A ⟶ B} {g : B ⟶ D} {w : i ≫ g = 0}
    (hi : IsWeakLimit (KernelFork.ofι i w)) {j : X ⟶ Y} [Mono j] {q : Y ⟶ D}
    (hj : j ≫ q = 0) {p : B ⟶ Y} [IsSplitEpi p] (hp : p ≫ q = g)
    {a : A ⟶ X} (ha : i ≫ p = a ≫ j) : IsPushout i a p j := by
  have lift {Z : C} (u : Z ⟶ B) (hu : u ≫ g = 0) : ∃ t : Z ⟶ A, t ≫ i = u :=
    ⟨hi.lift (KernelFork.ofι u hu), hi.fac (KernelFork.ofι u hu) WalkingParallelPair.zero⟩
  obtain ⟨k, hk⟩ := lift (p ≫ section_ p - 𝟙 B)
    (by rw [← hp, Preadditive.sub_comp]; simp)
  have hka : k ≫ a = 0 := by
    rw [← cancel_mono j, assoc, ← ha, ← assoc, hk, Preadditive.sub_comp]
    simp
  obtain ⟨l, hl⟩ := lift (j ≫ section_ p) (by rw [← hp]; simp [hj])
  have hla : l ≫ a = 𝟙 X := by
    rw [← cancel_mono j, assoc, ← ha, ← assoc, hl]
    simp
  refine IsPushout.of_isColimit' ⟨ha⟩ (PushoutCocone.IsColimit.mk ha
    (fun s ↦ section_ p ≫ s.inl) ?_ ?_ ?_)
  · intro s
    suffices h : (p ≫ section_ p - 𝟙 B) ≫ s.inl = 0 by
      simpa only [Preadditive.sub_comp, id_comp, assoc, sub_eq_zero] using h
    rw [← hk, assoc, s.condition, ← assoc, hka, zero_comp]
  · intro s
    rw [← assoc, ← hl, assoc, s.condition, ← assoc, hla, id_comp]
  · intro s m hm _
    rw [← hm, ← assoc, IsSplitEpi.id, id_comp]

end

end CategoryTheory.IsPushout

namespace CategoryTheory.IsPullback

open Limits

/-- **The kernel square of a composite.** If `i : X ⟶ Y` is a kernel of `g : Y ⟶ Z` and
`k : K ⟶ W` is a kernel of `p ≫ g`, then the square formed by `p`, `i`, `k` and a map `α : K ⟶ X`
with `α ≫ i = k ≫ p` (necessarily the map induced between the kernels) is a pullback. -/
theorem of_isLimit_kernelFork_comp {C : Type*} [Category* C] [HasZeroMorphisms C]
    {K W X Y Z : C} {i : X ⟶ Y} {g : Y ⟶ Z} {hig : i ≫ g = 0}
    (hi : IsLimit (KernelFork.ofι i hig)) {p : W ⟶ Y} {k : K ⟶ W} {hk : k ≫ p ≫ g = 0}
    (hk' : IsLimit (KernelFork.ofι k hk)) {α : K ⟶ X} (hα : α ≫ i = k ≫ p) :
    IsPullback α k i p := by
  have hlift : ∀ s : PullbackCone i p, s.snd ≫ p ≫ g = 0 := fun s ↦ by
    rw [← reassoc_of% s.condition, hig, comp_zero]
  let l : ∀ s : PullbackCone i p, { l : s.pt ⟶ K // l ≫ k = s.snd } := fun s ↦
    KernelFork.IsLimit.lift' hk' s.snd (hlift s)
  refine of_isLimit' ⟨hα⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ (l s).val)
    (fun s ↦ ?_) (fun s ↦ (l s).property) (fun s m _ hm ↦ ?_))
  · refine Fork.IsLimit.hom_ext hi ?_
    simp [hα, reassoc_of% (l s).property, s.condition]
  · refine Fork.IsLimit.hom_ext hk' ?_
    rw [KernelFork.ι_ofι, hm, (l s).property]

end CategoryTheory.IsPullback
