/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Equalizers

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

Let `q` be a cokernel of `b : R ⟶ B`, let `f : F ⟶ q.pt` be a map and let `p : U ⟶ F` be an
epimorphism. If `l : U ⟶ B` lifts `p ≫ f` along `q`, then a cokernel `r` of `f` gives a cokernel
`q.π ≫ r.π` of the map `R ⨿ U ⟶ B` induced by `b` and `l`
(`TauCeti.isColimitCokernelCoforkOfLift`). When `B` is a module of generators, `b` its relations
and `U` generates `F`, this adjoins the lifted generators of `F` to the relations of `q.pt`, giving
a presentation of the cokernel of `f`.

Applying `Hom(W, -)` to a kernel or `Hom(-, W)` to a cokernel gives an exact pair of functions.

The file also records that the square of a cokernel against a zero object is a pushout
(`CategoryTheory.IsPushout.of_isColimit_cokernelCofork`), and that so is the square comparing the
cokernels of `i` and of `i ≫ j` (`CategoryTheory.IsPushout.of_isColimit_cokernelCofork_comp`).
-/

public section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace TauCeti

section Colimits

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

end Colimits

section Lift

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {F U R B : C} {b : R ⟶ B} {q : CokernelCofork b} {f : F ⟶ q.pt} {r : CokernelCofork f}
  {c : BinaryCofan R U} {l : U ⟶ B}

/-- The map `R ⨿ U ⟶ B` induced by `b` and a lift `l` of `p ≫ f` is killed by `q.π ≫ r.π`. -/
theorem desc_comp_π_comp_π_eq_zero_of_lift (hc : IsColimit c) {p : U ⟶ F}
    (hl : l ≫ q.π = p ≫ f) :
    BinaryCofan.IsColimit.desc hc b l ≫ q.π ≫ r.π = 0 := by
  apply BinaryCofan.IsColimit.hom_ext hc
  · simp [reassoc_of% q.condition]
  · simp [reassoc_of% hl, r.condition]

/-- If `q` is a cokernel of `b`, `p` is an epimorphism, `l` lifts `p ≫ f` along `q` and `r` is a
cokernel of `f`, then `q.π ≫ r.π` is a cokernel of the map `R ⨿ U ⟶ B` induced by `b` and `l`. -/
def isColimitCokernelCoforkOfLift (p : U ⟶ F) [Epi p] (hc : IsColimit c) (hq : IsColimit q)
    (hr : IsColimit r) (hl : l ≫ q.π = p ≫ f) :
    IsColimit (CokernelCofork.ofπ (f := BinaryCofan.IsColimit.desc hc b l) (q.π ≫ r.π)
      (desc_comp_π_comp_π_eq_zero_of_lift hc hl)) :=
  have : Epi q.π := Cofork.IsColimit.epi hq
  have : Epi r.π := Cofork.IsColimit.epi hr
  CokernelCofork.IsColimit.ofπ' _ _ fun t ht ↦
    let m := CokernelCofork.IsColimit.desc' hq t (by simpa using c.inl ≫= ht)
    have hlt : l ≫ t = 0 := by simpa using c.inr ≫= ht
    have hf : f ≫ m.val = 0 := (cancel_epi p).1 (by simp [← reassoc_of% hl, m.property, hlt])
    let n := CokernelCofork.IsColimit.desc' hr m.val hf
    ⟨n.val, by simp [n.property, m.property]⟩

end Lift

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

end CategoryTheory.IsPushout
