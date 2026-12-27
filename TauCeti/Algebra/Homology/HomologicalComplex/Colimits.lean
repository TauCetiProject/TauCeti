/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import TauCeti.Algebra.Homology.HomologicalComplex.QuotSMulTop
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Colimits of homological complexes

Mathlib's `Mathlib.Algebra.Homology.HomologicalComplexLimits` computes colimits of homological
complexes degreewise, one shape at a time: a category with colimits of shape `J` gives homological
complexes with colimits of shape `J`. This file packages these into the size-bounded class: a
category with colimits of size `(w, w')` gives homological complexes with colimits of size
`(w, w')` (`HomologicalComplex.hasColimitsOfSize`). Constructions stated for a category with all
small colimits, such as the K-presheaf of germs of a presheaf, then apply to presheaves of
complexes.

It also records that, in an abelian category whose colimits of shape `J` are exact, the homology
functors of homological complexes preserve colimits of shape `J`
(`HomologicalComplex.preservesColimitsOfShape_homologyFunctor`). Consequently, if all transition
maps out of some index `i₀` of a filtered diagram are quasi-isomorphisms and the homology functors
preserve its colimit, then the leg at `i₀` of a colimit cocone is a quasi-isomorphism
(`HomologicalComplex.quasiIso_ι_of_isColimit`); for a sequence it suffices that the successive
transition maps from `i₀` on are quasi-isomorphisms
(`HomologicalComplex.quasiIso_ι_of_isColimit_of_quasiIso_map_succ`).

Reduction modulo a natural number commutes with colimits of complexes of abelian groups
(`HomologicalComplex.isColimitMapCoconeQuotSMulTopFunctor`).

For complexes in a concrete category whose forgetful functor preserves filtered colimits, the
elements of a filtered colimit are described as usual: each comes from some term of the diagram
(`HomologicalComplex.isColimit_exists_rep`), and two elements of a term agree in the colimit iff
they agree in a later term (`HomologicalComplex.isColimit_ι_eq_iff`). A filtered colimit of
complexes of abelian groups that are `p`-torsion-free in some degree is therefore `p`-torsion-free
in that degree (`HomologicalComplex.isSMulRegular_of_isColimit`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

universe w w' w'' v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} (c : ComplexShape ι)

/-- Homological complexes in a category with colimits of size `(w, w')` have colimits of that
size, computed degreewise. -/
instance hasColimitsOfSize [HasColimitsOfSize.{w, w'} C] :
    HasColimitsOfSize.{w, w'} (HomologicalComplex C c) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- In an abelian category whose colimits of shape `J` exist and are exact, the homology functor of
homological complexes in degree `i` preserves colimits of shape `J`: it is isomorphic to the
homology of the short complex at `i` (`HomologicalComplex.homologyFunctorIso`), and both forming
that short complex and taking its homology preserve these colimits. -/
instance preservesColimitsOfShape_homologyFunctor {A : Type*} [Category* A] [Abelian A]
    {J : Type*} [Category* J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] (i : ι) :
    PreservesColimitsOfShape J (homologyFunctor A c i) :=
  preservesColimitsOfShape_of_natIso (homologyFunctorIso A c i).symm

section QuasiIso

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [CategoryWithHomology A] {c}

/-- For `J` filtered, the leg at `i₀` of a colimit cocone on a diagram `G` of homological complexes
is a quasi-isomorphism if all the transition maps out of `i₀` are quasi-isomorphisms and the
homology functors preserve the colimit of `G`, for instance in an abelian category whose colimits
of shape `J` exist and are exact (`HomologicalComplex.preservesColimitsOfShape_homologyFunctor`). -/
lemma quasiIso_ι_of_isColimit {J : Type*} [Category* J] [IsFiltered J]
    {G : J ⥤ HomologicalComplex A c} [∀ i, PreservesColimit G (homologyFunctor A c i)]
    {s : Cocone G} (hs : IsColimit s) {i₀ : J} (hG : ∀ ⦃j : J⦄ (f : i₀ ⟶ j), QuasiIso (G.map f)) :
    QuasiIso (s.ι.app i₀) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h : (G ⋙ homologyFunctor A c i).IsEventuallyConstantFrom i₀ := fun j f ↦ by
    have := hG f
    exact (quasiIsoAt_iff_isIso_homologyMap (G.map f) i).1 inferInstance
  exact h.isIso_ι_of_isColimit (isColimitOfPreserves (homologyFunctor A c i) hs)

/-- The leg at `m` of a colimit cocone on a sequence `G` of homological complexes is a
quasi-isomorphism if every transition map `G k ⟶ G (k + 1)` with `m ≤ k` is a quasi-isomorphism and
the homology functors preserve the colimit of `G`. -/
lemma quasiIso_ι_of_isColimit_of_quasiIso_map_succ {G : ℕ ⥤ HomologicalComplex A c}
    [∀ i, PreservesColimit G (homologyFunctor A c i)] {s : Cocone G} (hs : IsColimit s) {m : ℕ}
    (hG : ∀ k, m ≤ k → QuasiIso (G.map (homOfLE (Nat.le_succ k)))) :
    QuasiIso (s.ι.app m) := by
  refine quasiIso_ι_of_isColimit hs fun j f ↦ (quasiIso_iff _).2 fun i ↦ ?_
  rw [quasiIsoAt_iff_isIso_homologyMap]
  -- In each degree the homology of the sequence is eventually constant from `m`.
  exact Functor.isEventuallyConstantFrom_of_isIso_map_succ (F := G ⋙ homologyFunctor A c i)
    (fun k hk ↦ (quasiIsoAt_iff_isIso_homologyMap _ i).1 ((quasiIso_iff _).1 (hG k hk) i)) f

end QuasiIso

section QuotSMulTop

variable {c} {J : Type*} [Category* J] (a : ℕ)

/-- Reduction modulo `a` commutes with colimits of complexes of abelian groups: it sends a colimit
cocone to a colimit cocone. -/
noncomputable def isColimitMapCoconeQuotSMulTopFunctor
    {G : J ⥤ HomologicalComplex AddCommGrpCat.{w} c} {s : Cocone G} (hs : IsColimit s) :
    IsColimit ((quotSMulTopFunctor c a).mapCocone s) :=
  -- A cocone `t` on the reduced diagram gives, by precomposing with the projections, a cocone
  -- `t' t` on the original diagram; the induced map out of the colimit kills `a`, so it factors
  -- through the reduction of the colimit.
  -- The legs of `t` have source `(G ⋙ quotSMulTopFunctor c a).obj j`, which is `(G.obj j) / a` only
  -- by unfolding `quotSMulTopFunctor`; as this is not reducible, `rw` and `simp` cannot apply the
  -- `quotSMulTop` lemmas to composites with these legs. The equations are therefore chained in
  -- term mode, where `(G ⋙ quotSMulTopFunctor c a).map f` is `quotSMulTopMap a (G.map f)` and the
  -- constant functor sends `f` to the identity by definition.
  let t' (t : Cocone (G ⋙ quotSMulTopFunctor c a)) : Cocone G :=
    { pt := t.pt
      ι := { app j := (G.obj j).toQuotSMulTop a ≫ t.ι.app j
             naturality j k f :=
               (toQuotSMulTop_comp_quotSMulTopMap_assoc (G.map f) (t.ι.app k)).symm.trans
                 (congr((G.obj j).toQuotSMulTop a ≫ $(t.w f)).trans (Category.comp_id _).symm) } }
  have ht' (t : Cocone (G ⋙ quotSMulTopFunctor c a)) : a • hs.desc (t' t) = 0 :=
    hs.hom_ext fun j ↦ by
      have h : a • (G.obj j).toQuotSMulTop a = 0 := by
        ext i x
        simp
      rw [Preadditive.comp_nsmul, hs.fac, comp_zero]
      exact (Preadditive.nsmul_comp _ (t.ι.app j) a).symm.trans
        (congr($h ≫ t.ι.app j).trans zero_comp)
  { desc t := quotSMulTopDesc (hs.desc (t' t)) fun i x ↦ by
      simpa using congr((($(ht' t)).f i).hom x)
    fac t j := quotSMulTop_hom_ext <|
      (toQuotSMulTop_comp_quotSMulTopMap_assoc (s.ι.app j) _).trans <| by
        rw [toQuotSMulTop_comp_quotSMulTopDesc, hs.fac]
    uniq t m hm := quotSMulTop_hom_ext <| hs.hom_ext fun j ↦ by
      rw [toQuotSMulTop_comp_quotSMulTopDesc, hs.fac]
      exact (toQuotSMulTop_comp_quotSMulTopMap_assoc (s.ι.app j) m).symm.trans
        congr((G.obj j).toQuotSMulTop a ≫ $(hm j)) }

/-- Reduction modulo `a` preserves colimits of complexes of abelian groups. -/
instance preservesColimitsOfSize_quotSMulTopFunctor :
    PreservesColimitsOfSize.{w', w''}
      (quotSMulTopFunctor c a : HomologicalComplex AddCommGrpCat.{w} c ⥤ _) where
  preservesColimitsOfShape :=
    { preservesColimit := { preserves hs := ⟨isColimitMapCoconeQuotSMulTopFunctor a hs⟩ } }

end QuotSMulTop

section Elements

variable {c} {J : Type*} [Category* J]

section Concrete

variable {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [HasColimitsOfShape J C]
  [PreservesColimitsOfShape J (CategoryTheory.forget C)]
  {G : J ⥤ HomologicalComplex C c} {s : Cocone G} (hs : IsColimit s)

include hs

/-- If the forgetful functor of a concrete category preserves colimits of shape `J`, for instance
the one from abelian groups for small filtered `J`, then every element of a colimit of complexes of
shape `J` comes from a term of the diagram. -/
lemma isColimit_exists_rep {i : ι} (x : ToType (s.pt.X i)) :
    ∃ (j : J) (y : ToType ((G.obj j).X i)), (s.ι.app j).f i y = x :=
  Concrete.isColimit_exists_rep _ (isColimitOfPreserves (eval C c i) hs) x

/-- Two elements of a term of a filtered diagram of complexes agree in the colimit iff they agree
in a later term. -/
lemma isColimit_ι_eq_iff [IsFiltered J] {j : J} {i : ι} (x y : ToType ((G.obj j).X i)) :
    (s.ι.app j).f i x = (s.ι.app j).f i y ↔
      ∃ (k : J) (f : j ⟶ k), (G.map f).f i x = (G.map f).f i y :=
  (isColimitOfPreserves (eval C c i) hs).eq_iff' x y

end Concrete

/-- A filtered colimit of complexes of abelian groups that are `p`-torsion-free in degree `i` is
`p`-torsion-free in degree `i`. -/
lemma isSMulRegular_of_isColimit [IsFiltered J] [HasColimitsOfShape J AddCommGrpCat.{w}]
    [PreservesColimitsOfShape J (CategoryTheory.forget AddCommGrpCat.{w})]
    {G : J ⥤ HomologicalComplex AddCommGrpCat.{w} c} {s : Cocone G} (hs : IsColimit s) {p : ℕ}
    {i : ι} (hG : ∀ j, IsSMulRegular ((G.obj j).X i) p) : IsSMulRegular (s.pt.X i) p := by
  refine .of_right_eq_zero_of_smul fun x hx ↦ ?_
  obtain ⟨j, x, rfl⟩ := isColimit_exists_rep hs x
  rw [← map_nsmul, ← map_zero ((s.ι.app j).f i).hom, isColimit_ι_eq_iff hs] at hx
  obtain ⟨k, f, hf⟩ := hx
  rw [← map_zero ((s.ι.app j).f i).hom, isColimit_ι_eq_iff hs]
  exact ⟨k, f, hG k (by simpa using hf)⟩

end Elements

end HomologicalComplex
