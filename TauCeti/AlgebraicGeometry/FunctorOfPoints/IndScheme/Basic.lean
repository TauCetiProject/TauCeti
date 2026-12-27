/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Sheaf
import TauCeti.CategoryTheory.Functor.OfSequence
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Ind-schemes over a commutative ring

Let `R` be a commutative ring. An *ind-scheme* over `R` is a presheaf of sets `F` on the affine
site `(CommAlgCat R)ᵒᵖ`, that is a functor `A ↦ F(A)` on commutative `R`-algebras, which is a sheaf
for the fpqc topology and a filtered colimit, computed in presheaves, of the functors of points
`A ↦ (Spec A ⟶ X i)` of quasi-compact schemes `X i` over `R` along closed immersions. It is
*ind-projective* when the schemes `X i` can be taken projective over `R`. The test algebras are
arbitrary, in particular they may be nonreduced.

Both notions are instances of `CategoryTheory.Functor.IsIndSchemeOf`, which asks in addition that
the schemes `X i` have a given property `P`. A filtered colimit of functors of points is
automatically an fpqc sheaf, so the sheaf condition never has to be checked for a functor given as
such a colimit (`CategoryTheory.Functor.IsIndSchemeOf.of_isColimit`).

The usual way to recognise an ind-scheme is as an increasing union: if `F` is the union of a
sequence of subfunctors `F₀ ⊆ F₁ ⊆ ⋯`, each represented by a quasi-compact scheme, and the
inclusions `F_N ⊆ F_{N+1}` are induced by closed immersions, then `F` is an ind-scheme. When the
representing schemes are projective, the condition on the inclusions is automatic.

## Main declarations

* `CategoryTheory.Functor.IsIndSchemeOf`: `F` is an ind-scheme, presented by schemes with a
  property `P`.
* `CategoryTheory.Functor.IsIndScheme`, `CategoryTheory.Functor.IsIndProjectiveIndScheme`:
  ind-schemes and ind-projective ind-schemes over `R`.
* `CategoryTheory.Functor.IsIndSchemeOf.of_isColimit`: a filtered colimit of functors of points of
  quasi-compact schemes along closed immersions is an ind-scheme.
* `CategoryTheory.Functor.isIndScheme_of_iSup_eq_top`,
  `CategoryTheory.Functor.isIndProjectiveIndScheme_of_iSup_eq_top`: the criterion for the union of
  an increasing sequence of represented subfunctors.
* `CategoryTheory.Over.isIndScheme_pointsFunctor_obj`: the functor of points of a quasi-compact
  scheme is an ind-scheme.
* `CategoryTheory.Functor.isIndScheme_const_iff`: a constant presheaf is an ind-scheme only when
  its value has exactly one element, as other constant presheaves are not fpqc sheaves.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.CommAlgCat

universe w v u

variable {R : Type u} [CommRing R]

namespace CategoryTheory.Functor

variable {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
  {P Q : ObjectProperty (Over (Spec (CommRingCat.of R)))}

/-- `F.IsIndSchemeOf P` says that the presheaf `F` on `(CommAlgCat R)ᵒᵖ` is an ind-scheme over `R`
that can be presented by schemes with the property `P`: it is an fpqc sheaf, and it is a filtered
colimit, in presheaves, of the functors of points of quasi-compact schemes over `R` satisfying `P`,
with closed immersions as transition maps. -/
structure IsIndSchemeOf (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    (P : ObjectProperty (Over (Spec (CommRingCat.of R)))) : Prop where
  /-- An ind-scheme is a sheaf for the fpqc topology. -/
  isSheaf : Presheaf.IsSheaf (fpqcTopology R) F
  /-- An ind-scheme is a filtered colimit of quasi-compact schemes along closed immersions. -/
  exists_isColimit : ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I)
    (X : I ⥤ Over (Spec (CommRingCat.of R))) (α : X ⋙ pointsFunctor R ⟶ (const I).obj F),
    (∀ i, CompactSpace (X.obj i).left) ∧ (∀ i, P (X.obj i)) ∧
      (∀ ⦃i j : I⦄ (f : i ⟶ j), IsClosedImmersion (X.map f).left) ∧
      Nonempty (IsColimit (Cocone.mk F α))

/-- A presheaf `F` on `(CommAlgCat R)ᵒᵖ` is an **ind-scheme** over `R` if it is an fpqc sheaf and a
filtered colimit of the functors of points of quasi-compact schemes over `R` along closed
immersions. -/
abbrev IsIndScheme (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : Prop :=
  F.IsIndSchemeOf ⊤

/-- A presheaf `F` on `(CommAlgCat R)ᵒᵖ` is an **ind-projective ind-scheme** over `R` if it is an
fpqc sheaf and a filtered colimit of the functors of points of projective schemes over `R` along
closed immersions. -/
abbrev IsIndProjectiveIndScheme (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : Prop :=
  F.IsIndSchemeOf fun X ↦ X.left.IsProjectiveOver R

namespace IsIndSchemeOf

/-- The property of the schemes that present an ind-scheme can be weakened. -/
theorem mono (h : F.IsIndSchemeOf P) (hPQ : P ≤ Q) : F.IsIndSchemeOf Q := by
  obtain ⟨I, _, _, X, α, hc, hP, hX, hα⟩ := h.exists_isColimit
  exact ⟨h.isSheaf, I, _, ‹_›, X, α, hc, fun i ↦ hPQ _ (hP i), hX, hα⟩

/-- An ind-scheme presented by schemes with some property, for instance an ind-projective one, is
an ind-scheme. -/
theorem isIndScheme (h : F.IsIndSchemeOf P) : F.IsIndScheme :=
  h.mono le_top

/-- **Filtered colimits along closed immersions are ind-schemes.** The colimit, in presheaves, of
the functors of points of a filtered diagram of quasi-compact schemes over `R` with closed
immersions as transition maps is an ind-scheme. That it is an fpqc sheaf is automatic. -/
theorem of_isColimit {I : Type w} [Category.{v} I] [EssentiallySmall.{u} I]
    [IsFiltered I] {X : I ⥤ Over (Spec (CommRingCat.of R))} {c : Cocone (X ⋙ pointsFunctor R)}
    (hc : IsColimit c) (hcomp : ∀ i, CompactSpace (X.obj i).left) (hP : ∀ i, P (X.obj i))
    (hX : ∀ ⦃i j : I⦄ (f : i ⟶ j), IsClosedImmersion (X.map f).left) :
    c.pt.IsIndSchemeOf P := by
  let e := (equivSmallModel.{u} I).symm
  have : IsFiltered (SmallModel.{u} I) := .of_equivalence e.symm
  let hc' := (Functor.Final.isColimitWhiskerEquiv e.functor c).symm hc
  refine ⟨?_, SmallModel.{u} I, inferInstance, this, e.functor ⋙ X, (c.whisker e.functor).ι,
    fun i ↦ hcomp _, fun i ↦ hP _, fun i j f ↦ hX _, ⟨hc'⟩⟩
  exact (Presheaf.isSheaf_of_iso_iff
    ((colimit.isColimit ((e.functor ⋙ X) ⋙ pointsFunctor R)).coconePointUniqueUpToIso hc')).mp
    (isSheaf_colimit_pointsFunctor_fpqcTopology (e.functor ⋙ X))

/-- Being an ind-scheme is invariant under isomorphisms of presheaves. -/
theorem of_iso (h : F.IsIndSchemeOf P) (e : F ≅ G) : G.IsIndSchemeOf P := by
  obtain ⟨I, _, _, X, α, hc, hP, hX, ⟨hα⟩⟩ := h.exists_isColimit
  exact .of_isColimit (hα.ofIsoColimit (Cocone.ext (c' := (Cocone.mk F α).extend e.hom) e))
    hc hP hX

end IsIndSchemeOf

section Union

variable {S : ℕ → Subfunctor F} (hS : ∀ N, S N ≤ S (N + 1)) (hF : ⨆ N, S N = ⊤)
  {X : ℕ → Over (Spec (CommRingCat.of R))}
  (e : ∀ N, (pointsFunctor R).obj (X N) ≅ (S N).toFunctor) (f : ∀ N, X N ⟶ X (N + 1))
  [hfc : ∀ N, IsClosedImmersion (f N).left]
  (hf : ∀ N, (pointsFunctor R).map (f N) ≫ (e (N + 1)).hom =
    (e N).hom ≫ Subfunctor.homOfLe (hS N))

include hF hf

/-- **Increasing unions of represented subfunctors are ind-schemes.** Let `F` be the union of an
increasing sequence of subfunctors `S N`, each represented by a quasi-compact scheme `X N` over `R`
with the property `P`, such that the inclusion of `S N` into `S (N + 1)` is induced by a closed
immersion `X N ⟶ X (N + 1)`. Then `F` is an ind-scheme presented by schemes with the property
`P`. -/
theorem isIndSchemeOf_of_iSup_eq_top [hc : ∀ N, CompactSpace (X N).left] (hP : ∀ N, P (X N)) :
    F.IsIndSchemeOf P := by
  let α : ofSequence f ⋙ pointsFunctor R ⟶ (const ℕ).obj F :=
    NatTrans.ofSequence (fun N ↦ (e N).hom ≫ (S N).ι) fun N ↦ by simp [reassoc_of% (hf N)]
  refine .of_isColimit (c := Cocone.mk F α) ?_ hc hP fun i j g ↦ by
    rw [← Over.forget_map, map_ofSequence_map]
    exact MorphismProperty.ofSequence_map_mem @IsClosedImmersion hfc g
  -- The legs of `α` are injective and jointly surjective on `A`-points, for every `A`.
  refine evaluationJointlyReflectsColimits _ fun A ↦
    Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun N x y hxy ↦ ⟨N, 𝟙 _, congrArg _ ?_⟩
  · have hx : x ∈ (⨆ N, S N).obj A := hF ▸ Set.mem_univ x
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, (e N).inv.app A ⟨x, hN⟩, by simp [α]⟩
  · exact injective_of_mono (((e N).hom ≫ (S N).ι).app A) hxy

/-- The union of an increasing sequence of subfunctors represented by quasi-compact schemes over
`R`, with inclusions induced by closed immersions, is an ind-scheme. -/
theorem isIndScheme_of_iSup_eq_top [∀ N, CompactSpace (X N).left] : F.IsIndScheme :=
  isIndSchemeOf_of_iSup_eq_top hS hF e f hf fun _ ↦ trivial

end Union

/-- **Increasing unions of projective subfunctors are ind-projective ind-schemes.** The union of an
increasing sequence of subfunctors represented by projective schemes over `R` is an ind-projective
ind-scheme. Nothing is assumed about the inclusions: they are induced by monomorphisms between
projective schemes, which are closed immersions. -/
theorem isIndProjectiveIndScheme_of_iSup_eq_top {S : ℕ → Subfunctor F}
    (hS : ∀ N, S N ≤ S (N + 1)) (hF : ⨆ N, S N = ⊤) {X : ℕ → Over (Spec (CommRingCat.of R))}
    (e : ∀ N, (pointsFunctor R).obj (X N) ≅ (S N).toFunctor)
    [hX : ∀ N, (X N).left.IsProjectiveOver R] : F.IsIndProjectiveIndScheme := by
  have (N : ℕ) : CompactSpace (X N).left :=
    QuasiCompact.compactSpace_of_compactSpace ((X N).left ↘ Spec (.of R))
  have (N : ℕ) : IsProper (X N).hom := Scheme.IsProjectiveOver.isProper (R := R) (X := (X N).left)
  let f (N : ℕ) : X N ⟶ X (N + 1) := (fullyFaithfulPointsFunctor R).preimage
    ((e N).hom ≫ Subfunctor.homOfLe (hS N) ≫ (e (N + 1)).inv)
  have hf (N : ℕ) : (pointsFunctor R).map (f N) =
      (e N).hom ≫ Subfunctor.homOfLe (hS N) ≫ (e (N + 1)).inv :=
    (fullyFaithfulPointsFunctor R).map_preimage _
  have (N : ℕ) : IsClosedImmersion (f N).left := by
    have : Mono (f N) := (pointsFunctor R).mono_of_mono_map (by rw [hf]; infer_instance)
    have : IsProper ((f N).left ≫ (X (N + 1)).hom) := by rw [Over.w]; infer_instance
    exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
      ⟨.of_comp _ (X (N + 1)).hom, inferInstance⟩
  exact isIndSchemeOf_of_iSup_eq_top hS hF e f (fun N ↦ by simp [hf]) hX

end CategoryTheory.Functor

namespace CategoryTheory.Over

variable {P : ObjectProperty (Over (Spec (CommRingCat.of R)))}

/-- The functor of points of a quasi-compact scheme over `R` with the property `P` is an ind-scheme
presented by schemes with the property `P`, namely by the constant sequence. -/
theorem isIndSchemeOf_pointsFunctor_obj (X : Over (Spec (CommRingCat.of R)))
    [CompactSpace X.left] (hX : P X) : ((pointsFunctor R).obj X).IsIndSchemeOf P :=
  have : IsClosedImmersion (𝟙 X : X ⟶ X).left := by rw [Over.id_left]; infer_instance
  Functor.isIndSchemeOf_of_iSup_eq_top (S := fun _ ↦ ⊤) (X := fun _ ↦ X) (fun _ ↦ le_rfl) (by simp)
    (fun _ ↦ (asIso (Subfunctor.ι ⊤)).symm) (fun _ ↦ 𝟙 X)
    (fun _ ↦ by simp [← cancel_mono (Subfunctor.ι ⊤)]) fun _ ↦ hX

/-- **Quasi-compact schemes are ind-schemes.** -/
theorem isIndScheme_pointsFunctor_obj (X : Over (Spec (CommRingCat.of R)))
    [CompactSpace X.left] : ((pointsFunctor R).obj X).IsIndScheme :=
  X.isIndSchemeOf_pointsFunctor_obj trivial

/-- **Projective schemes are ind-projective ind-schemes.** -/
theorem isIndProjectiveIndScheme_pointsFunctor_obj (X : Over (Spec (CommRingCat.of R)))
    [hX : X.left.IsProjectiveOver R] : ((pointsFunctor R).obj X).IsIndProjectiveIndScheme :=
  have : CompactSpace X.left :=
    QuasiCompact.compactSpace_of_compactSpace (X.left ↘ Spec (.of R))
  X.isIndSchemeOf_pointsFunctor_obj hX

end CategoryTheory.Over

namespace CategoryTheory.Functor

/-- **Constant presheaves that are ind-schemes.** The constant presheaf with value `T` is an
ind-scheme over `R` iff `T` has exactly one element, and it is then the functor of points of
`Spec R`. For instance the constant presheaf with two elements is not an ind-scheme: it is not a
sheaf, since the empty family covers the zero algebra. -/
theorem isIndScheme_const_iff {T : Type u} :
    ((const (CommAlgCat.{u} R)ᵒᵖᵒᵖ).obj T).IsIndScheme ↔ Nonempty (Unique T) := by
  refine ⟨fun h ↦ ⟨Types.isTerminalEquivUnique _ (Sheaf.isTerminalOfBotCover ⟨_, h.isSheaf⟩
    (op (.of R PUnit)) bot_mem_fpqcTopology)⟩, fun ⟨_⟩ ↦ ?_⟩
  have hT : IsTerminal ((const (CommAlgCat.{u} R)ᵒᵖᵒᵖ).obj T) :=
    Functor.isTerminal fun _ ↦ (Types.isTerminalEquivUnique T).symm ‹_›
  have : CompactSpace (Over.mk (𝟙 (Spec (CommRingCat.of R)))).left :=
    inferInstanceAs (CompactSpace (Spec (.of R)))
  exact (Over.isIndScheme_pointsFunctor_obj (Over.mk (𝟙 (Spec (CommRingCat.of R))))).of_iso
    ((Over.mkIdTerminal.isTerminalObj (pointsFunctor R)).uniqueUpToIso hT)

end CategoryTheory.Functor
