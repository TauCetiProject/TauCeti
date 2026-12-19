/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Limits.Affine.Integral
import TauCeti.AlgebraicGeometry.Limits.ClosedImmersion
import TauCeti.AlgebraicGeometry.Pullback.Over
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Projectivity after extension of scalars

If a scheme over a field becomes projective over a field extension, a finitely generated
coefficient subalgebra already suffices for the projective embedding. Specialization at a
maximal ideal gives a finite extension over which the scheme is projective.
-/

public section

open CategoryTheory Limits Opposite
open scoped TensorProduct AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open TauCeti.SymmetricAlgebra

universe u

private theorem isProper_of_projectiveFieldPullback
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [Y.IsProjectiveOver K] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K)) :
    IsProper (X ↘ Spec (.of k)) := by
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.algebraMap k K) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper) h.flip hp inferInstance

private theorem exists_closedImmersion_into_pullback_projectiveSpace
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [Y.IsProjectiveOver K] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K)) :
    ∃ n : ℕ,
      let p := Spec.algebraMap k K
      let P := projToSpec k (Fin (n + 2) → k)
      ∃ j : (Over.pullback p).obj (Over.mk (X ↘ Spec (.of k))) ⟶
        (Over.pullback p).obj (Over.mk P), IsClosedImmersion j.left := by
  classical
  let Xk := Over.mk (X ↘ Spec (.of k))
  let p := Spec.algebraMap k K
  obtain ⟨n, j, hj, hjK⟩ := IsProjectiveOver.exists_isClosedImmersion_pi (R := K) (X := Y)
  let N := Fin (n + 2) → k
  let Pk := Over.mk (projToSpec k N)
  let e := (Pi.basisFun K (Fin (n + 2))).tensorPiEquiv k
  let hproj := Proj.isPullback_symmetricAlgebra_baseChange k K N
  let j' := j ≫ (Proj.symmetricAlgebraMapIso K e).hom ≫
    hproj.isoPullback.hom
  have hj' : j' ≫ pullback.snd Pk.hom p = Y ↘ Spec (.of K) := by
    have hjOver : j ≫ projToSpec K (Fin (n + 2) → K) = Y ↘ Spec (.of K) := by
      simpa only [over_eq_projToSpec] using hjK.comp_over
    simp only [j', Category.assoc, Pk, p, Over.mk_hom, hproj.isoPullback_hom_snd]
    exact (congrArg (j ≫ ·) (Proj.symmetricAlgebraMapIso_hom_projToSpec K e)).trans hjOver
  let u' : (Over.pullback p).obj Xk ⟶ (Over.pullback p).obj Pk :=
    Over.homMk (h.isoPullback.inv ≫ j') (by
      -- The over-object structure maps are the second pullback projections.
      change (h.isoPullback.inv ≫ j') ≫ pullback.snd Pk.hom p = pullback.snd Xk.hom p
      rw [Category.assoc, hj', IsPullback.isoPullback_inv_snd]
      rfl)
  refine ⟨n, u', ?_⟩
  simp only [u', Over.homMk_left, j']
  infer_instance

private theorem isProjectiveOver_of_closedImmersion_to_projectivePullback
    {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (n : ℕ)
    (j : let q := Spec.algebraMap k R
         let P := projToSpec k (Fin (n + 2) → k)
         (Over.pullback q).obj (Over.mk f) ⟶ (Over.pullback q).obj (Over.mk P))
    (hj : IsClosedImmersion j.left) :
    let q := Spec.algebraMap k R
    let : (pullback f q : Scheme).Over (Spec (.of R)) := ⟨pullback.snd _ _⟩
    (pullback f q : Scheme).IsProjectiveOver R := by
  let N := Fin (n + 2) → k
  let P := Over.mk (projToSpec k N)
  let q := Spec.algebraMap k R
  let U := (Over.pullback q).obj (Over.mk f)
  let V := (Over.pullback q).obj P
  let : U.left.Over (Spec (.of R)) := ⟨U.hom⟩
  let : V.left.Over (Spec (.of R)) := ⟨V.hom⟩
  let : P.left.Over (Spec (.of k)) := ⟨P.hom⟩
  have : P.left.IsProjectiveOver k := isProjectiveOver_proj k N
  have hV : V.left.IsProjectiveOver R :=
    IsProjectiveOver.of_isPullback (R := k) (S := R) (X := P.left) (Y := V.left)
      (IsPullback.of_hasPullback P.hom q)
  have hjOver : j.left.IsOver (Spec (.of R)) := ⟨Over.w j⟩
  exact IsProjectiveOver.of_isClosedImmersion (R := R) (X := U.left) j.left

private theorem exists_isProjectiveOver_adjoinFinset
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [Y.IsProjectiveOver K] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K)) :
    ∃ s : Finset K,
      let R := Algebra.adjoin k (s : Set K)
      let f := Spec.algebraMap k R
      let : (pullback (X ↘ Spec (.of k)) f : Scheme).Over (Spec (.of R)) := ⟨pullback.snd _ _⟩
      (pullback (X ↘ Spec (.of k)) f : Scheme).IsProjectiveOver R := by
  classical
  -- Properness descends to the ground field.
  let Xk := Over.mk (X ↘ Spec (.of k))
  have hProper : IsProper Xk.hom := isProper_of_projectiveFieldPullback h
  -- The spectra of the finitely generated coefficient subalgebras limit to `Spec K`.
  let D := CommRingCat.specAdjoinFinsetDiagram (.of k) K
  let c := CommRingCat.specAdjoinFinsetCone (.of k) K
  have hc : IsLimit c := CommRingCat.isLimitSpecAdjoinFinsetCone (.of k) K
  let q (i : (Finset K)ᵒᵖ) := Spec.algebraMap k (Algebra.adjoin k (i.unop : Set K))
  let i₀ : (Finset K)ᵒᵖ := op ∅
  -- View the embedding over `K` as a limit pullback of the schemes at the empty stage.
  obtain ⟨n, u', hu'⟩ := exists_closedImmersion_into_pullback_projectiveSpace h
  let N := Fin (n + 2) → k
  let Pk := Over.mk (projToSpec k N)
  have hq : c.π.app i₀ ≫ q i₀ = Spec.algebraMap k K := by
    simpa only [CommRingCat.specAdjoinFinsetDiagramToSpec_app] using
      CommRingCat.specAdjoinFinsetCone_fac (.of k) K i₀
  obtain ⟨u, hu⟩ :=
    (MorphismProperty.exists_overPullback_comp_iff (@IsClosedImmersion) hq).1 ⟨u', hu'⟩
  -- Descend the embedding to a finite stage and identify its projective target.
  have hPproper : IsProper Pk.hom := inferInstanceAs (IsProper (projToSpec k N))
  have hPfp : LocallyOfFinitePresentation Pk.hom :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance
  -- Use the diagram and pullback instances at the stage objects.
  have hXft : LocallyOfFiniteType ((Over.pullback (q i₀)).obj Xk).hom :=
    TauCeti.AlgebraicGeometry.locallyOfFiniteType_over_pullback_obj_hom (q i₀) Xk
  have hPstage : LocallyOfFinitePresentation ((Over.pullback (q i₀)).obj Pk).hom :=
    TauCeti.AlgebraicGeometry.locallyOfFinitePresentation_over_pullback_obj_hom (q i₀) Pk
  obtain ⟨i, a, v, hv⟩ := IsLimit.exists_isClosedImmersion_at_stage
    (D := D) (i := i₀) (A := (Over.pullback (q i₀)).obj Xk)
    (B := (Over.pullback (q i₀)).obj Pk)
    (hDaff := CommRingCat.isAffineHom_specAdjoinFinsetDiagram_map (.of k) K)
    (hDcompact := CommRingCat.compactSpace_specAdjoinFinsetDiagram_obj (.of k) K)
    (hDqs := CommRingCat.quasiSeparatedSpace_specAdjoinFinsetDiagram_obj (.of k) K)
    (hAqc := TauCeti.AlgebraicGeometry.quasiCompact_over_pullback_obj_hom (q i₀) Xk)
    (hAqs := TauCeti.AlgebraicGeometry.quasiSeparated_over_pullback_obj_hom (q i₀) Xk)
    (hBqc := TauCeti.AlgebraicGeometry.quasiCompact_over_pullback_obj_hom (q i₀) Pk)
    (hBqs := TauCeti.AlgebraicGeometry.quasiSeparated_over_pullback_obj_hom (q i₀) Pk)
    (hAft := hXft) (hBfp := hPstage) hc u hu
  have hstage : D.map a ≫ q i₀ = q i :=
    CommRingCat.specAdjoinFinsetDiagram_map_comp_algebraMap (.of k) K a
  obtain ⟨v', hv'⟩ :=
    (MorphismProperty.exists_overPullback_comp_iff (@IsClosedImmersion) hstage).2 ⟨v, hv⟩
  exact ⟨i.unop, isProjectiveOver_of_closedImmersion_to_projectivePullback
    (R := Algebra.adjoin k (i.unop : Set K)) Xk.hom n v' hv'⟩

/-- If a field extension makes a scheme projective, some finite field extension does. -/
theorem exists_isProjectiveOver_finiteExtension
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [Y.IsProjectiveOver K] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K)) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : Module.Finite k F)
      (Z : Scheme.{u}) (_ : Z.Over (Spec (.of F))) (ρ : Z ⟶ X),
      IsPullback ρ (Z ↘ Spec (.of F)) (X ↘ Spec (.of k))
        (Spec.algebraMap k F) ∧ Z.IsProjectiveOver F := by
  obtain ⟨s, hs⟩ := exists_isProjectiveOver_adjoinFinset h
  let R := Algebra.adjoin k (s : Set K)
  let q := Spec.algebraMap k R
  let Y' := pullback (X ↘ Spec (.of k)) q
  let : Y'.Over (Spec (.of R)) := ⟨pullback.snd _ _⟩
  have : Y'.IsProjectiveOver R := hs
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let F := R ⧸ m
  let : Field F := Ideal.Quotient.field m
  have : Algebra.FiniteType k R :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨s, rfl⟩
  have : Algebra.FiniteType k F :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m)
      (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k F := finite_of_finite_type_of_isJacobsonRing k F
  let r := Spec.algebraMap R F
  let Z := pullback (Y' ↘ Spec (.of R)) r
  let : Z.Over (Spec (.of F)) := ⟨pullback.snd _ _⟩
  have hz := IsPullback.of_hasPullback (Y' ↘ Spec (.of R)) r
  have heq : r ≫ q = Spec.algebraMap k F := Spec.algebraMap_comp_algebraMap k R F
  refine ⟨F, inferInstance, inferInstance, inferInstance, Z, inferInstance,
    pullback.fst _ _ ≫ pullback.fst _ _, ?_, IsProjectiveOver.of_isPullback hz⟩
  rw [← heq]
  exact hz.paste_horiz (IsPullback.of_hasPullback (X ↘ Spec (.of k)) q)

/-- An algebraic extension that makes a scheme projective contains a finite intermediate
field that already makes it projective. -/
theorem exists_isProjectiveOver_intermediateField
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
    [Y.IsProjectiveOver K] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K)) :
    ∃ (E : IntermediateField k K), Module.Finite k E ∧
      let Z := pullback (X ↘ Spec (.of k)) (Spec.algebraMap k E)
      let : Z.Over (Spec (.of E)) := ⟨pullback.snd _ _⟩
      Z.IsProjectiveOver E := by
  obtain ⟨s, hs⟩ := exists_isProjectiveOver_adjoinFinset h
  let R := Algebra.adjoin k (s : Set K)
  have : Algebra.IsAlgebraic k R := Algebra.IsAlgebraic.of_injective R.val Subtype.val_injective
  let E := Algebra.IsAlgebraic.toIntermediateField R
  have : Finite (s : Set K) := s.finite_toSet
  have hE : E = IntermediateField.adjoin k (s : Set K) :=
    IntermediateField.toSubalgebra_injective (IntermediateField.adjoin_toSubalgebra _).symm
  refine ⟨E, ?_, hs⟩
  rw [hE]
  infer_instance

end AlgebraicGeometry.Scheme
