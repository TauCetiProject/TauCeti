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
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Field.Defs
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
      let P := Proj.toSpecCoeff (homogeneousSubmodule k (Fin (n + 2) → k))
      ∃ j : (Over.pullback p).obj (Over.mk (X ↘ Spec (.of k))) ⟶
        (Over.pullback p).obj (Over.mk P), IsClosedImmersion j.left := by
  classical
  let Xk := Over.mk (X ↘ Spec (.of k))
  let p := Spec.algebraMap k K
  obtain ⟨n, j, hj, hjK⟩ := IsProjectiveOver.exists_isClosedImmersion_pi (R := K) (X := Y)
  let N := Fin (n + 2) → k
  let Pk := Over.mk (Proj.toSpecCoeff (homogeneousSubmodule k N))
  let e := (Pi.basisFun K (Fin (n + 2))).tensorPiEquiv k
  let j' := j ≫ (Proj.symmetricAlgebraMapIso K e).hom ≫
    (Proj.symmetricAlgebraBaseChangeIso k K N).hom
  have hj' : j' ≫ pullback.snd Pk.hom p = Y ↘ Spec (.of K) := by
    have hjOver : j ≫ projToSpec K (Fin (n + 2) → K) = Y ↘ Spec (.of K) := by
      simpa only [over_eq_projToSpec] using hjK.comp_over
    simp only [j', Category.assoc, Pk, p, Over.mk_hom, Proj.symmetricAlgebraBaseChangeIso_hom_snd,
      Proj.toSpecCoeff_homogeneousSubmodule]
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
         let P := Proj.toSpecCoeff (homogeneousSubmodule k (Fin (n + 2) → k))
         (Over.pullback q).obj (Over.mk f) ⟶ (Over.pullback q).obj (Over.mk P))
    (hj : IsClosedImmersion j.left) :
    let q := Spec.algebraMap k R
    let : (pullback f q : Scheme).Over (Spec (.of R)) := ⟨pullback.snd _ _⟩
    (pullback f q : Scheme).IsProjectiveOver R := by
  let N := Fin (n + 2) → k
  let P := Over.mk (Proj.toSpecCoeff (homogeneousSubmodule k N))
  let q := Spec.algebraMap k R
  let U := (Over.pullback q).obj (Over.mk f)
  let V := (Over.pullback q).obj P
  let : U.left.Over (Spec (.of R)) := ⟨U.hom⟩
  let : V.left.Over (Spec (.of R)) := ⟨V.hom⟩
  let : P.left.Over (Spec (.of k)) := ⟨P.hom⟩
  have : P.left.IsProjectiveOver k := by
    refine ⟨⟨N, inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance, ⟨?_⟩⟩⟩
    rw [Category.id_comp, over_eq_projToSpec]
    exact (Proj.toSpecCoeff_homogeneousSubmodule k N).symm
  have hV : V.left.IsProjectiveOver R :=
    isProjectiveOver_of_isPullback (R := k) (S := R) (X := P.left) (Y := V.left)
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
  let D := CommRingCat.subalgebraDiagram (.of k) K
  let c := CommRingCat.subalgebraCone (.of k) K
  have hc : IsLimit c := CommRingCat.isLimitSubalgebraCone (.of k) K
  have : ∀ {i j : (Finset K)ᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a) :=
    fun _ ↦ inferInstanceAs (IsAffineHom (Spec.map _))
  have : ∀ i : (Finset K)ᵒᵖ, CompactSpace (D.obj i) := fun _ ↦
    inferInstanceAs (CompactSpace (Spec _))
  have : ∀ i : (Finset K)ᵒᵖ, QuasiSeparatedSpace (D.obj i) := fun _ ↦
    inferInstanceAs (QuasiSeparatedSpace (Spec _))
  let q := (CommRingCat.stageStructureMaps (.of k) K).app
  let i₀ : (Finset K)ᵒᵖ := op ∅
  -- View the embedding over `K` as a limit pullback of the schemes at the empty stage.
  obtain ⟨n, u', hu'⟩ := exists_closedImmersion_into_pullback_projectiveSpace h
  let N := Fin (n + 2) → k
  let Pk := Over.mk (Proj.toSpecCoeff (homogeneousSubmodule k N))
  let E := Over.pullbackCompIsoOfEq (CommRingCat.subalgebraCone_fac (.of k) K i₀)
  let u := E.hom.app Xk ≫ u' ≫ E.inv.app Pk
  have hu : IsClosedImmersion u.left :=
    MorphismProperty.over_iso_comp (@IsClosedImmersion) (E.app Xk) (E.app Pk) u' hu'
  -- Descend the embedding to a finite stage and identify its projective target.
  have hPproper : IsProper Pk.hom := by
    simpa only [Pk, Over.mk_hom, Proj.toSpecCoeff_homogeneousSubmodule] using
      (inferInstance : IsProper (projToSpec k N))
  have hPfp : LocallyOfFinitePresentation Pk.hom :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance
  obtain ⟨i, a, v, hv⟩ := hc.exists_isClosedImmersion_at_stage u hu
  have hstage : D.map a ≫ q i₀ = q i :=
    ((CommRingCat.stageStructureMaps (.of k) K).naturality a).trans (Category.comp_id _)
  let E' := (Over.pullbackCompIsoOfEq hstage).symm
  let v' := E'.hom.app Xk ≫ v ≫ E'.inv.app Pk
  have hv' : IsClosedImmersion v'.left :=
    MorphismProperty.over_iso_comp (@IsClosedImmersion) (E'.app Xk) (E'.app Pk) v hv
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
  have heq : r ≫ q = Spec.algebraMap k F := by
    simp only [r, q, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq k R F]
  refine ⟨F, inferInstance, inferInstance, inferInstance, Z, inferInstance,
    pullback.fst _ _ ≫ pullback.fst _ _, ?_, isProjectiveOver_of_isPullback hz⟩
  rw [← heq]
  exact hz.paste_horiz (IsPullback.of_hasPullback (X ↘ Spec (.of k)) q)

end AlgebraicGeometry.Scheme
