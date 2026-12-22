/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom

/-!
# Weierstrass equations of elliptic curves over an affine cover

An elliptic curve `E` over a scheme `S` has a Weierstrass equation Zariski-locally on `S`. If `S`
is quasi-compact, finitely many charts suffice, and their equations assemble to a single Weierstrass
equation over the product of the coefficient rings. So there is a surjective étale morphism
`q : T ⟶ S` from an affine scheme such that the base change of `E` to `T` is the projective model of
an elliptic Weierstrass curve over the ring of `T`, with zero section the point at infinity
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_projModel`). This is the refinement
used to descend elliptic curves along quasi-compact covers.

The scheme `T` is the disjoint union of the bases of the charts. Finite coproducts of schemes are
universal, so the projective model over `T`, and the base change of `E` to `T`, are both the
disjoint union of the projective models of the charts.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_projModel`: an elliptic curve over
  a quasi-compact scheme has a global Weierstrass equation over an affine étale cover.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry

-- Finite coproducts of schemes are stable under base change, in terms of cofans.
private theorem nonempty_isColimit_cofan {ι : Type u} [Finite ι] {T X : Scheme.{u}}
    {Y Z : ι → Scheme.{u}} {i : ∀ a, Y a ⟶ T} (hi : IsColimit (Cofan.mk T i)) {f : X ⟶ T}
    {k : ∀ a, Z a ⟶ X} {g : ∀ a, Z a ⟶ Y a} (h : ∀ a, IsPullback (k a) (g a) f (i a)) :
    Nonempty (IsColimit (Cofan.mk X k)) :=
  FinitaryPreExtensive.isUniversal_finiteCoproducts hi (Cofan.mk X k)
    (Discrete.natTrans fun a ↦ g a.as) f (by ext a; exact (h a.as).w.symm)
    (.of_discrete _) fun a ↦ h a.as

-- A morphism `f : X ⟶ T` to a finite coproduct is the base change of `π` along `q : T ⟶ S` if it
-- is so on every summand.
private theorem isPullback_of_cofan {ι : Type u} [Finite ι] {S E T X : Scheme.{u}}
    {Y Z : ι → Scheme.{u}} {i : ∀ a, Y a ⟶ T} (hi : IsColimit (Cofan.mk T i)) {f : X ⟶ T}
    {k : ∀ a, Z a ⟶ X} {g : ∀ a, Z a ⟶ Y a} (h : ∀ a, IsPullback (k a) (g a) f (i a))
    {π : E ⟶ S} {q : T ⟶ S} {κ : X ⟶ E} (hκ : κ ≫ π = f ≫ q)
    (h' : ∀ a, IsPullback (k a ≫ κ) (g a) π (i a ≫ q)) : IsPullback κ f π q := by
  obtain ⟨hX⟩ := nonempty_isColimit_cofan hi h
  -- the summands of `X` are also those of the pullback of `π` along `q`
  have hP (a : ι) : IsPullback (k a ≫ pullback.lift κ f hκ) (g a) (pullback.snd π q) (i a) :=
    .of_right (by simpa using h' a) (by simpa using (h a).w) (.of_hasPullback π q)
  obtain ⟨hP⟩ := nonempty_isColimit_cofan hi hP
  have : pullback.lift κ f hκ = (hX.coconePointUniqueUpToIso hP).hom :=
    hX.hom_ext fun a ↦ (hX.comp_coconePointUniqueUpToIso_hom hP a).symm
  have : IsIso (pullback.lift κ f hκ) := this ▸ inferInstance
  exact .of_iso_pullback ⟨hκ⟩ (asIso (pullback.lift κ f hκ)) (by simp) (by simp)

-- `Spec` of a finite product of rings is the coproduct of the spectra, along the projections.
private theorem nonempty_isColimit_cofan_specMap_evalRingHom {ι : Type u} [Finite ι]
    (R : ι → CommRingCat.{u}) :
    Nonempty (IsColimit (Cofan.mk (Spec (.of (Π i, R i))) fun i ↦
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ R i) i)))) := by
  refine ⟨(coproductIsCoproduct fun i ↦ Spec (R i)).ofIsoColimit
    (Cofan.ext (asIso (sigmaSpec R)) fun i ↦ ?_)⟩
  exact ι_sigmaSpec R i

-- A Weierstrass curve over a product of rings is elliptic if its components are.
private theorem isElliptic_of_forall_map_evalRingHom {ι : Type u} {R : ι → Type u}
    [∀ i, CommRing (R i)] {W : WeierstrassCurve (Π i, R i)}
    (h : ∀ i, (W.map (Pi.evalRingHom R i)).IsElliptic) : W.IsElliptic :=
  (isElliptic_iff _).mpr (Pi.isUnit_iff.mpr fun i ↦ by
    have := (W.map (Pi.evalRingHom R i)).isUnit_Δ
    rwa [map_Δ] at this)

/-- **Weierstrass equations over an affine cover.** Let `E` be an elliptic curve over a
quasi-compact scheme `S`. There is a surjective étale morphism `q : Spec B ⟶ S` such that the base
change of `E` to `Spec B` is the projective model of an elliptic Weierstrass curve `W` over `B`,
through a morphism `κ : projModel W ⟶ E` carrying the point at infinity to the zero section. -/
theorem EllipticCurveGeom.exists_isPullback_projModel {S : Scheme.{u}} [CompactSpace S]
    (E : EllipticCurveGeom S) :
    ∃ (B : Type u) (_ : CommRing B) (q : Spec (.of B) ⟶ S) (W : WeierstrassCurve B)
      (κ : W.projModel ⟶ E.carrier), Surjective q ∧ Etale q ∧ W.IsElliptic ∧
        IsPullback κ W.projModelOver E.structureMap q ∧ W.projModelZero ≫ κ = q ≫ E.zero := by
  obtain ⟨A⟩ := E.localModel
  -- finitely many charts cover the base
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i ↦ ((A.chart i).baseMap.opensRange : Set S))
    (fun i ↦ (A.chart i).baseMap.opensRange.isOpen) fun s _ ↦ by simpa using A.covers s
  let c (i : t) := A.chart i
  let R (i : t) : CommRingCat.{u} := (c i).ring
  let W : WeierstrassCurve (Π i, R i) := ⟨fun i ↦ (c i).equation.a₁, fun i ↦ (c i).equation.a₂,
    fun i ↦ (c i).equation.a₃, fun i ↦ (c i).equation.a₄, fun i ↦ (c i).equation.a₆⟩
  have hW (i : t) : (1 : VariableChange (R i)) • W.map (Pi.evalRingHom (fun i ↦ R i) i) =
      (c i).equation := by
    rw [one_smul]
    rfl
  let j (i : t) : Spec (R i) ⟶ Spec (.of (Π i, R i)) :=
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ R i) i))
  let q₀ (i : t) : Spec (R i) ⟶ S := (c i).baseIso.inv ≫ (c i).baseMap
  let q : Spec (.of (Π i, R i)) ⟶ S := inv (sigmaSpec R) ≫ Sigma.desc q₀
  have hjq (i : t) : j i ≫ q = q₀ i := by
    have h : Sigma.ι (fun i ↦ Spec (R i)) i ≫ sigmaSpec R = j i := ι_sigmaSpec R i
    rw [← h, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  obtain ⟨hj⟩ := nonempty_isColimit_cofan_specMap_evalRingHom R
  have hk (i : t) := isPullback_projModelHom _ _ (hW i)
  obtain ⟨hk'⟩ := nonempty_isColimit_cofan hj hk
  let κ : W.projModel ⟶ E.carrier :=
    Cofan.IsColimit.desc hk' fun i ↦ (c i).modelIso.inv ≫ (c i).toTotal
  have hκ (i : t) : projModelHom _ _ (hW i) ≫ κ = (c i).modelIso.inv ≫ (c i).toTotal :=
    Cofan.IsColimit.fac hk' _ i
  have hκq : κ ≫ E.structureMap = W.projModelOver ≫ q :=
    Cofan.IsColimit.hom_ext hk' _ _ fun i ↦ calc
      _ = (projModelHom _ _ (hW i) ≫ κ) ≫ E.structureMap := (Category.assoc _ _ _).symm
      _ = (c i).equation.projModelOver ≫ j i ≫ q := by
        rw [hκ, hjq, (c i).isPullback_modelIso_inv_toTotal.w]
      _ = _ := (projModelHom_projModelOver_assoc _ _ (hW i) q).symm
  refine ⟨Π i, R i, inferInstance, q, W, κ, ⟨fun s ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, x, rfl⟩ : ∃ i ∈ t, ∃ x, (A.chart i).baseMap x = s := by
      simpa using ht (Set.mem_univ s)
    refine ⟨j ⟨i, hi⟩ ((A.chart i).baseIso.hom x), ?_⟩
    rw [← Scheme.Hom.comp_apply, hjq, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  · have : IsZariskiLocalAtSource (@Etale.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
    have : Etale (Sigma.desc q₀) := IsZariskiLocalAtSource.sigmaDesc fun i ↦ inferInstance
    infer_instance
  · exact isElliptic_of_forall_map_evalRingHom fun i ↦ (c i).equation_elliptic
  · refine isPullback_of_cofan hj hk hκq fun i ↦ ?_
    rw [hκ, hjq]
    exact (c i).isPullback_modelIso_inv_toTotal
  · refine Cofan.IsColimit.hom_ext hj _ _ fun i ↦ calc
      _ = (c i).equation.projModelZero ≫ projModelHom _ _ (hW i) ≫ κ :=
        (projModelZero_projModelHom_assoc _ _ (hW i) κ).symm
      _ = j i ≫ q ≫ E.zero := by
        rw [hκ, (c i).projModelZero_modelIso_inv_toTotal, reassoc_of% hjq]

end TauCeti.AlgebraicGeometry
