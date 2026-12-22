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
      (c i).equation := one_smul _ _
  let j (i : t) : Spec (R i) ⟶ Spec (.of (Π i, R i)) :=
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ R i) i))
  let q₀ (i : t) : Spec (R i) ⟶ S := (c i).baseIso.inv ≫ (c i).baseMap
  let q : Spec (.of (Π i, R i)) ⟶ S := inv (sigmaSpec R) ≫ Sigma.desc q₀
  have hjq (i : t) : j i ≫ q = q₀ i := by
    have h : Sigma.ι (fun i ↦ Spec (R i)) i ≫ sigmaSpec R = j i := ι_sigmaSpec R i
    rw [← h, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  -- finite coproducts of schemes are universal
  obtain ⟨hj⟩ := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk _ j)).mpr
    (inferInstanceAs (IsIso (sigmaSpec R)))
  have hu := FinitaryPreExtensive.isUniversal_finiteCoproducts hj
  have hk (i : t) := isPullback_projModelHom _ _ (hW i)
  obtain ⟨hk'⟩ := hu.nonempty_isColimit_of_isPullback_left j (𝟙 _) W.projModelOver _ _ hk
    (.id_horiz _) (Cofan.mk _ fun i ↦ projModelHom _ _ (hW i)) (.refl _)
  let κ : W.projModel ⟶ E.carrier :=
    Cofan.IsColimit.desc hk' fun i ↦ (c i).modelIso.inv ≫ (c i).toTotal
  have hκ (i : t) : projModelHom _ _ (hW i) ≫ κ = (c i).modelIso.inv ≫ (c i).toTotal :=
    Cofan.IsColimit.fac hk' _ i
  refine ⟨Π i, R i, inferInstance, q, W, κ, ⟨fun s ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, x, rfl⟩ : ∃ i ∈ t, ∃ x, (A.chart i).baseMap x = s := by
      simpa using ht (Set.mem_univ s)
    refine ⟨j ⟨i, hi⟩ ((A.chart i).baseIso.hom x), ?_⟩
    rw [← Scheme.Hom.comp_apply, hjq, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  · have : IsZariskiLocalAtSource (@Etale.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
    have : Etale (Sigma.desc q₀) := IsZariskiLocalAtSource.sigmaDesc fun i ↦ inferInstance
    infer_instance
  · exact isElliptic_of_forall_map_evalRingHom fun i ↦ (c i).equation_elliptic
  · have hπ : W.projModelOver =
        Cofan.IsColimit.desc hk' fun i ↦ (c i).equation.projModelOver ≫ j i :=
      Cofan.IsColimit.hom_ext hk' _ _ fun i ↦ by rw [Cofan.IsColimit.fac]; exact (hk i).w
    rw [hπ]
    exact hu.isPullback_of_isColimit_left q₀ q E.structureMap _ _
      (fun i ↦ (c i).isPullback_modelIso_inv_toTotal) hk' hjq
  · refine Cofan.IsColimit.hom_ext hj _ _ fun i ↦ calc
      _ = (c i).equation.projModelZero ≫ projModelHom _ _ (hW i) ≫ κ :=
        (projModelZero_projModelHom_assoc _ _ (hW i) κ).symm
      _ = j i ≫ q ≫ E.zero := by
        rw [hκ, (c i).projModelZero_modelIso_inv_toTotal, reassoc_of% hjq]

end TauCeti.AlgebraicGeometry
