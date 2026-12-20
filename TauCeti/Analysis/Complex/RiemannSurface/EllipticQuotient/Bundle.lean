/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Covering.AutomorphyBundle.Exactness
public import TauCeti.Algebra.Group.AutomorphyFactor.ZPowers
import TauCeti.Geometry.Manifold.GroupAction.AutomorphyFactor
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Fiber
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Operations
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Pullback.Basic

/-!
# Equivariant holomorphic bundles on the multiplicative elliptic curve

For a complex unit `q : ℂˣ` of infinite order with discrete `Subgroup.zpowers q` (in particular
whenever `‖(q : ℂ)‖ < 1`), this file constructs the holomorphic vector bundle `qBundle q hq B hB`
on `E_q = ℂˣ ⧸ Subgroup.zpowers q` attached to a holomorphic invertible matrix
`B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ` via `(z, v) ∼ (qz, B(z)v)`. It identifies holomorphic
sections and morphisms with equivariant holomorphic data upstairs, classifies isomorphisms by
holomorphic gauge equivalence, gives tensor/dual/determinant comparisons, descends fibrewise
exactness, and compares the generator reversal `q ↦ q⁻¹` with `z ↦ (B (q⁻¹ * z))⁻¹`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations* (2003), §§1.2, 2.3.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations* (2007),
  Theorem 3.8 and the construction of the associated bundle.
-/

public section

open Bundle CategoryTheory
open TauCeti (ContMDiffFiniteRankBundleCore FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped ContDiff Manifold MonoidalCategory

namespace TauCeti.RiemannSurface.EllipticQuotient

variable (q : ℂˣ) [DiscreteTopology (Subgroup.zpowers q)]

/-- The quotient projection `ℂˣ → ℂˣ ⧸ Subgroup.zpowers q` is a quotient covering map. -/
theorem isQuotientCoveringMap_quotientMk :
    IsQuotientCoveringMap (QuotientGroup.mk (s := Subgroup.zpowers q)) (Subgroup.zpowers q) :=
  Subgroup.isQuotientCoveringMap_of_comm _ (isDiscrete_iff_discreteTopology.mpr inferInstance)

private theorem automorphyContMDiffCore_eq {r : ℕ}
    {J K : AutomorphyFactor (Subgroup.zpowers q) ℂˣ ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ}
    (hJK : J = K) (hJ) (hK) :
    (isQuotientCoveringMap_quotientMk q).automorphyContMDiffCore 𝓘(ℂ) ω J
      (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk hJ =
    (isQuotientCoveringMap_quotientMk q).automorphyContMDiffCore 𝓘(ℂ) ω K
      (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk hK := by
  subst hJK; rfl

local instance : ContMDiffConstSMul 𝓘(ℂ) ω (Subgroup.zpowers q) ℂˣ :=
    (isQuotientCoveringMap_quotientMk q).contMDiffConstSMul
      (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk

/-- Holomorphy of `B` implies holomorphy of every component of `AutomorphyFactor.ofZPowers hq B`. -/
theorem contMDiff_ofZPowers (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    ∀ g, ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω
      fun z ↦ (AutomorphyFactor.ofZPowers hq B g z).val := by
  exact AutomorphyFactor.contMDiff_ofZPowers hq B hB

/-- The holomorphic finite-rank vector bundle `V_B` on `ℂˣ ⧸ Subgroup.zpowers q` attached to `B`. -/
@[expose]
noncomputable def qBundle (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    ContMDiffFiniteRankBundleCore 𝓘(ℂ) ω (ℂˣ ⧸ Subgroup.zpowers q) :=
  (isQuotientCoveringMap_quotientMk q).automorphyContMDiffCore 𝓘(ℂ) ω
    (AutomorphyFactor.ofZPowers hq B) (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
    (contMDiff_ofZPowers q hq B hB)

theorem qBundle_def (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    qBundle q hq B hB =
  (isQuotientCoveringMap_quotientMk q).automorphyContMDiffCore 𝓘(ℂ) ω
    (AutomorphyFactor.ofZPowers hq B) (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
    (contMDiff_ofZPowers q hq B hB) := rfl

/-- Arbitrary sections of `qBundle q hq B hB` correspond to `s` with `s (q * z) = (B z).val (s z)`.
See `contMDiff_qBundle_section_iff` for the holomorphic case. -/
noncomputable def qBundleSectionEquiv (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    (∀ x, (qBundle q hq B hB).toCore.core.Fiber x) ≃
      {s : ℂˣ → Fin r → ℂ // ∀ z : ℂˣ, s (q * z) = (B z).val (s z)} :=
  ((isQuotientCoveringMap_quotientMk q).automorphySectionEquiv (AutomorphyFactor.ofZPowers hq B)
      (fun g ↦ (contMDiff_ofZPowers q hq B hB g).continuous)).toEquiv.trans <|
    Equiv.subtypeEquivRight fun _ ↦ AutomorphyFactor.mem_sections_ofZPowers_iff hq B

@[simp] theorem qBundleSectionEquiv_apply_coe (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (σ : ∀ x, (qBundle q hq B hB).toCore.core.Fiber x) (z : ℂˣ) :
    (qBundleSectionEquiv q hq B hB σ).val z =
      ((((isQuotientCoveringMap_quotientMk q).automorphyCore (AutomorphyFactor.ofZPowers hq B)
        (fun g ↦ (contMDiff_ofZPowers q hq B hB g).continuous)).localTriv z)
          ⟨QuotientGroup.mk z, σ (QuotientGroup.mk z)⟩).2 :=
  (isQuotientCoveringMap_quotientMk q).automorphySectionEquiv_apply_coe
    (AutomorphyFactor.ofZPowers hq B) (fun g ↦ (contMDiff_ofZPowers q hq B hB g).continuous) σ z

@[simp] theorem qBundleSectionEquiv_symm_apply (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (f : {s : ℂˣ → Fin r → ℂ // ∀ z : ℂˣ, s (q * z) = (B z).val (s z)})
    (x : ℂˣ ⧸ Subgroup.zpowers q) :
    (qBundleSectionEquiv q hq B hB).symm f x =
      f.val (Function.surjInv (isQuotientCoveringMap_quotientMk q).surjective x) := by
  erw [qBundleSectionEquiv, Equiv.symm_trans_apply, LinearEquiv.coe_toEquiv_symm,
    IsQuotientCoveringMap.automorphySectionEquiv_symm_apply,
    IsQuotientCoveringMap.automorphyCore_indexAt]
  rfl

/-- A section of `qBundle q hq B hB` is holomorphic iff its equivariant lift is holomorphic. -/
theorem contMDiff_qBundle_section_iff (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    {σ : ∀ x, (qBundle q hq B hB).toCore.core.Fiber x} :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, Fin (qBundle q hq B hB).toCore.rank → ℂ)) ω
        (fun x ↦ TotalSpace.mk' (Fin (qBundle q hq B hB).toCore.rank → ℂ) x (σ x)) ↔
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin r → ℂ) ω (qBundleSectionEquiv q hq B hB σ).val := by
  let hp := isQuotientCoveringMap_quotientMk q
  let hJ := contMDiff_ofZPowers q hq B hB
  have := hp.isContMDiff_automorphyCore (AutomorphyFactor.ofZPowers hq B)
    (fun g ↦ (hJ g).continuous) (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk hJ
  exact hp.contMDiff_section_automorphyFiniteRankCore_iff (IE := 𝓘(ℂ)) (IB := 𝓘(ℂ)) (n := ω)
    (AutomorphyFactor.ofZPowers hq B) (fun g ↦ (hJ g).continuous)
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk le_rfl

/-- Holomorphic morphisms correspond to holomorphic operator families intertwining `B` and `C`. -/
noncomputable def qBundleHomEquiv (hq : ¬ IsOfFinOrder q) {r s : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val) :
    (qBundle q hq B hB ⟶ qBundle q hq C hC) ≃
      {H : ℂˣ → (Fin r → ℂ) →L[ℂ] Fin s → ℂ //
        ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin s → ℂ) ω H ∧
        ∀ z : ℂˣ, (H (q * z)).comp (B z).val = (C z).val.comp (H z)} :=
  ((isQuotientCoveringMap_quotientMk q).automorphyContMDiffHomEquiv 𝓘(ℂ) ω
      (AutomorphyFactor.ofZPowers hq B) (AutomorphyFactor.ofZPowers hq C)
      (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
      (contMDiff_ofZPowers q hq B hB) (contMDiff_ofZPowers q hq C hC)).trans <|
    Equiv.subtypeEquivRight fun H ↦ and_congr_right fun _ ↦ by
      simpa only [AutomorphyFactor.ofZPowers_gen, smul_eq_mul] using
        AutomorphyFactor.forall_zpowers_comp_eq_iff
          (AutomorphyFactor.ofZPowers hq B) (AutomorphyFactor.ofZPowers hq C) H

/-- `qBundleHomEquiv` agrees with `automorphyHomEquiv` on the underlying operator family. -/
@[simp] theorem qBundleHomEquiv_apply_coe (hq : ¬ IsOfFinOrder q) {r s : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val)
    (a : qBundle q hq B hB ⟶ qBundle q hq C hC) :
    (qBundleHomEquiv q hq B C hB hC a).val =
      ((isQuotientCoveringMap_quotientMk q).automorphyHomEquiv
        (AutomorphyFactor.ofZPowers hq B) (fun g ↦ (contMDiff_ofZPowers q hq B hB g).continuous)
        (AutomorphyFactor.ofZPowers hq C) (fun g ↦ (contMDiff_ofZPowers q hq C hC g).continuous)
        a.toHom).val :=
  (isQuotientCoveringMap_quotientMk q).automorphyContMDiffHomEquiv_apply_coe 𝓘(ℂ) ω
    (AutomorphyFactor.ofZPowers hq B) (AutomorphyFactor.ofZPowers hq C)
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
    (contMDiff_ofZPowers q hq B hB) (contMDiff_ofZPowers q hq C hC) a

@[simp] theorem qBundleHomEquiv_symm_apply (hq : ¬ IsOfFinOrder q) {r s : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val)
    (F : {H : ℂˣ → (Fin r → ℂ) →L[ℂ] Fin s → ℂ //
        ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin s → ℂ) ω H ∧
        ∀ z : ℂˣ, (H (q * z)).comp (B z).val = (C z).val.comp (H z)})
    (x : ℂˣ ⧸ Subgroup.zpowers q) :
    ((qBundleHomEquiv q hq B C hB hC).symm F).toHom.fiberMap x =
      F.val (Function.surjInv (isQuotientCoveringMap_quotientMk q).surjective x) := by
  erw [qBundleHomEquiv, Equiv.symm_trans_apply,
    IsQuotientCoveringMap.automorphyContMDiffHomEquiv_symm_apply_toHom,
    IsQuotientCoveringMap.automorphyHomEquiv_symm_apply_fiberMap]
  rfl

@[simp↓] theorem qBundleHomEquiv_id (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    (qBundleHomEquiv q hq B B hB hB (𝟙 _)).val = fun _ ↦ ContinuousLinearMap.id ℂ _ := by
  rw [qBundleHomEquiv_apply_coe]
  exact (isQuotientCoveringMap_quotientMk q).automorphyHomEquiv_id _ _

@[simp] theorem qBundleHomEquiv_comp (hq : ¬ IsOfFinOrder q) {r s t : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val)
    (D : ℂˣ → ((Fin t → ℂ) →L[ℂ] Fin t → ℂ)ˣ)
    (hD : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin t → ℂ) →L[ℂ] Fin t → ℂ) ω fun z ↦ (D z).val)
    (a : qBundle q hq B hB ⟶ qBundle q hq C hC) (b : qBundle q hq C hC ⟶ qBundle q hq D hD)
    (z : ℂˣ) :
    (qBundleHomEquiv q hq B D hB hD (a ≫ b)).val z =
      ((qBundleHomEquiv q hq C D hC hD b).val z).comp
        ((qBundleHomEquiv q hq B C hB hC a).val z) := by
  simp only [qBundleHomEquiv_apply_coe]
  exact (isQuotientCoveringMap_quotientMk q).automorphyHomEquiv_comp _ _ _ _ a.toHom b.toHom z

/-- A holomorphic gauge `u` gives an isomorphism `V_B ≅ V_{z ↦ u (q * z) * B z * (u z)⁻¹}`. -/
noncomputable def qBundleGaugeIso (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (u : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (u z).val) :
    qBundle q hq B hB ≅ qBundle q hq (fun z ↦ u (q * z) * B z * (u z)⁻¹)
      (((hu.comp (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω)
          (⟨q, Subgroup.mem_zpowers q⟩ : Subgroup.zpowers q))).clm_comp hB).clm_comp
        hu.units_inv_pi) :=
  let hp := isQuotientCoveringMap_quotientMk q
  hp.automorphyChangeFrameIso (AutomorphyFactor.ofZPowers hq B)
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk (contMDiff_ofZPowers q hq B hB) u hu ≪≫
    eqToIso (automorphyContMDiffCore_eq q (AutomorphyFactor.ofZPowers_changeFrame hq B u)
      (AutomorphyFactor.contMDiff_changeFrame (AutomorphyFactor.ofZPowers hq B)
         (contMDiff_ofZPowers q hq B hB) u hu) _)

private theorem changeFrameIso_hom_of_eq {r : ℕ}
    (J K : AutomorphyFactor (Subgroup.zpowers q) ℂˣ ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hJ : ∀ g, ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (J g z).val)
    (hK : ∀ g, ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (K g z).val)
    (u : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (u z).val)
    (e : J.changeFrame u = K) :
    let hp := isQuotientCoveringMap_quotientMk q
    (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous) K (fun g ↦ (hK g).continuous)
      ((hp.automorphyChangeFrameIso J (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk hJ u hu ≪≫
        eqToIso (automorphyContMDiffCore_eq q e
          (J.contMDiff_changeFrame hJ u hu) hK)).hom.toHom)).val = fun z ↦ (u z).val := by
  subst K
  dsimp only
  rw [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact (isQuotientCoveringMap_quotientMk q).automorphyChangeFrameIso_hom J
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk hJ u hu

@[simp↓] theorem qBundleHomEquiv_gaugeIso_hom (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (u : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (u z).val) :
    (qBundleHomEquiv q hq B _ hB _ (qBundleGaugeIso q hq B hB u hu).hom).val =
      fun z ↦ (u z).val := by
  rw [qBundleHomEquiv_apply_coe]
  refine changeFrameIso_hom_of_eq q _ _ (contMDiff_ofZPowers q hq B hB)
    (contMDiff_ofZPowers q hq _ ?_) u hu (AutomorphyFactor.ofZPowers_changeFrame hq B u)
  exact ((hu.comp (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω)
    (⟨q, Subgroup.mem_zpowers q⟩ : Subgroup.zpowers q))).clm_comp hB).clm_comp hu.units_inv_pi

/-- Two rank-`r` bundles `V_B` and `V_C` are isomorphic iff `B` and `C` are holomorphically
gauge-equivalent. -/
theorem nonempty_qBundle_iso_iff (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B C : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (C z).val) :
    Nonempty (qBundle q hq B hB ≅ qBundle q hq C hC) ↔
      ∃ u : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ,
        (ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (u z).val) ∧
        ∀ z : ℂˣ, C z = u (q * z) * B z * (u z)⁻¹ := by
  rw [qBundle_def, qBundle_def]
  rw [(isQuotientCoveringMap_quotientMk q).nonempty_automorphyContMDiffCore_iso_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [AutomorphyFactor.ofZPowers_changeFrame, AutomorphyFactor.eq_ofZPowers_iff]
  simp only [AutomorphyFactor.ofZPowers_gen, smul_eq_mul]

/-- Canonical holomorphic isomorphism `V_B ⊗ V_C ≅ V_{B ⊗ C}`. -/
noncomputable def qBundleTensorIso (hq : ¬ IsOfFinOrder q) {r s : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val) :
    qBundle q hq B hB ⊗ qBundle q hq C hC ≅
      qBundle q hq (fun z ↦ (AutomorphyFactor.ofZPowers hq B).tensor
          (AutomorphyFactor.ofZPowers hq C) ⟨q, Subgroup.mem_zpowers q⟩ z)
        ((AutomorphyFactor.contMDiff_tensor _ _ (contMDiff_ofZPowers q hq B hB)
          (contMDiff_ofZPowers q hq C hC)) ⟨q, Subgroup.mem_zpowers q⟩) :=
  (isQuotientCoveringMap_quotientMk q).automorphyContMDiffCoreTensorIso
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
    (AutomorphyFactor.ofZPowers hq B) (AutomorphyFactor.ofZPowers hq C)
    (contMDiff_ofZPowers q hq B hB) (contMDiff_ofZPowers q hq C hC) ≪≫
    eqToIso (automorphyContMDiffCore_eq q (AutomorphyFactor.ext_zpowers fun _ ↦ by simp) _ _)

/-- Canonical holomorphic isomorphism `V_B^* ≅ V_{(B⁻¹)ᵀ}`. -/
noncomputable def qBundleDualIso (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    (qBundle q hq B hB).dual ≅
      qBundle q hq (fun z ↦ (AutomorphyFactor.ofZPowers hq B).dual ⟨q, Subgroup.mem_zpowers q⟩ z)
        ((AutomorphyFactor.contMDiff_dual _ (contMDiff_ofZPowers q hq B hB))
          ⟨q, Subgroup.mem_zpowers q⟩) :=
  (isQuotientCoveringMap_quotientMk q).automorphyContMDiffCoreDualIso
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
    (AutomorphyFactor.ofZPowers hq B) (contMDiff_ofZPowers q hq B hB) ≪≫
    eqToIso (automorphyContMDiffCore_eq q (AutomorphyFactor.ext_zpowers fun _ ↦ by simp) _ _)

/-- Canonical holomorphic isomorphism `det(V_B) ≅ V_{det B}`. -/
noncomputable def qBundleDetIso (hq : ¬ IsOfFinOrder q) {r : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    (⟨(qBundle q hq B hB).toCore.det, inferInstance⟩ :
        ContMDiffFiniteRankBundleCore 𝓘(ℂ) ω (ℂˣ ⧸ Subgroup.zpowers q)) ≅
      qBundle q hq (fun z ↦ (AutomorphyFactor.ofZPowers hq B).det ⟨q, Subgroup.mem_zpowers q⟩ z)
        ((AutomorphyFactor.contMDiff_det _ (contMDiff_ofZPowers q hq B hB))
          ⟨q, Subgroup.mem_zpowers q⟩) :=
  (isQuotientCoveringMap_quotientMk q).automorphyContMDiffCoreDetIso
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
    (AutomorphyFactor.ofZPowers hq B) (contMDiff_ofZPowers q hq B hB) ≪≫
    eqToIso (automorphyContMDiffCore_eq q (AutomorphyFactor.ext_zpowers fun _ ↦ by simp) _ _)

/-- Fibrewise injectivity of a `q`-bundle morphism matches pointwise injectivity upstairs. -/
theorem injective_fiberMap_qBundle_iff (hq : ¬ IsOfFinOrder q) {r s : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val)
    (a : qBundle q hq B hB ⟶ qBundle q hq C hC) :
    (∀ x, Function.Injective (a.toHom.fiberMap x)) ↔
      ∀ z, Function.Injective ((qBundleHomEquiv q hq B C hB hC a).val z) := by
  simpa only [qBundleHomEquiv_apply_coe] using!
    (isQuotientCoveringMap_quotientMk q).injective_fiberMap_iff_automorphyHomEquiv
      (AutomorphyFactor.ofZPowers hq B) _ (AutomorphyFactor.ofZPowers hq C) _ a.toHom

/-- Fibrewise surjectivity of a `q`-bundle morphism matches pointwise surjectivity upstairs. -/
theorem surjective_fiberMap_qBundle_iff (hq : ¬ IsOfFinOrder q) {r s : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val)
    (a : qBundle q hq B hB ⟶ qBundle q hq C hC) :
    (∀ x, Function.Surjective (a.toHom.fiberMap x)) ↔
      ∀ z, Function.Surjective ((qBundleHomEquiv q hq B C hB hC a).val z) := by
  simpa only [qBundleHomEquiv_apply_coe] using!
    (isQuotientCoveringMap_quotientMk q).surjective_fiberMap_iff_automorphyHomEquiv
      (AutomorphyFactor.ofZPowers hq B) _ (AutomorphyFactor.ofZPowers hq C) _ a.toHom

/-- Exactness `range = ker` for `q`-bundle morphisms matches pointwise exactness upstairs. -/
theorem range_fiberMap_eq_ker_qBundle_iff (hq : ¬ IsOfFinOrder q) {r s t : ℕ}
    (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ) (C : ℂˣ → ((Fin s → ℂ) →L[ℂ] Fin s → ℂ)ˣ)
    (D : ℂˣ → ((Fin t → ℂ) →L[ℂ] Fin t → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val)
    (hC : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin s → ℂ) →L[ℂ] Fin s → ℂ) ω fun z ↦ (C z).val)
    (hD : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin t → ℂ) →L[ℂ] Fin t → ℂ) ω fun z ↦ (D z).val)
    (a : qBundle q hq B hB ⟶ qBundle q hq C hC) (b : qBundle q hq C hC ⟶ qBundle q hq D hD) :
    (∀ x, LinearMap.range (a.toHom.fiberMap x).toLinearMap =
        LinearMap.ker (b.toHom.fiberMap x).toLinearMap) ↔
      ∀ z, LinearMap.range ((qBundleHomEquiv q hq B C hB hC a).val z).toLinearMap =
        LinearMap.ker ((qBundleHomEquiv q hq C D hC hD b).val z).toLinearMap := by
  simpa only [qBundleHomEquiv_apply_coe] using!
    (isQuotientCoveringMap_quotientMk q).range_fiberMap_eq_ker_iff_automorphyHomEquiv
      (AutomorphyFactor.ofZPowers hq B) _ (AutomorphyFactor.ofZPowers hq C) _
      (AutomorphyFactor.ofZPowers hq D) _ a.toHom b.toHom

local instance discreteZpowersInv : DiscreteTopology (Subgroup.zpowers q⁻¹) := by
  rw [Subgroup.zpowers_inv]
  infer_instance

/-- Canonical biholomorphism `ℂˣ ⧸ Subgroup.zpowers q⁻¹ ≃ₘ^ω ℂˣ ⧸ Subgroup.zpowers q`. -/
noncomputable def quotientZPowersInvDiffeomorph :
    (ℂˣ ⧸ Subgroup.zpowers q⁻¹) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂˣ ⧸ Subgroup.zpowers q) :=
  IsLocalDiffeomorph.diffeomorphOfSameFibers QuotientGroup.mk_surjective
    (fun a b ↦ by rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.zpowers_inv])
    QuotientGroup.mk_surjective (Subgroup.zpowers q⁻¹).isLocalDiffeomorph_quotientMk
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk

@[simp] theorem quotientZPowersInvDiffeomorph_mk (z : ℂˣ) :
    quotientZPowersInvDiffeomorph q (QuotientGroup.mk z) = QuotientGroup.mk z := by
  rw [quotientZPowersInvDiffeomorph, IsLocalDiffeomorph.diffeomorphOfSameFibers_apply]

private noncomputable def automorphyPullback_subgroupEq {S₁ S₂ : Subgroup ℂˣ}
    [hD₁ : DiscreteTopology S₁] [hD₂ : DiscreteTopology S₂] (hS : S₁ = S₂) {r : ℕ}
    (J₁ : AutomorphyFactor S₁ ℂˣ ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (J₂ : AutomorphyFactor S₂ ℂˣ ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hJ : ∀ (g : S₁) (z : ℂˣ), J₁ g z = J₂ ⟨g.val, hS ▸ g.property⟩ z)
    (hJ₁ : ∀ g, ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (J₁ g z).val)
    (hJ₂ : ∀ g, ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (J₂ g z).val)
    (hp₁ : IsQuotientCoveringMap (QuotientGroup.mk (s := S₁)) S₁)
    (hp₂ : IsQuotientCoveringMap (QuotientGroup.mk (s := S₂)) S₂)
    (f : (ℂˣ ⧸ S₁) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂˣ ⧸ S₂))
    (hf : ∀ z : ℂˣ, f (QuotientGroup.mk (s := S₁) z) = QuotientGroup.mk (s := S₂) z) :
    letI : (hp₂.automorphyFiniteRankCore J₂ fun g ↦ (hJ₂ g).continuous).core.IsContMDiff 𝓘(ℂ) ω :=
      hp₂.isContMDiff_automorphyFiniteRankCore J₂ S₂.isLocalDiffeomorph_quotientMk hJ₂
    (⟨(hp₂.automorphyContMDiffCore 𝓘(ℂ) ω J₂ S₂.isLocalDiffeomorph_quotientMk hJ₂).toCore.pullback
        ⟨f, f.continuous⟩, FiniteRankBundleCore.isContMDiff_pullback_of_contMDiff _ f.contMDiff⟩ :
      ContMDiffFiniteRankBundleCore 𝓘(ℂ) ω (ℂˣ ⧸ S₁)) ≅
      hp₁.automorphyContMDiffCore 𝓘(ℂ) ω J₁ S₁.isLocalDiffeomorph_quotientMk hJ₁ := by
  subst hS; have := Subsingleton.elim hD₁ hD₂; subst this
  have := AutomorphyFactor.ext hJ; subst this; have := Subsingleton.elim hp₁ hp₂; subst this
  have hf_id : (f : ℂˣ ⧸ S₁ → ℂˣ ⧸ S₁) = id :=
    funext fun x ↦ by obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective x; exact hf z
  refine ContMDiffFiniteRankBundleCore.constIso
    (fun i ↦ by simp [VectorBundleCore.baseSet_at, hf_id,
      hp₁.automorphyFiniteRankCore_localTriv_baseSet])
    (FiniteRankBundleCore.rankCongr ℂ (by simp))
    fun i j x _ _ ↦ by
      refine FiniteRankBundleCore.rankCongr_comp_eq_comp_rankCongr_of_heq _ _ _ (by
        simp only [FiniteRankBundleCore.coordChange_pullback, hf_id]; rfl)

/-- Replacing `q` by `q⁻¹` pulls back `V_B` to `V_{z ↦ (B (q⁻¹ * z))⁻¹}`. -/
noncomputable def qBundleInvIso (hq : ¬ IsOfFinOrder q)
    {r : ℕ} (B : ℂˣ → ((Fin r → ℂ) →L[ℂ] Fin r → ℂ)ˣ)
    (hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] Fin r → ℂ) ω fun z ↦ (B z).val) :
    letI : ((isQuotientCoveringMap_quotientMk q).automorphyFiniteRankCore
        (AutomorphyFactor.ofZPowers hq B)
        fun g ↦ (contMDiff_ofZPowers q hq B hB g).continuous).core.IsContMDiff 𝓘(ℂ) ω :=
      (isQuotientCoveringMap_quotientMk q).isContMDiff_automorphyFiniteRankCore
        (AutomorphyFactor.ofZPowers hq B) (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk
        (contMDiff_ofZPowers q hq B hB)
    (⟨(qBundle q hq B hB).toCore.pullback
        ⟨quotientZPowersInvDiffeomorph q, (quotientZPowersInvDiffeomorph q).continuous⟩,
      FiniteRankBundleCore.isContMDiff_pullback_of_contMDiff _
        (quotientZPowersInvDiffeomorph q).contMDiff⟩ :
      ContMDiffFiniteRankBundleCore 𝓘(ℂ) ω (ℂˣ ⧸ Subgroup.zpowers q⁻¹)) ≅
      qBundle q⁻¹ (isOfFinOrder_inv_iff.not.mpr hq) (fun z ↦ (B (q⁻¹ * z))⁻¹)
        (ContMDiff.units_inv_pi (u := fun z ↦ B (q⁻¹ * z))
          (hB.comp ((contMDiff_const (c := q⁻¹)).mul contMDiff_id))) :=
  automorphyPullback_subgroupEq (Subgroup.zpowers_inv (g := q))
    (AutomorphyFactor.ofZPowers (isOfFinOrder_inv_iff.not.mpr hq) (fun z ↦ (B (q⁻¹ * z))⁻¹))
    (AutomorphyFactor.ofZPowers hq B) (AutomorphyFactor.ofZPowers_zpowers_inv hq B) _ _
    (isQuotientCoveringMap_quotientMk q⁻¹) (isQuotientCoveringMap_quotientMk q)
    (quotientZPowersInvDiffeomorph q) (quotientZPowersInvDiffeomorph_mk q)

end TauCeti.RiemannSurface.EllipticQuotient
