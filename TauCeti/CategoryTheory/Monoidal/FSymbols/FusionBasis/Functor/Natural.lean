/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.NatIsoSplitSimple
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
public import TauCeti.CategoryTheory.Monoidal.NatIsoSplitSimple

/-!
# Fusion bases and monoidal natural isomorphisms

A fully faithful linear monoidal functor `F` carries a fusion basis `φ` of a family `S` to the
fusion basis `φ.map F` of the family `F (S a)` (`TauCeti.FusionBasis.map`). This file shows that
the construction commutes with gauge transformations and relabelings of `φ`, and that it determines
`F`: if `S` is a split simple family, two such functors `F` and `G` are isomorphic as monoidal
functors if and only if there are isomorphisms `F (S a) ≅ G (S a)` that carry `φ.map F` to
`φ.map G`. No compatibility with morphisms is asked for, because the family is split simple.

## Main results

* `TauCeti.FusionBasis.map_smul` and `TauCeti.FusionBasis.map_comap`: transport along a functor
  commutes with gauge transformations and with relabelings.
* `TauCeti.FusionBasis.congrIso_map_of_isMonoidal`: a monoidal natural isomorphism `F ≅ G` carries
  `φ.map F` to `φ.map G`.
* `TauCeti.FusionBasis.isMonoidal_of_congrIso_map`: conversely, a natural isomorphism with this
  property is monoidal.
* `TauCeti.FusionBasis.exists_iso_isMonoidal_iff`: the criterion for the existence of a monoidal
  natural isomorphism.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u u'' v w u' z v'

namespace TauCeti.FusionBasis

variable {ι : Type u} {R : Type v} [CommSemiring R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  {S : ι → C} (φ : FusionBasis R S N)

section Functor

variable (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Monoidal]

/-- Transport along a functor commutes with gauge transformations. -/
theorem map_smul (g : N.gaugeGroup R) : (g • φ).map F = g • φ.map F := by
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · simp only [map_unitIso_hom, smul_unitIso]
  · simp only [map_basis, smul_basis, F.map_sum, F.map_smul, Preadditive.comp_sum,
      Linear.comp_smul]

/-- Transport along a functor commutes with relabeling. -/
theorem map_comap {ι' : Type u''} {N' : FusionRules ι'} (σ : N'.Equiv N) :
    (φ.comap σ).map F = (φ.map F).comap σ := by
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · simp only [map_unitIso_hom, comap_unitIso, Iso.trans_hom, F.map_comp, Category.assoc,
      eqToIso.hom, eqToHom_map]
  · simp only [map_basis, comap_basis]

end Functor

variable {F G : C ⥤ D} [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Monoidal]
  [G.Additive] [G.Linear R] [G.Full] [G.Faithful] [G.Monoidal]

/-- A monoidal natural isomorphism `τ : F ≅ G` carries the fusion basis `φ.map F` to `φ.map G`. -/
theorem congrIso_map_of_isMonoidal (τ : F ≅ G) [NatTrans.IsMonoidal τ.hom] :
    (φ.map F).congrIso (fun a ↦ τ.app (S a)) = φ.map G := by
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · simp only [congrIso_unitIso, Iso.trans_hom, map_unitIso_hom, Iso.app_hom, Category.assoc,
      NatTrans.naturality, NatTrans.IsMonoidal.unit_assoc]
  · simp only [congrIso_basis, map_basis, Iso.app_hom, Iso.app_inv, Category.assoc,
      NatTrans.naturality, NatTrans.IsMonoidal.tensor_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]

variable [HasFiniteBiproducts C] [MonoidalPreadditive D]

/-- For a fusion basis `φ` of a split simple family, a natural isomorphism `τ : F ≅ G` that carries
`φ.map F` to `φ.map G` is monoidal. -/
theorem isMonoidal_of_congrIso_map (hS : IsSplitSimpleFamily R S) (τ : F ≅ G)
    (h : (φ.map F).congrIso (fun a ↦ τ.app (S a)) = φ.map G) : NatTrans.IsMonoidal τ.hom := by
  refine hS.isMonoidal_of_tensor τ.hom fun a b ↦ ?_
  -- The two sides agree after composition with the images under `G` of the fusion basis vectors.
  have hb (c : ι) (i : Fin (N.N a b c)) :
      (Functor.LaxMonoidal.μ F (S a) (S b) ≫ τ.hom.app (S a ⊗ S b)) ≫ G.map (φ.basis a b c i) =
        ((τ.hom.app (S a) ⊗ₘ τ.hom.app (S b)) ≫ Functor.LaxMonoidal.μ G (S a) (S b)) ≫
          G.map (φ.basis a b c i) := by
    have := congrArg (fun ψ : FusionBasis R (fun a ↦ G.obj (S a)) N ↦ ψ.basis a b c i) h
    simp only [congrIso_basis, map_basis, Iso.app_hom, Iso.app_inv] at this
    rw [Category.assoc, Category.assoc, ← this, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app, id_tensorHom_id, Category.id_comp,
      ← τ.hom.naturality, Category.assoc]
  -- So they agree after composition with the image of every morphism to a member of the family.
  have hp (c : ι) (p : S a ⊗ S b ⟶ S c) :
      (Functor.LaxMonoidal.μ F (S a) (S b) ≫ τ.hom.app (S a ⊗ S b)) ≫ G.map p =
        ((τ.hom.app (S a) ⊗ₘ τ.hom.app (S b)) ≫ Functor.LaxMonoidal.μ G (S a) (S b)) ≫
          G.map p := by
    rw [← (φ.basis a b c).sum_repr p]
    simp only [G.map_sum, G.map_smul, Preadditive.comp_sum, Linear.comp_smul, hb]
  obtain ⟨K, _, f, p, q, hpq⟩ := hS.exists_sum_comp_eq_id (S a ⊗ S b)
  rw [← cancel_mono (𝟙 (G.obj (S a ⊗ S b))), ← G.map_id, ← hpq]
  simp only [G.map_sum, G.map_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Category.assoc, hp, Category.assoc]

/-- **Criterion for monoidal isomorphism.** Let `S` be a split simple family with a fusion basis
`φ`, and let `F` and `G` be fully faithful linear monoidal functors. There is a monoidal natural
isomorphism `F ≅ G` if and only if there are isomorphisms `F (S a) ≅ G (S a)` that carry `φ.map F`
to `φ.map G`. -/
theorem exists_iso_isMonoidal_iff (hS : IsSplitSimpleFamily R S) :
    (∃ τ : F ≅ G, NatTrans.IsMonoidal τ.hom) ↔
      ∃ e : ∀ a, F.obj (S a) ≅ G.obj (S a), (φ.map F).congrIso e = φ.map G := by
  refine ⟨fun ⟨τ, _⟩ ↦ ⟨_, φ.congrIso_map_of_isMonoidal τ⟩, fun ⟨e, he⟩ ↦
    ⟨hS.natIsoOfIso e, φ.isMonoidal_of_congrIso_map hS _ ?_⟩⟩
  simpa only [hS.natIsoOfIso_app] using he

end TauCeti.FusionBasis
