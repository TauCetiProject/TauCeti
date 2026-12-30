/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.TwistBijection

/-!
# Composition of inner twists

For a geometric isomorphism `ψ : G_L ≅ G'_L`, let `e` be the map on coordinate Hopf algebras.
The coordinate map of `c_ψ(σ) = ψ⁻¹ ∘ σ(ψ)` is `e.inv ≫ σ(e.hom)`. For another geometric
isomorphism `η : G'_L ≅ G''_L`, we prove

`c_{ηψ}(σ) = ψ⁻¹ ∘ c_η(σ) ∘ ψ ∘ c_ψ(σ)`.

This identity does not require either automorphism to be inner. For pure inner twists it gives
the splitting relation for the composite. The transported point cocycle is the image under
`TauCeti.PureInnerTwist.cocycleEquiv`. The inverse uses the inverse cocycle equivalence.

## Main results

* `TauCeti.CommHopfAlgCat.inv_comp_scalarConj_trans`: transport of the automorphism of a composite.
* `TauCeti.PureInnerTwist.trans`, `TauCeti.PureInnerTwist.symm`: composition and inversion.
* `TauCeti.PureInnerTwist.trans_cocycle_apply`, `TauCeti.PureInnerTwist.symm_cocycle_apply`:
  the point cocycles of the composite and inverse.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

open TauCeti.CommHopfAlgCat GaloisPoints

open _root_.CommHopfAlgCat (ofHom ofHom_hom hom_ofHom)

section Geometric

variable {k : Type u} {L : Type w} [CommRing k] [CommRing L] [Algebra k L]
  {H H' H'' : _root_.CommHopfAlgCat.{v} k}

/-- **Composition of geometric isomorphisms.** If `e` and `f` represent `ψ` and `η` in coordinates,
the automorphism of `η ∘ ψ` is the composite of the transport of the automorphism of `η`
through `ψ` with that of `ψ`. Coordinate maps reverse the order of composition. -/
-- The transport formula expands the expression, so it is used explicitly.
theorem CommHopfAlgCat.inv_comp_scalarConj_trans
    (e : baseChange (K := L) H' ≅ baseChange (K := L) H)
    (f : baseChange (K := L) H'' ≅ baseChange (K := L) H') (σ : L ≃ₐ[k] L) :
    (f ≪≫ e).inv ≫ ofHom ((f ≪≫ e).hom.hom.scalarConj σ) =
      (e.inv ≫ (f.inv ≫ ofHom (f.hom.hom.scalarConj σ)) ≫ e.hom) ≫
        (e.inv ≫ ofHom (e.hom.hom.scalarConj σ)) := by
  have h : ofHom ((f ≪≫ e).hom.hom.scalarConj σ) =
      ofHom (f.hom.hom.scalarConj σ) ≫ ofHom (e.hom.hom.scalarConj σ) := by
    apply _root_.CommHopfAlgCat.hom_ext
    simp only [Iso.trans_hom, hom_ofHom, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.scalarConj_comp]
  rw [h, Iso.trans_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Geometric

section Conjugation

-- The point action in `conjIso` uses a single universe for the rings and coordinate algebras.
variable {k : Type u} {L : Type u} [CommRing k] [CommRing L] [Algebra k L]
  {H H' : _root_.CommHopfAlgCat.{u} k}

/-- For an isomorphism in coordinates, the automorphism at `σ` is conjugation by `g` exactly
when the splitting isomorphism has Galois conjugate `ψ ∘ Ad(g)`. -/
-- Both directions are used in the composition proof, with no preferred normal form.
theorem GaloisPoints.inv_comp_scalarConj_eq_conjIso_iff {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L} :
    e.inv ≫ ofHom (e.hom.hom.scalarConj σ) = (conjIso g).hom ↔
      e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom := by
  rw [Iso.inv_comp_eq]
  constructor
  · intro h
    simpa only [hom_ofHom] using congrArg _root_.CommHopfAlgCat.Hom.hom h
  · intro h
    rw [h, ofHom_hom]

end Conjugation

namespace PureInnerTwist

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] (P : PureInnerTwist H L)

/-- The composite of a pure inner twist `(G', ψ, z)` of `G` and a pure inner twist `(G'', χ, w)`
of `G'`: the pure inner twist `(G'', χ ∘ ψ, σ ↦ ψ⁻¹(w σ) z σ)` of `G`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose]
noncomputable def trans (Q : PureInnerTwist P.form L) : PureInnerTwist H L :=
  PureInnerTwist.mk Q.form (Q.iso ≪≫ P.iso) (P.cocycleEquiv Q.cocycle) fun σ ↦ by
    rw [cocycleEquiv_apply, ← inv_comp_scalarConj_eq_conjIso_iff, inv_comp_scalarConj_trans]
    rw [inv_comp_scalarConj_eq_conjIso_iff.mpr (Q.scalarConj_iso σ),
      inv_comp_scalarConj_eq_conjIso_iff.mpr (P.scalarConj_iso σ), conjIso_mul, Iso.trans_hom]
    rw [← conjIso_mapOver_hom_comp_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The form of a composite is the form of the second twist. -/
@[simp]
theorem trans_form (Q : PureInnerTwist P.form L) : (P.trans Q).form = Q.form :=
  (rfl)

/-- The isomorphism over `L` of a composite, in coordinates. -/
@[simp]
theorem trans_iso (Q : PureInnerTwist P.form L) : (P.trans Q).iso = Q.iso ≪≫ P.iso :=
  (rfl)

/-- The cocycle of the composite is `σ ↦ ψ⁻¹(w σ) z σ`. -/
@[simp]
theorem trans_cocycle_apply (Q : PureInnerTwist P.form L) (σ : L ≃ₐ[k] L) :
    (P.trans Q).cocycle σ = mapOver P.iso.inv (Q.cocycle σ) * P.cocycle σ :=
  P.cocycleEquiv_apply Q.cocycle σ

/-- The inverse of a pure inner twist `(G', ψ, z)` of `G`: the pure inner twist
`(G, ψ⁻¹, σ ↦ ψ(z σ)⁻¹)` of `G'`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose]
noncomputable def symm : PureInnerTwist P.form L :=
  PureInnerTwist.mk H P.iso.symm (P.cocycleEquiv.symm 1) fun σ ↦ by
    rw [cocycleEquiv_symm_apply, NonabelianH1.Cocycle.one_apply, one_mul]
    rw [scalarConj_hom_eq_iff, Iso.symm_inv, P.scalarConj_iso,
      _root_.CommHopfAlgCat.ofHom_hom, conjIso_mapOver_hom_comp_assoc]
    rw [conjIso_inv, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]

/-- The form of the inverse twist is the original group. -/
@[simp]
theorem symm_form : P.symm.form = H :=
  (rfl)

/-- The isomorphism over `L` of the inverse twist, in coordinates. -/
@[simp]
theorem symm_iso : P.symm.iso = P.iso.symm :=
  (rfl)

/-- The cocycle of the inverse twist is `σ ↦ ψ(z σ)⁻¹`. -/
@[simp]
theorem symm_cocycle_apply (σ : L ≃ₐ[k] L) :
    P.symm.cocycle σ = (mapOver P.iso.hom (P.cocycle σ))⁻¹ := by
  -- Unfold only the cocycle projection of `symm` to apply the inverse bijection formula.
  change (P.cocycleEquiv.symm 1) σ = _
  rw [cocycleEquiv_symm_apply, NonabelianH1.Cocycle.one_apply, one_mul, map_inv]

end PureInnerTwist

end TauCeti
