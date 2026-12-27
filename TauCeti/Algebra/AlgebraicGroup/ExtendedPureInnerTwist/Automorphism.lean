/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ExtendedPureInnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer

import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# Automorphisms of extended pure inner twists

Let `(G', ψ, b)` be an extended pure inner twist of an affine group `G` over a nonarchimedean local
field `E`. The isomorphism `ψ : G(Breve E) ≃ G'(Breve E)` carries `g ↦ b σ(g) b⁻¹` to the Frobenius
`σ` of `G'(Breve E)`. So it identifies the `σ`-centralizer

`J_b(E) = {g ∈ G(Breve E) | g b = b σ(g)}`

with `G'(E)`. The automorphisms of `(G', ψ, b)` are the pairs `(f, g)` with `g ∈ J_b(E)`, where `f`
is the conjugation by `ψ(g) ∈ G'(E)`. In particular every automorphism of `(G', ψ, b)` acts on `G'`
by an inner automorphism of a rational point, and fixes the isomorphism class of every
representation of `G'(E)`.

## Main definitions

* `TauCeti.ExtendedPureInnerTwist.rationalPointsEquiv`: the isomorphism `G'(E) ≃* J_b(E)`.
* `TauCeti.ExtendedPureInnerTwist.autTwistedCentralizerEquiv`: the isomorphism
  `Aut (G', ψ, b) ≃* J_b(E)`, which sends `(f, g)` to `g`.
* `TauCeti.ExtendedPureInnerTwist.autEquiv`: the isomorphism `Aut (G', ψ, b) ≃* G'(E)`.

## Main results

* `TauCeti.ExtendedPureInnerTwist.smul_mapOver_breveIso`: the Frobenius of `G'(Breve E)` in terms
  of `G(Breve E)`.
* `TauCeti.ExtendedPureInnerTwist.aut_iso_hom_eq_innerConjugationIso_hom`: automorphisms act by
  conjugation.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints MaxUnramifiedCompletion

section Points

/- The results of this section are stated over arbitrary fields `k` and `L`. Over `Breve E` itself,
unification does not identify the several paths to the ring structure. -/

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {σ : L ≃ₐ[k] L}
  {G H : _root_.CommHopfAlgCat.{u} k} {ψ : baseChange (K := L) G ≅ baseChange (K := L) H}
  {b : GaloisPoints k H L}

/-- If `σ(ψ) = ψ ∘ Ad(b)`, then `σ(ψ(g)) = ψ(b σ(g) b⁻¹)`. -/
private theorem smul_mapOver_of_scalarConj_eq
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) (g : GaloisPoints k H L) :
    σ • mapOver ψ.hom g = mapOver ψ.hom (b * σ • g * b⁻¹) := by
  rw [smul_mapOver, hψ, _root_.CommHopfAlgCat.ofHom_hom, mapOver_comp, mapOver_conjIso_hom]

private theorem mem_twistedCentralizer_iff_smul_mapOver_eq
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) (g : GaloisPoints k H L) :
    (equiv k H L).symm g ∈ AlgHom.twistedCentralizer (σ : L →ₐ[k] L) ((equiv k H L).symm b) ↔
      σ • mapOver ψ.hom g = mapOver ψ.hom g := by
  have h : AlgHom.mapValue (σ : L →ₐ[k] L) ((equiv k H L).symm g) =
      (equiv k H L).symm (σ • g) := (equiv_symm_smul σ g).symm
  have hinj : Function.Injective (mapOver ψ.hom) :=
    Function.LeftInverse.injective (mapOver_inv_mapOver_hom ψ)
  rw [AlgHom.mem_twistedCentralizer_iff, h, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq,
    smul_mapOver_of_scalarConj_eq hψ, hinj.eq_iff, mul_inv_eq_iff_eq_mul, eq_comm]

/-- The isomorphism of the rational points of `G'` with the twisted centralizer of `b`. -/
private noncomputable def rationalEquiv
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) :
    WithConv (G →ₐ[k] k) ≃*
      AlgHom.twistedCentralizer (σ : L →ₐ[k] L) ((equiv k H L).symm b) :=
  .ofBijective
    (((equiv k H L).symm.toMonoidHom.comp
      ((mapOver ψ.inv).comp (ofRational k G L))).codRestrict _ fun x ↦
        (mem_twistedCentralizer_iff_smul_mapOver_eq hψ _).mpr (by
          rw [MonoidHom.comp_apply, mapOver_hom_mapOver_inv, smul_ofRational]))
    ⟨(MonoidHom.injective_codRestrict _ _ _).mpr <| (equiv k H L).symm.injective.comp <|
        (Function.LeftInverse.injective (mapOver_hom_mapOver_inv ψ)).comp
          (ofRational_injective k G L), fun ⟨g, hg⟩ ↦ by
      obtain ⟨g, rfl⟩ := (equiv k H L).symm.surjective g
      obtain ⟨x, hx⟩ := (mem_range_ofRational_iff_smul_eq hσ).mpr
        ((mem_twistedCentralizer_iff_smul_mapOver_eq hψ g).mp hg)
      refine ⟨x, Subtype.ext (congrArg (equiv k H L).symm ?_)⟩
      rw [MonoidHom.comp_apply, hx, mapOver_inv_mapOver_hom]⟩

private theorem coe_rationalEquiv_apply
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) (x : WithConv (G →ₐ[k] k)) :
    (rationalEquiv hσ hψ x : WithConv (H →ₐ[k] L)) =
      (equiv k H L).symm (mapOver ψ.inv (ofRational k G L x)) :=
  (rfl)

private theorem eq_mul_mul_inv_iff_mem_twistedCentralizer (g : GaloisPoints k H L) :
    b = g * b * (σ • g)⁻¹ ↔
      (equiv k H L).symm g ∈
        AlgHom.twistedCentralizer (σ : L →ₐ[k] L) ((equiv k H L).symm b) := by
  have h : AlgHom.mapValue (σ : L →ₐ[k] L) ((equiv k H L).symm g) =
      (equiv k H L).symm (σ • g) := (equiv_symm_smul σ g).symm
  rw [AlgHom.mem_twistedCentralizer_iff, h, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq,
    eq_mul_inv_iff_mul_eq, eq_comm]

end Points

namespace ExtendedPureInnerTwist

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : _root_.CommHopfAlgCat.{u} E} (P : ExtendedPureInnerTwist H)

/-- The isomorphism `ψ : G(Breve E) ≃ G'(Breve E)` carries `g ↦ b σ(g) b⁻¹` to the Frobenius `σ`
of `G'(Breve E)`. -/
theorem smul_mapOver_breveIso (g : GaloisPoints E H (Breve E)) :
    MaxUnramifiedCompletion.frobenius E • mapOver P.breveIso.hom g =
      mapOver P.breveIso.hom
        (P.brevePoint * MaxUnramifiedCompletion.frobenius E • g * P.brevePoint⁻¹) :=
  smul_mapOver_of_scalarConj_eq P.scalarConj_breveIso g

/-- **The rational points of `G'` are the `σ`-centralizer of `b`.** For an extended pure inner twist
`(G', ψ, b)` of `G`, the isomorphism `ψ⁻¹` identifies `G'(E)` with the group
`J_b(E) = {g ∈ G(Breve E) | g b = b σ(g)}`. -/
noncomputable def rationalPointsEquiv : WithConv (P.form →ₐ[E] E) ≃*
    AlgHom.twistedCentralizer (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
      ((equiv E H (Breve E)).symm P.brevePoint) :=
  rationalEquiv (fixedPoints_frobenius E) P.scalarConj_breveIso

/-- The element of `J_b(E)` corresponding to a rational point `x` of `G'` is `ψ⁻¹(x)`. -/
@[simp]
theorem coe_rationalPointsEquiv_apply (x : WithConv (P.form →ₐ[E] E)) :
    (P.rationalPointsEquiv x : WithConv (H →ₐ[E] Breve E)) =
      (equiv E H (Breve E)).symm (mapOver P.breveIso.inv (ofRational E P.form (Breve E) x)) :=
  coe_rationalEquiv_apply _ _ x

/-- The rational point of `G'` corresponding to an element `g` of `J_b(E)` is `ψ(g)`. -/
@[simp]
theorem ofRational_rationalPointsEquiv_symm
    (g : AlgHom.twistedCentralizer (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
      ((equiv E H (Breve E)).symm P.brevePoint)) :
    ofRational E P.form (Breve E) (P.rationalPointsEquiv.symm g) =
      mapOver P.breveIso.hom (equiv E H (Breve E) g) := by
  obtain ⟨x, rfl⟩ := P.rationalPointsEquiv.surjective g
  rw [MulEquiv.symm_apply_apply, coe_rationalPointsEquiv_apply, MulEquiv.apply_symm_apply,
    mapOver_hom_mapOver_inv]

/-- **The automorphisms of an extended pure inner twist** `(G', ψ, b)` are the pairs `(f, g)` with
`g` in the `σ`-centralizer `J_b(E)`: every such `g` occurs for exactly one automorphism. -/
noncomputable def autTwistedCentralizerEquiv : Aut P ≃*
    AlgHom.twistedCentralizer (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
      ((equiv E H (Breve E)).symm P.brevePoint) where
  toFun e := ⟨(equiv E H (Breve E)).symm (Hom.point e.asIso.hom),
    (eq_mul_mul_inv_iff_mem_twistedCentralizer _).mp (Hom.brevePoint_eq e.asIso.hom)⟩
  invFun g := .of ((Groupoid.isoEquivHom P P).symm (homOfPoint (equiv E H (Breve E) g)
    ((eq_mul_mul_inv_iff_mem_twistedCentralizer _).mpr (by
      rw [MulEquiv.symm_apply_apply]
      exact g.property))))
  left_inv e := by
    refine Aut.ext (Iso.ext (hom_ext ?_))
    simp only [Groupoid.isoEquivHom_symm_apply_hom, homOfPoint_point, MulEquiv.apply_symm_apply]
  right_inv g := by
    ext1
    simp only [Groupoid.isoEquivHom_symm_apply_hom, homOfPoint_point, MulEquiv.symm_apply_apply]
  map_mul' a b := by
    ext1
    simp only [Aut.mul_asIso, Iso.trans_hom, comp_point, map_mul, Subgroup.coe_mul]

/-- The element of `J_b(E)` corresponding to an automorphism `(f, g)` is `g`. -/
@[simp]
theorem coe_autTwistedCentralizerEquiv_apply (e : Aut P) :
    (P.autTwistedCentralizerEquiv e : WithConv (H →ₐ[E] Breve E)) =
      (equiv E H (Breve E)).symm (Hom.point e.asIso.hom) :=
  (rfl)

/-- The automorphism group of an extended pure inner twist `(G', ψ, b)` is the group `G'(E)`: the
automorphism `(f, g)` corresponds to `ψ(g)`. -/
noncomputable def autEquiv : Aut P ≃* WithConv (P.form →ₐ[E] E) :=
  P.autTwistedCentralizerEquiv.trans P.rationalPointsEquiv.symm

/-- The rational point of `G'` corresponding to an automorphism `(f, g)` of `(G', ψ, b)` is
`ψ(g)`. -/
@[simp]
theorem ofRational_autEquiv (e : Aut P) :
    ofRational E P.form (Breve E) (P.autEquiv e) =
      mapOver P.breveIso.hom (Hom.point e.asIso.hom) := by
  rw [autEquiv, MulEquiv.trans_apply, ofRational_rationalPointsEquiv_symm,
    coe_autTwistedCentralizerEquiv_apply, MulEquiv.apply_symm_apply]

/-- The automorphism `(f, g)` of `(G', ψ, b)` corresponding to a rational point `x` of `G'` has
`g = ψ⁻¹(x)`. -/
@[simp]
theorem point_autEquiv_symm (x : WithConv (P.form →ₐ[E] E)) :
    Hom.point (P.autEquiv.symm x).asIso.hom =
      mapOver P.breveIso.inv (ofRational E P.form (Breve E) x) := by
  obtain ⟨e, rfl⟩ := P.autEquiv.surjective x
  rw [MulEquiv.symm_apply_apply, ofRational_autEquiv, mapOver_inv_mapOver_hom]

/-- **Automorphisms act by conjugation.** An automorphism `(f, g)` of an extended pure inner twist
`(G', ψ, b)` acts on `G'` as conjugation by the corresponding element `ψ(g)` of `G'(E)`. -/
theorem aut_iso_hom_eq_innerConjugationIso_hom (e : Aut P) :
    (Hom.iso e.asIso.hom).hom = (P.form.innerConjugationIso (P.autEquiv e)).hom := by
  apply baseChangeMap_injective_hom (K := Breve E) (algebraMap E (Breve E)).injective
  rw [← conjIso_ofRational, ofRational_autEquiv, ← cancel_mono P.breveIso.hom,
    conjIso_mapOver_hom_comp]
  exact Hom.baseChangeMap_comp e.asIso.hom

end ExtendedPureInnerTwist

end TauCeti
