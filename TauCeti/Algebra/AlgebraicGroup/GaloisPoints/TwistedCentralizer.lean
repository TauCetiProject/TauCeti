/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer

/-!
# Rational points of an inner twist and twisted centralizers

Let `G` and `G'` be affine groups over a commutative ring `k`, let `σ` be an automorphism of a
commutative `k`-algebra `L`, and let `ψ : G_L ≅ G'_L` be an isomorphism over `L` with
`σ(ψ) = ψ ∘ Ad(b)` for a point `b ∈ G(L)`. Then `ψ : G(L) ≃ G'(L)` carries the twisted action
`g ↦ b σ(g) b⁻¹` to the action of `σ` on `G'(L)`. If the elements of `L` fixed by `σ` are those of
`k`, the points of `G'(L)` fixed by `σ` are the rational points, and `ψ⁻¹` identifies `G'(k)` with
the twisted centralizer `{g ∈ G(L) | g b = b σ(g)}` of `b`. Only the one automorphism `σ` is
considered, and `L` need not be algebraic over `k`.

## Main definitions

* `TauCeti.GaloisPoints.rationalPointsEquivTwistedCentralizer`: the isomorphism of `G'(k)` with the
  twisted centralizer of `b`.

## Main results

* `TauCeti.GaloisPoints.smul_mapOver_hom_of_scalarConj_eq`: the action of `σ` on `G'(L)` in terms of
  `G(L)`.
* `TauCeti.GaloisPoints.mem_twistedCentralizer_iff_smul_mapOver_eq`: a point `g` lies in the twisted
  centralizer of `b` exactly when `ψ(g)` is fixed by `σ`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
-/

public section

namespace TauCeti.GaloisPoints

universe u

open CategoryTheory TauCeti.CommHopfAlgCat

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {σ : L ≃ₐ[k] L}
  {G H : _root_.CommHopfAlgCat.{u} k} {ψ : baseChange (K := L) G ≅ baseChange (K := L) H}
  {b : GaloisPoints k H L}

/-- If `σ(ψ) = ψ ∘ Ad(b)`, then `σ(ψ(g)) = ψ(b σ(g) b⁻¹)`. -/
theorem smul_mapOver_hom_of_scalarConj_eq
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) (g : GaloisPoints k H L) :
    σ • mapOver ψ.hom g = mapOver ψ.hom (b * σ • g * b⁻¹) := by
  rw [smul_mapOver, hψ, _root_.CommHopfAlgCat.ofHom_hom, mapOver_comp, mapOver_conjIso_hom]

/-- If `σ(ψ) = ψ ∘ Ad(b)`, a point `g` lies in the twisted centralizer of `b` exactly when `ψ(g)` is
fixed by `σ`. -/
theorem mem_twistedCentralizer_iff_smul_mapOver_eq
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) (g : GaloisPoints k H L) :
    (equiv k H L).symm g ∈ AlgHom.twistedCentralizer (σ : L →ₐ[k] L) ((equiv k H L).symm b) ↔
      σ • mapOver ψ.hom g = mapOver ψ.hom g := by
  have h : AlgHom.mapValue (σ : L →ₐ[k] L) ((equiv k H L).symm g) =
      (equiv k H L).symm (σ • g) := (equiv_symm_smul σ g).symm
  have hinj : Function.Injective (mapOver ψ.hom) :=
    Function.LeftInverse.injective (mapOver_inv_mapOver_hom ψ)
  rw [AlgHom.mem_twistedCentralizer_iff, h, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq,
    smul_mapOver_hom_of_scalarConj_eq hψ, hinj.eq_iff, mul_inv_eq_iff_eq_mul, eq_comm]

variable [FaithfulSMul k L]

/-- **Rational points of an inner twist.** If `σ(ψ) = ψ ∘ Ad(b)` and the elements of `L` fixed by
`σ` are those of `k`, then `ψ⁻¹` is an isomorphism from `G'(k)` to the twisted centralizer of `b`
in `G(L)`. -/
noncomputable def rationalPointsEquivTwistedCentralizer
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

/-- The element of the twisted centralizer corresponding to a rational point `x` is `ψ⁻¹(x)`. -/
@[simp]
theorem coe_rationalPointsEquivTwistedCentralizer_apply
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) (x : WithConv (G →ₐ[k] k)) :
    (rationalPointsEquivTwistedCentralizer hσ hψ x : WithConv (H →ₐ[k] L)) =
      (equiv k H L).symm (mapOver ψ.inv (ofRational k G L x)) :=
  (rfl)

/-- The rational point corresponding to an element `g` of the twisted centralizer is `ψ(g)`. -/
@[simp]
theorem ofRational_rationalPointsEquivTwistedCentralizer_symm
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom)
    (g : AlgHom.twistedCentralizer (σ : L →ₐ[k] L) ((equiv k H L).symm b)) :
    ofRational k G L ((rationalPointsEquivTwistedCentralizer hσ hψ).symm g) =
      mapOver ψ.hom (equiv k H L g) := by
  obtain ⟨x, rfl⟩ := (rationalPointsEquivTwistedCentralizer hσ hψ).surjective g
  rw [MulEquiv.symm_apply_apply, coe_rationalPointsEquivTwistedCentralizer_apply,
    MulEquiv.apply_symm_apply, mapOver_hom_mapOver_inv]

end TauCeti.GaloisPoints
