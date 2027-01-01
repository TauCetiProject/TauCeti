/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.TwistedConj

/-!
# Rational points of an inner twist and twisted centralizers

Let `G` and `G'` be affine groups over a commutative ring `k`, let `σ` be an automorphism of a
commutative `k`-algebra `L`, and let `ψ : G_L ≅ G'_L` be an isomorphism over `L` with
`σ(ψ) = ψ ∘ Ad(b)` for a point `b ∈ G(L)`. Then `ψ : G(L) ≃ G'(L)` carries the twisted action
`g ↦ b σ(g) b⁻¹` to the action of `σ` on `G'(L)`. If the elements of `L` fixed by `σ` are those of
`k`, the points of `G'(L)` fixed by `σ` are the rational points, and `ψ⁻¹` identifies `G'(k)` with
the twisted centralizer `{g ∈ G(L) | g b = b σ(g)}` of `b`. Only the one automorphism `σ` is
considered, and `L` need not be algebraic over `k`.

This is the composite of the isomorphism `AlgHom.pointsEquivTwistedCentralizerOne` of `G'(k)` with
the twisted centralizer of `1 ∈ G'(L)` and of the case `c = 1` of the isomorphism
`AlgHom.twistedCentralizerInnerTwistEquiv` between the twisted centralizers of `c ∈ G'(L)` and of
`ψ⁻¹(c) b`.

## Main definitions

* `TauCeti.GaloisPoints.rationalPointsInnerTwistEquiv`: the isomorphism of `G'(k)` with the
  twisted centralizer of `b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
-/

public section

namespace TauCeti.GaloisPoints

universe u

open CategoryTheory TauCeti.CommHopfAlgCat

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] [FaithfulSMul k L] {σ : L ≃ₐ[k] L}
  {G H : _root_.CommHopfAlgCat.{u} k} {ψ : baseChange (K := L) G ≅ baseChange (K := L) H}
  {b : GaloisPoints k H L}

/-- **Rational points of an inner twist.** If `σ(ψ) = ψ ∘ Ad(b)` and the elements of `L` fixed by
`σ` are those of `k`, then `ψ⁻¹` is an isomorphism from `G'(k)` to the twisted centralizer of `b`
in `G(L)`. -/
noncomputable def rationalPointsInnerTwistEquiv
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) :
    WithConv (G →ₐ[k] k) ≃*
      AlgHom.twistedCentralizer (σ : L →ₐ[k] L) ((equiv k H L).symm b) :=
  (AlgHom.pointsEquivTwistedCentralizerOne (φ := Algebra.ofId k L)
      (FaithfulSMul.algebraMap_injective k L) hσ).trans <|
    (AlgHom.twistedCentralizerInnerTwistEquiv ψ ((equiv k H L).symm b)
      (by rwa [MulEquiv.apply_symm_apply]) 1).trans <|
      MulEquiv.subgroupCongr (by rw [map_one, map_one, map_one, one_mul])

/-- The element of the twisted centralizer corresponding to a rational point `x` is `ψ⁻¹(x)`. -/
@[simp]
theorem coe_rationalPointsInnerTwistEquiv_apply
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom) (x : WithConv (G →ₐ[k] k)) :
    (rationalPointsInnerTwistEquiv hσ hψ x : WithConv (H →ₐ[k] L)) =
      (equiv k H L).symm (mapOver ψ.inv (ofRational k G L x)) := by
  rw [rationalPointsInnerTwistEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, AlgHom.coe_twistedCentralizerInnerTwistEquiv_apply,
    ofRational_apply]
  exact congrArg (fun y ↦ (equiv k H L).symm (mapOver ψ.inv (equiv k G L y)))
    (AlgHom.coe_pointsEquivTwistedCentralizerOne_apply _ _ x)

/-- The rational point corresponding to an element `g` of the twisted centralizer is `ψ(g)`. -/
@[simp]
theorem ofRational_rationalPointsInnerTwistEquiv_symm
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hψ : ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso b).hom).hom)
    (g : AlgHom.twistedCentralizer (σ : L →ₐ[k] L) ((equiv k H L).symm b)) :
    ofRational k G L ((rationalPointsInnerTwistEquiv hσ hψ).symm g) =
      mapOver ψ.hom (equiv k H L g) := by
  obtain ⟨x, rfl⟩ := (rationalPointsInnerTwistEquiv hσ hψ).surjective g
  rw [MulEquiv.symm_apply_apply, coe_rationalPointsInnerTwistEquiv_apply,
    MulEquiv.apply_symm_apply, mapOver_hom_mapOver_inv]

end TauCeti.GaloisPoints
