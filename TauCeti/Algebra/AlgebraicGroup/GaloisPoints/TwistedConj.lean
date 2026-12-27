/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj

/-!
# Twisted conjugacy classes of an inner twist

Let `L/k` be an extension of commutative rings with an automorphism `σ`, and let `G` and `G'` be
affine groups over `k`. Let `ψ : G_L ≅ G'_L` be an isomorphism over `L` and `b ∈ G(L)` a point with

`σ(ψ) = ψ ∘ Ad(b)`.

This holds for the value `b = z(σ)` of the cocycle of a pure inner twist `(G', ψ, z)`
(`TauCeti.PureInnerTwist.scalarConj_iso`). Then `ψ⁻¹` carries the action of `σ` on `G'(L)` to the
twisted action `x ↦ b σ(x) b⁻¹` on `G(L)`, and `c ↦ ψ⁻¹(c) b` induces a bijection from the
`σ`-conjugacy classes of `G'(L)` to those of `G(L)`. It sends the class of `1` to the class of `b`.
The stabilizers of `c` and of `ψ⁻¹(c) b` for `σ`-conjugation are isomorphic by `ψ⁻¹`.

If `ψ` is replaced by `ψ ∘ Ad(g)`, then `b` is replaced by `g⁻¹ b σ(g)`, and the bijection does not
change. So it depends only on the pair `(ψ, b)` up to this change.

As usual, `ψ` is given by its coordinate map `e`, in the opposite direction.

## Main definitions

* `AlgHom.TwistedConjClasses.innerTwistEquiv`: the bijection `[c] ↦ [ψ⁻¹(c) b]`.
* `AlgHom.twistedCentralizerInnerTwistEquiv`: the isomorphism of the stabilizers of `c` and of
  `ψ⁻¹(c) b`.

## Main results

* `AlgHom.TwistedConjClasses.innerTwistEquiv_mk`,
  `AlgHom.TwistedConjClasses.innerTwistEquiv_symm_mk`: the values of the bijection and of its
  inverse.
* `AlgHom.TwistedConjClasses.innerTwistEquiv_trans_conjIso`: independence of the representative.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985).
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3.
-/

public section

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat TauCeti.GaloisPoints

namespace AlgHom

universe u

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H H' : _root_.CommHopfAlgCat.{u} k}
  {σ : L ≃ₐ[k] L} (e : baseChange (K := L) H' ≅ baseChange (K := L) H) (b : WithConv (H →ₐ[k] L))
  (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso (equiv k H L b)).hom).hom)

namespace TwistedConjClasses

/-- The isomorphism `ψ⁻¹ : G'(L) ≃* G(L)`, between the groups of algebra homomorphisms. -/
private noncomputable def pointsEquiv : WithConv (H' →ₐ[k] L) ≃* WithConv (H →ₐ[k] L) :=
  (equiv k H' L).trans ((mapOverEquiv e.symm).trans (equiv k H L).symm)

private theorem pointsEquiv_apply (c : WithConv (H' →ₐ[k] L)) :
    pointsEquiv e c = (equiv k H L).symm (mapOver e.inv (equiv k H' L c)) := by
  simp [pointsEquiv]

private theorem pointsEquiv_symm_apply (d : WithConv (H →ₐ[k] L)) :
    (pointsEquiv e).symm d = (equiv k H' L).symm (mapOver e.hom (equiv k H L d)) := by
  simp [pointsEquiv]

include h in
/-- The isomorphism `ψ⁻¹` carries `σ` to `x ↦ b σ(x) b⁻¹`. -/
private theorem pointsEquiv_comp_mapValue :
    (pointsEquiv e : WithConv (H' →ₐ[k] L) →* WithConv (H →ₐ[k] L)).comp
        (AlgHom.mapValue (σ : L →ₐ[k] L)) =
      ((MulAut.conj b : WithConv (H →ₐ[k] L) →* WithConv (H →ₐ[k] L)).comp
        (AlgHom.mapValue (σ : L →ₐ[k] L))).comp
          (pointsEquiv e : WithConv (H' →ₐ[k] L) →* WithConv (H →ₐ[k] L)) := by
  refine MonoidHom.ext fun c ↦ (equiv k H L).injective ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, pointsEquiv_apply,
    map_mul, map_inv, MulEquiv.apply_symm_apply, ← smul_equiv, mapOver_inv_smul h]

/-- **Twisted conjugacy classes of an inner twist.** Let `ψ : G_L ≅ G'_L` be an isomorphism with
coordinate map `e`, and let `b ∈ G(L)` satisfy `σ(ψ) = ψ ∘ Ad(b)`. This is the bijection
`[c] ↦ [ψ⁻¹(c) b]` from the `σ`-conjugacy classes of `G'(L)` to those of `G(L)`. -/
noncomputable def innerTwistEquiv :
    (σ : L →ₐ[k] L).TwistedConjClasses H' ≃ (σ : L →ₐ[k] L).TwistedConjClasses H :=
  -- The groups are given explicitly: they cannot be found quickly from `mapValue σ`.
  (MonoidHom.TwistedConjClasses.congr (G := WithConv (H' →ₐ[k] L)) (G' := WithConv (H →ₐ[k] L))
      (pointsEquiv e) (pointsEquiv_comp_mapValue e b h)).trans
    (MonoidHom.TwistedConjClasses.mulRightEquiv (G := WithConv (H →ₐ[k] L))
      (AlgHom.mapValue (σ : L →ₐ[k] L)) b)

/-- The bijection sends the class of `c` to the class of `ψ⁻¹(c) b`. -/
@[simp]
theorem innerTwistEquiv_mk (c : WithConv (H' →ₐ[k] L)) :
    innerTwistEquiv e b h (.mk _ c) =
      .mk _ ((equiv k H L).symm (mapOver e.inv (equiv k H' L c)) * b) := by
  rw [innerTwistEquiv, Equiv.trans_apply, MonoidHom.TwistedConjClasses.congr_mk,
    MonoidHom.TwistedConjClasses.mulRightEquiv_mk, pointsEquiv_apply]

/-- The inverse bijection sends the class of `d` to the class of `ψ(d b⁻¹)`. -/
@[simp]
theorem innerTwistEquiv_symm_mk (d : WithConv (H →ₐ[k] L)) :
    (innerTwistEquiv e b h).symm (.mk _ d) =
      .mk _ ((equiv k H' L).symm (mapOver e.hom (equiv k H L (d * b⁻¹)))) := by
  rw [innerTwistEquiv, Equiv.symm_trans_apply, MonoidHom.TwistedConjClasses.mulRightEquiv_symm_mk,
    MonoidHom.TwistedConjClasses.congr_symm_mk, pointsEquiv_symm_apply]

/-- The bijection sends the class of `1` to the class of `b`. -/
theorem innerTwistEquiv_mk_one : innerTwistEquiv e b h (.mk _ 1) = .mk _ b := by
  rw [innerTwistEquiv_mk, map_one, map_one, map_one, one_mul]

/-- **Independence of the representative.** Replacing `ψ` by `ψ ∘ Ad(g)` replaces `b` by
`g⁻¹ b σ(g)` (`TauCeti.GaloisPoints.scalarConj_trans_conjIso`) and does not change the bijection. -/
theorem innerTwistEquiv_trans_conjIso (g : WithConv (H →ₐ[k] L))
    (h' : (e ≪≫ conjIso (equiv k H L g)).hom.hom.scalarConj σ =
      ((e ≪≫ conjIso (equiv k H L g)).hom ≫ (conjIso (equiv k H L
        (g⁻¹ * b * AlgHom.mapValue (σ : L →ₐ[k] L) g))).hom).hom) :
    innerTwistEquiv (e ≪≫ conjIso (equiv k H L g))
      (g⁻¹ * b * AlgHom.mapValue (σ : L →ₐ[k] L) g) h' = innerTwistEquiv e b h := by
  refine Equiv.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [innerTwistEquiv_mk, innerTwistEquiv_mk, Iso.trans_inv, mapOver_comp, mapOver_conjIso_inv,
    MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
  refine ⟨g⁻¹, ?_⟩
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
  group

include h in
/-- The isomorphism `ψ⁻¹` carries `x ↦ c σ(x) c⁻¹` to `x ↦ d σ(x) d⁻¹`, for `d = ψ⁻¹(c) b`. -/
private theorem pointsEquiv_comp_conj_comp_mapValue (c : WithConv (H' →ₐ[k] L)) :
    (pointsEquiv e : WithConv (H' →ₐ[k] L) →* WithConv (H →ₐ[k] L)).comp
        ((MulAut.conj c : WithConv (H' →ₐ[k] L) →* WithConv (H' →ₐ[k] L)).comp
          (AlgHom.mapValue (σ : L →ₐ[k] L))) =
      ((MulAut.conj (pointsEquiv e c * b) : WithConv (H →ₐ[k] L) →* WithConv (H →ₐ[k] L)).comp
        (AlgHom.mapValue (σ : L →ₐ[k] L))).comp
          (pointsEquiv e : WithConv (H' →ₐ[k] L) →* WithConv (H →ₐ[k] L)) := by
  refine MonoidHom.ext fun x ↦ ?_
  have hx := DFunLike.congr_fun (pointsEquiv_comp_mapValue e b h) x
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply] at hx ⊢
  rw [map_mul, map_mul, hx, map_inv, mul_inv_rev]
  simp only [mul_assoc]

end TwistedConjClasses

open TwistedConjClasses

/-- **Twisted centralizers of an inner twist.** Let `ψ : G_L ≅ G'_L` be an isomorphism with
coordinate map `e`, and let `b ∈ G(L)` satisfy `σ(ψ) = ψ ∘ Ad(b)`. For `c ∈ G'(L)`, the isomorphism
`ψ⁻¹` identifies the group of the `x ∈ G'(L)` with `x c = c σ(x)` with the group of the `y ∈ G(L)`
with `y d = d σ(y)`, where `d = ψ⁻¹(c) b`. -/
noncomputable def twistedCentralizerInnerTwistEquiv (c : WithConv (H' →ₐ[k] L)) :
    (σ : L →ₐ[k] L).twistedCentralizer c ≃* (σ : L →ₐ[k] L).twistedCentralizer
      ((equiv k H L).symm (mapOver e.inv (equiv k H' L c)) * b) :=
  (MulEquiv.subgroupCongr (twistedCentralizer_eq_fixedSubgroup _ c)).trans <|
    (fixedSubgroupCongr (G := WithConv (H' →ₐ[k] L)) (G' := WithConv (H →ₐ[k] L)) (pointsEquiv e)
      (pointsEquiv_comp_conj_comp_mapValue e b h c)).trans <|
      MulEquiv.subgroupCongr <| (twistedCentralizer_eq_fixedSubgroup _ _).symm.trans <|
        congrArg _ (congrArg (· * b) (pointsEquiv_apply e c))

/-- The isomorphism of twisted centralizers is `ψ⁻¹` on points. -/
@[simp]
theorem coe_twistedCentralizerInnerTwistEquiv_apply (c : WithConv (H' →ₐ[k] L))
    (x : (σ : L →ₐ[k] L).twistedCentralizer c) :
    (twistedCentralizerInnerTwistEquiv e b h c x : WithConv (H →ₐ[k] L)) =
      (equiv k H L).symm (mapOver e.inv (equiv k H' L x)) := by
  refine Eq.trans ?_ (pointsEquiv_apply e _)
  simp [twistedCentralizerInnerTwistEquiv]

/-- The inverse isomorphism of twisted centralizers is `ψ` on points. -/
@[simp]
theorem coe_twistedCentralizerInnerTwistEquiv_symm_apply (c : WithConv (H' →ₐ[k] L))
    (y : (σ : L →ₐ[k] L).twistedCentralizer
      ((equiv k H L).symm (mapOver e.inv (equiv k H' L c)) * b)) :
    ((twistedCentralizerInnerTwistEquiv e b h c).symm y : WithConv (H' →ₐ[k] L)) =
      (equiv k H' L).symm (mapOver e.hom (equiv k H L y)) := by
  refine Eq.trans ?_ (pointsEquiv_symm_apply e _)
  simp [twistedCentralizerInnerTwistEquiv]

end AlgHom
