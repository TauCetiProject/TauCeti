/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.HomOfAlgHom

/-!
# Automorphisms of a regular proper curve and of its function field

Let `X` be a regular proper curve over a field `k`. Its automorphisms, the isomorphisms
`X ≅ X` of schemes over `k`, act on the function field `k(X)` by pulling back rational functions,
and this identifies the automorphism group of `X` with the opposite of the group of
`k`-automorphisms of `k(X)`
(`TauCeti.AlgebraicGeometry.RegularProperCurveCat.autMulEquiv`). Pulling back reverses the order
of composition, hence the opposite group. Faithfulness of the action on rational functions is
the fact that a morphism of regular proper curves is determined by its pullback
(`TauCeti.AlgebraicGeometry.RegularProperCurveCat.functionFieldAlgHom_injective`), and every
`k`-automorphism of `k(X)` is realised by the isomorphism of curves it induces
(`AlgebraicGeometry.Scheme.isoOfFunctionFieldAlgEquiv`).

## Main definitions

* `CategoryTheory.Aut.functionFieldAut`: the `k`-automorphism of `k(X)` given by pulling back
  rational functions along an automorphism of `X`.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.autMulEquiv`: the anti-isomorphism
  `Aut X ≃* (k(X) ≃ₐ[k] k(X))ᵐᵒᵖ`.

## Main results

* `CategoryTheory.Aut.functionFieldAut_mul`: the pullback along a composite automorphism is the
  composite of the pullbacks in the opposite order.
* `CategoryTheory.Aut.functionFieldAut_injective`: an automorphism of `X` is determined by its
  action on rational functions.
* `CategoryTheory.Aut.functionFieldAut_surjective`: every `k`-automorphism of `k(X)` is the
  pullback along an automorphism of `X`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary I.6.12.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry RegularProperCurveCat

universe u

namespace CategoryTheory.Aut

variable {k : Type u} [Field k] {X : RegularProperCurveCat k}

/-- The `k`-automorphism of the function field `k(X)` given by pulling back rational functions
along an automorphism `e` of the regular proper curve `X`. -/
noncomputable def functionFieldAut (e : Aut X) :
    X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField :=
  AlgEquiv.ofAlgHom (e.asIso.hom.hom.functionFieldAlgHom k) (e.asIso.inv.hom.functionFieldAlgHom k)
    (by simpa only [comp_hom, id_hom, Scheme.Hom.functionFieldAlgHom_comp,
      Scheme.Hom.functionFieldAlgHom_id] using
        congrArg (fun f : X ⟶ X ↦ f.hom.functionFieldAlgHom k) e.asIso.hom_inv_id)
    (by simpa only [comp_hom, id_hom, Scheme.Hom.functionFieldAlgHom_comp,
      Scheme.Hom.functionFieldAlgHom_id] using
        congrArg (fun f : X ⟶ X ↦ f.hom.functionFieldAlgHom k) e.asIso.inv_hom_id)

/-- The automorphism `functionFieldAut e` of `k(X)` pulls rational functions back along `e`. -/
@[simp]
theorem functionFieldAut_apply (e : Aut X) (a : X.toScheme.functionField) :
    functionFieldAut e a = e.asIso.hom.hom.functionFieldMap a :=
  Scheme.Hom.functionFieldAlgHom_apply k _ a

/-- The underlying `k`-algebra homomorphism of `functionFieldAut e` is the pullback of rational
functions along `e`. -/
@[simp]
theorem functionFieldAut_toAlgHom (e : Aut X) :
    (functionFieldAut e : X.toScheme.functionField →ₐ[k] X.toScheme.functionField) =
      e.asIso.hom.hom.functionFieldAlgHom k :=
  (rfl)

/-- The inverse of `functionFieldAut e` pulls rational functions back along the inverse of
`e`. -/
@[simp]
theorem functionFieldAut_symm_apply (e : Aut X) (a : X.toScheme.functionField) :
    (functionFieldAut e).symm a = e.asIso.inv.hom.functionFieldMap a :=
  Scheme.Hom.functionFieldAlgHom_apply k _ a

/-- The identity of `X` acts trivially on rational functions. -/
@[simp]
theorem functionFieldAut_one : functionFieldAut (1 : Aut X) = 1 := by
  ext a
  simp

/-- **Pulling back reverses composition**: the pullback along `e * e'`, which applies `e'` first,
is the pullback along `e` followed by the pullback along `e'`. -/
@[simp]
theorem functionFieldAut_mul (e e' : Aut X) :
    functionFieldAut (e * e') = functionFieldAut e' * functionFieldAut e := by
  ext a
  simp

/-- The pullback along the inverse of an automorphism is the inverse of its pullback. -/
@[simp]
theorem functionFieldAut_inv (e : Aut X) : functionFieldAut e⁻¹ = (functionFieldAut e)⁻¹ := by
  ext a
  simp [AlgEquiv.aut_inv]

/-- **An automorphism of a regular proper curve is determined by its action on rational
functions.** -/
theorem functionFieldAut_injective :
    Function.Injective (functionFieldAut : Aut X → _) := fun e e' h ↦
  Aut.ext <| Iso.ext <| functionFieldAlgHom_injective <| by
    simpa only [functionFieldAut_toAlgHom] using congrArg AlgEquiv.toAlgHom h

/-- **Every `k`-automorphism of the function field of a regular proper curve is the pullback of
rational functions along an automorphism of the curve.** -/
theorem functionFieldAut_surjective :
    Function.Surjective (functionFieldAut : Aut X → _) := fun σ ↦
  ⟨.of (isoMk (Scheme.isoOfFunctionFieldAlgEquiv
      (Scheme.IsCurveOver.valuationRing_stalk k X.toScheme)
      (Scheme.IsCurveOver.valuationRing_stalk k X.toScheme) σ)), by
    ext a
    simp⟩

end CategoryTheory.Aut

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

open CategoryTheory Aut

variable {k : Type u} [Field k] {X : RegularProperCurveCat k}

variable (X) in
/-- **The automorphism group of a regular proper curve is anti-isomorphic to the automorphism
group of its function field**: pulling back rational functions identifies the automorphisms of
`X` over `k` with the opposite of the group of `k`-automorphisms of `k(X)`. -/
noncomputable def autMulEquiv :
    Aut X ≃* (X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField)ᵐᵒᵖ :=
  MulEquiv.ofBijective
    ({ toFun e := MulOpposite.op (functionFieldAut e)
       map_one' := by simp
       map_mul' e e' := by simp } :
      Aut X →* (X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField)ᵐᵒᵖ)
    ⟨MulOpposite.op_injective.comp functionFieldAut_injective,
      MulOpposite.op_surjective.comp functionFieldAut_surjective⟩

/-- The anti-isomorphism `autMulEquiv X` sends an automorphism to its pullback of rational
functions. -/
@[simp]
theorem autMulEquiv_apply (e : Aut X) : autMulEquiv X e = MulOpposite.op (functionFieldAut e) :=
  (rfl)

/-- The automorphism of `X` corresponding to a `k`-automorphism `σ` of `k(X)` pulls rational
functions back by `σ`. -/
@[simp]
theorem functionFieldAut_autMulEquiv_symm (σ : (X.toScheme.functionField ≃ₐ[k]
    X.toScheme.functionField)ᵐᵒᵖ) : functionFieldAut ((autMulEquiv X).symm σ) = σ.unop := by
  rw [← MulOpposite.unop_op (functionFieldAut _), ← autMulEquiv_apply, MulEquiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.RegularProperCurveCat
