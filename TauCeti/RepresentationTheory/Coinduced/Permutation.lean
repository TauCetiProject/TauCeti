/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# The maps out of a transitive permutation representation are coinduced

Let a group `G` act transitively on a set `X`, let `x` be a point of `X`, and let `M` be a
representation of `G`. A linear map `F : k[X] → M` is determined by the function
`g ↦ g • F [g⁻¹ • x]`, and these functions are the vectors of the representation coinduced from the
restriction of `M` to the stabilizer of `x`. This gives an isomorphism of representations
`Hom(k[X], M) ≅ Coind_{Stab x}^G Res M`, the adjunct of the evaluation `F ↦ F [x]`.

## Main definitions

* `TauCeti.ihomOfMulActionIsoCoind`: the isomorphism `Hom(k[X], M) ≅ Coind_{Stab x}^G Res M`.

## Main results

* `TauCeti.resCoindToHom_stabilizerEvalHom_hom_apply`: the isomorphism sends `F` to
  `g ↦ g • F [g⁻¹ • x]`.
* `TauCeti.isIso_resCoindToHom_stabilizerEvalHom`: the adjunct of the evaluation at `x` is an
  isomorphism.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §5.
-/

public section

noncomputable section

open CategoryTheory MulAction

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

/-- The adjunct of the evaluation at `x` sends a linear map `F : k[X] → M` to the function
`g ↦ g • F [g⁻¹ • x]`. -/
theorem resCoindToHom_stabilizerEvalHom_hom_apply (x : X) (M : Rep.{u} k G)
    (F : MonoidAlgebra k X →ₗ[k] M) (g : G) :
    ((Rep.resCoindToHom (stabilizer G x).subtype _ _ (stabilizerEvalHom x M)).hom F).val g =
      M.ρ g (F (MonoidAlgebra.single (g⁻¹ • x) 1)) :=
  (Rep.resCoindToHom_hom_apply_coe _ _ _ _ F g).trans
    ((stabilizerEvalHom_hom_apply x M _).trans
      (Representation.linHom_ofMulAction_apply_single M.ρ g F x))

/-- **The maps out of a transitive permutation representation are coinduced.** For a transitive
action, the adjunct `Hom(k[X], M) ⟶ Coind_{Stab x}^G Res M` of the evaluation at `x` is an
isomorphism. -/
instance isIso_resCoindToHom_stabilizerEvalHom [IsPretransitive G X] (x : X) (M : Rep.{u} k G) :
    IsIso (Rep.resCoindToHom (stabilizer G x).subtype _ _ (stabilizerEvalHom x M)) := by
  -- `Hom(k[X], M)` is the product of copies of `M` over `X`, and `g` carries the factor at `y` to
  -- the factor at `g • y`.
  let e : (MonoidAlgebra k X →ₗ[k] M) ≃ (X → M) :=
    ((MonoidAlgebra.basis X k).constr ℕ).symm.toEquiv
  have he (F : MonoidAlgebra k X →ₗ[k] M) (y : X) : e F y = F (MonoidAlgebra.single y 1) := by
    simp [e, Module.Basis.constr]
  have hb := resCoindToHom_bijective_of_transport (p := (id : X → X)) (w := x)
    (fun g _ _ _ ↦ Equiv.ofBijective _ (M.ρ.apply_bijective g)) (stabilizerEvalHom x M) e
    (fun g F i j h ↦ (he _ j).trans <|
      (Representation.linHom_ofMulAction_apply_single M.ρ g F j).trans <| by
      rw [show g⁻¹ • j = i from inv_smul_eq_iff.mpr h]
      exact congrArg (M.ρ g) (he F i).symm)
    (Equiv.refl M) (fun F ↦ (stabilizerEvalHom_hom_apply x M F).trans (he F x).symm)
    (fun i ↦ (exists_smul_eq G i x).imp fun _ ↦ Eq.symm)
    (fun g ↦ ⟨g⁻¹ • x, (smul_inv_smul g x).symm⟩)
  have : Mono (Rep.resCoindToHom (stabilizer G x).subtype _ _ (stabilizerEvalHom x M)) :=
    (Rep.mono_iff_injective _).2 hb.1
  have : Epi (Rep.resCoindToHom (stabilizer G x).subtype _ _ (stabilizerEvalHom x M)) :=
    (Rep.epi_iff_surjective _).2 hb.2
  exact isIso_of_mono_of_epi _

/-- For a transitive action and a point `x`, the isomorphism of representations
`Hom(k[X], M) ≅ Coind_{Stab x}^G Res M`, the adjunct of the evaluation at `x`. It sends `F` to
`g ↦ g • F [g⁻¹ • x]` (`TauCeti.resCoindToHom_stabilizerEvalHom_hom_apply`). -/
def ihomOfMulActionIsoCoind [IsPretransitive G X] (x : X) (M : Rep.{u} k G) :
    (Rep.ihom (Rep.ofMulAction k G X)).obj M ≅
      Rep.coind (stabilizer G x).subtype (Rep.res (stabilizer G x).subtype M) :=
  asIso (Rep.resCoindToHom (stabilizer G x).subtype _ _ (stabilizerEvalHom x M))

/-- The isomorphism is the adjunct of the evaluation at `x`. -/
@[simp]
theorem ihomOfMulActionIsoCoind_hom [IsPretransitive G X] (x : X) (M : Rep.{u} k G) :
    (ihomOfMulActionIsoCoind x M).hom =
      Rep.resCoindToHom (stabilizer G x).subtype _ _ (stabilizerEvalHom x M) :=
  asIso_hom _

end TauCeti
