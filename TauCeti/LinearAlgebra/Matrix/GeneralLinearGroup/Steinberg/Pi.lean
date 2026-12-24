/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Prod

/-!
# `K₂` of a finite product of rings

For a finite family of rings `R j`, algebraic `K₂` of the product ring is the product of the `K₂`
groups,

  `K₂(Π j, R j) ≃* Π j, K₂(R j)`,

with components the maps induced by the evaluations `Π j, R j → R j`. This is the finite form of
the product formula `TauCeti.AlgebraicK2.prodEquiv` for two rings, from which it follows by
induction on the number of factors.

## Main definitions

* `TauCeti.AlgebraicK2.piEquiv`: `K₂(Π j, R j) ≃* Π j, K₂(R j)` for a finite family of rings.

## Main results

* `TauCeti.AlgebraicK2.piEquiv_apply`: the components of the isomorphism are the maps induced by
  the evaluations.
* `TauCeti.AlgebraicK2.map_evalRingHom_piEquiv_symm`: the inverse sends a family of classes to the
  class with these components.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §5.
-/

public section

noncomputable section

namespace TauCeti.AlgebraicK2

universe u w

/-- The maps induced by the evaluations identify `K₂` of a finite product with the product of the
`K₂` groups. -/
private theorem bijective_pi_map_evalRingHom (J : Type w) [Finite J] :
    ∀ (R : J → Type u) [∀ j, Ring (R j)],
      Function.Bijective (MonoidHom.pi fun j ↦ map (Pi.evalRingHom R j)) := by
  induction J using Finite.induction_empty_option with
  | h_empty =>
    intro R _
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  | of_equiv e ih =>
    intro R _
    -- Reindex the product along `e`.
    let r : (∀ j, R j) ≃+* ∀ i, R (e i) := RingEquiv.piCongrLeft' R e.symm
    have hr (i) : (Pi.evalRingHom (fun i ↦ R (e i)) i).comp (r : (∀ j, R j) →+* ∀ i, R (e i)) =
        Pi.evalRingHom R (e i) := RingHom.ext fun x ↦ by simp [r]
    have key : Equiv.piCongrLeft' (fun j ↦ AlgebraicK2 (R j)) e.symm ∘
          MonoidHom.pi (fun j ↦ map (Pi.evalRingHom R j)) =
        MonoidHom.pi (fun i ↦ map (Pi.evalRingHom (fun i ↦ R (e i)) i)) ∘ mapEquiv r := by
      funext x i
      simp only [Function.comp_apply, MonoidHom.pi_apply, mapEquiv_apply, map_map, hr,
        Equiv.piCongrLeft'_apply, Equiv.symm_symm]
    exact ((Equiv.piCongrLeft' (fun j ↦ AlgebraicK2 (R j)) e.symm).comp_bijective _).1
      (key ▸ (ih fun i ↦ R (e i)).comp (mapEquiv r).bijective)
  | h_option ih =>
    intro R _
    -- Split off the factor `none`.
    let r := RingEquiv.piOptionEquivProd (R := R)
    have hnone : (RingHom.fst _ _).comp (r : (∀ j, R j) →+* R none × ∀ i, R (some i)) =
        Pi.evalRingHom R none :=
      RingHom.ext fun x ↦ by simp [r]
    have hsome (i) : (Pi.evalRingHom (fun i ↦ R (some i)) i).comp ((RingHom.snd _ _).comp
        (r : (∀ j, R j) →+* R none × ∀ i, R (some i))) = Pi.evalRingHom R (some i) :=
      RingHom.ext fun x ↦ by simp [r]
    have key : Equiv.piOptionEquivProd ∘ MonoidHom.pi (fun j ↦ map (Pi.evalRingHom R j)) =
        Prod.map id (MonoidHom.pi fun i ↦ map (Pi.evalRingHom (fun i ↦ R (some i)) i)) ∘
          prodEquiv _ _ ∘ mapEquiv r := by
      funext x
      refine Prod.ext ?_ (funext fun i ↦ ?_) <;>
        simp only [Function.comp_apply, MonoidHom.pi_apply, mapEquiv_apply, map_map,
          prodEquiv_apply, Prod.map_fst, Prod.map_snd, id_eq, hnone, hsome,
          Equiv.piOptionEquivProd_apply]
    exact (Equiv.piOptionEquivProd.comp_bijective _).1 <| key ▸
      (Function.bijective_id.prodMap (ih fun i ↦ R (some i))).comp
        ((prodEquiv _ _).bijective.comp (mapEquiv r).bijective)

variable {J : Type w} [Finite J] (R : J → Type u) [∀ j, Ring (R j)]

/-- **`K₂` of a finite product of rings** is the product of the `K₂` groups:
`K₂(Π j, R j) ≃* Π j, K₂(R j)`, with components the maps induced by the evaluations. -/
def piEquiv : AlgebraicK2 (∀ j, R j) ≃* ∀ j, AlgebraicK2 (R j) :=
  MulEquiv.ofBijective _ (bijective_pi_map_evalRingHom J R)

variable {R}

/-- The components of `AlgebraicK2.piEquiv` are the maps induced by the evaluations. -/
@[simp]
theorem piEquiv_apply (x : AlgebraicK2 (∀ j, R j)) (j : J) :
    piEquiv R x j = map (Pi.evalRingHom R j) x :=
  (rfl)

/-- The inverse of `AlgebraicK2.piEquiv` sends a family of classes to the class whose images under
the evaluations are the given ones. -/
@[simp]
theorem map_evalRingHom_piEquiv_symm (y : ∀ j, AlgebraicK2 (R j)) (j : J) :
    map (Pi.evalRingHom R j) ((piEquiv R).symm y) = y j := by
  rw [← piEquiv_apply, MulEquiv.apply_symm_apply]

end TauCeti.AlgebraicK2
