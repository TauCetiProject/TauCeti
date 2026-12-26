/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Base change of the standard chain incidence scheme

Let `O'` be an algebra over a commutative ring `O`, let `π ∈ O`, and let `π' ∈ O'` be the image of
`π`. The transitions of the standard periodic lattice chain `a` over `O'` for the parameter `π'` are
the base changes of the transitions over `O` for `π`. So the incidence scheme
`TauCeti.AlgebraicGeometry.standardChainScheme O' π' q a` is the base change to `O'` of
`TauCeti.AlgebraicGeometry.standardChainScheme O π q a`, for every quotient rank `q`. For instance,
if `O` is a discrete valuation ring with uniformizer `π`, then the special fibre is the incidence
scheme over the residue field for the parameter `0`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainSchemeBaseChangeHom q a hπ`: the projection from the
  incidence scheme over `O'` to the one over `O`.

## Main results

* `TauCeti.AlgebraicGeometry.isPullback_standardChainSchemeBaseChangeHom`: the incidence scheme
  commutes with base change.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27, for the local model as a functor on algebras over the base.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ} {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] {π : O} {π' : O'}

/-- Extension of scalars on coordinates intertwines the transitions of the standard lattice chain
for `π` and for its image `π'`. -/
theorem standardChainTransition_comp_compLeft_linearMap (hπ : algebraMap O O' π = π')
    (a : Fin r → Fin h) (i : Fin r) :
    (standardChainTransition O' π' a i).restrictScalars O ∘ₗ
        (Algebra.linearMap O O').compLeft (Fin h) =
      (Algebra.linearMap O O').compLeft (Fin h) ∘ₗ standardChainTransition O π a i := by
  subst hπ
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  by_cases hk : k ∈ standardChainStep a i <;> simp [hk]

variable (q : ℕ) (a : Fin r → Fin h) (hπ : algebraMap O O' π = π')

/-- The projection from the incidence scheme over `O'` for the image `π'` of `π` to the incidence
scheme over `O` for `π`: on points it is the identification `A ⊗[O'] O'^h ≃ A ⊗[O] O^h`. -/
noncomputable def standardChainSchemeBaseChangeHom :
    (standardChainScheme O' π' q a).left ⟶ (standardChainScheme O π q a).left :=
  ((IsBaseChange.linearMap O O').finitePow (Fin h)).transitionSchemeHom (fun _ ↦ q)
    (finRotate r) id (standardChainTransition_comp_compLeft_linearMap hπ a)

/-- The projection between the incidence schemes lies over `Spec O' ⟶ Spec O`. -/
@[reassoc (attr := simp)]
theorem standardChainSchemeBaseChangeHom_toSpec :
    standardChainSchemeBaseChangeHom q a hπ ≫ (standardChainScheme O π q a).hom =
      (standardChainScheme O' π' q a).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap O O')) :=
  IsBaseChange.transitionSchemeHom_toSpec _ _ _ _ _

/-- The projection between the incidence schemes is compatible with the base change of each
Grassmannian. -/
@[reassoc (attr := simp)]
theorem standardChainSchemeBaseChangeHom_π (i : Fin r) :
    standardChainSchemeBaseChangeHom q a hπ ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ q) (finRotate r) id
          (standardChainTransition O π a) i =
      transitionSchemeπ O' (Fin h → O') (fun _ ↦ q) (finRotate r) id
          (standardChainTransition O' π' a) i ≫
        ((IsBaseChange.linearMap O O').finitePow (Fin h)).grassmannianSchemeHom q :=
  IsBaseChange.transitionSchemeHom_π _ _ _ _ _ _

/-- **The incidence scheme commutes with base change.** For the image `π'` of `π` in an `O`-algebra
`O'`, the incidence scheme of the standard lattice chain over `O'` is the pullback of the one over
`O`. -/
theorem isPullback_standardChainSchemeBaseChangeHom :
    IsPullback (standardChainSchemeBaseChangeHom q a hπ) (standardChainScheme O' π' q a).hom
      (standardChainScheme O π q a).hom (Spec.map (CommRingCat.ofHom (algebraMap O O'))) :=
  IsBaseChange.isPullback_transitionSchemeHom _ _ _ _ _

end TauCeti.AlgebraicGeometry
