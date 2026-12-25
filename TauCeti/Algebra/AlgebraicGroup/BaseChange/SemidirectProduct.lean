/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.GroupTheory.SemidirectProduct
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Algebraic conjugation in a semidirect product after base change

Suppose a group acts on the points of an affine group by automorphisms defined over
the base ring. An element of the semidirect product over a larger ring conjugates
the first factor by an algebraic automorphism over that larger ring. In an L-group this
applies to the image of the real Weil generator, even when its first component
is defined only over the complex numbers.

The calculation uses the scalar extension of the action followed by inner
conjugation. Only the action of the component in question needs a lift.
-/

public section

open TauCeti
open scoped SemidirectProduct TensorProduct

namespace SemidirectProduct

variable {k K H Γ : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [CommSemiring H] [HopfAlgebra k H] [Group Γ]
  {φ : Γ →* MulAut (WithConv (H →ₐ[k] K))}

local notation "extendPoints" =>
  AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)

/-- If the action of the second component is induced by a bialgebra endomorphism,
conjugation on the first factor is induced by the scalar extension of that endomorphism
composed on coordinate rings with the pullback of inner conjugation. -/
theorem mul_inl_mul_inv_baseChange (g : WithConv (H →ₐ[k] K) ⋊[φ] Γ) (f : H →ₐc[k] H)
    (hf : ∀ a, φ g.right a = f.mapDomain a) (x : WithConv (K ⊗[k] H →ₐ[K] K)) :
    g * inl ((extendPoints).symm x) * g⁻¹ =
      inl ((extendPoints).symm
        (((_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) f).comp
          (TauCeti.HopfAlgebra.pointConjugationBialgEquiv
            ((extendPoints) g.left)).toBialgHom).mapDomain x)) := by
  rw [mul_inl_mul_inv, hf, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    TauCeti.HopfAlgebra.mapDomain_pointConjugationBialgEquiv, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply, map_mul (extendPoints).symm,
    map_mul (extendPoints).symm, map_inv (extendPoints).symm, MulEquiv.symm_apply_apply,
    BialgHom.baseChangePointsMulEquiv_symm_mapDomain]

end SemidirectProduct

open CategoryTheory SemidirectProduct

namespace TauCeti.CommHopfAlgCat

variable {k K Γ Δ : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat k} [Group Γ] [Monoid Δ]

/-- For an action on points pulled back from automorphisms of the coordinate algebra,
every element of the semidirect product acts by algebraic conjugation on the first factor
after base change. -/
theorem exists_bialgEquiv_mul_inl_mul_inv (ρ : Δ →* Aut H) (η : Γ →* Δ)
    (g : WithConv (H →ₐ[k] K) ⋊[(pointsAction ρ K).comp η] Γ) :
    ∃ σ : K ⊗[k] H ≃ₐc[K] K ⊗[k] H, ∀ x : WithConv (K ⊗[k] H →ₐ[K] K),
      g * inl ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)).symm x) *
          g⁻¹ =
        inl ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)).symm
          (σ.toBialgHom.mapDomain x)) := by
  let e := ((ρ (η g.right))⁻¹).asIso
  let u := _root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) e.hom.hom
  let a := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K) g.left
  let v := TauCeti.HopfAlgebra.pointConjugationBialgEquiv a
  let f := u.comp v.toBialgHom
  have hu : Function.Bijective u := by
    -- On the underlying modules the bialgebra tensor map is the tensor of the linear maps.
    exact _root_.TensorProduct.map_bijective (f := LinearMap.id (R := k) (M := K))
      (g := e.hom.hom.toLinearMap) Function.bijective_id
      (ConcreteCategory.bijective_of_isIso e.hom)
  have hf : Function.Bijective f := hu.comp v.bijective
  refine ⟨BialgEquiv.ofBijective f hf, ?_⟩
  have he : (BialgEquiv.ofBijective f hf).toBialgHom = f :=
    DFunLike.ext _ _ fun x ↦ congrFun (BialgEquiv.coe_ofBijective f hf) x
  rw [he]
  exact mul_inl_mul_inv_baseChange g e.hom.hom (pointsAction_apply ρ (η g.right))

end TauCeti.CommHopfAlgCat
