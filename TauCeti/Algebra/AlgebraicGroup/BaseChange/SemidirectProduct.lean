/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# Algebraic conjugation in a semidirect product after base change

Suppose a group acts on the points of an affine group by automorphisms defined over
the base ring. An element of the semidirect product over a larger ring conjugates
the first factor by an algebraic automorphism over that larger ring. In an L-group this
applies to the image of the real Weil generator, even when its first component
is defined only over the complex numbers.

The calculation uses the scalar extension of the action followed by inner
conjugation. The formulas hold on points over every algebra of the larger ring,
so they determine the conjugation even when rational points are sparse.

`TauCeti.CommHopfAlgCat.semidirectConjugationBialgEquiv` gives the automorphism
of the coordinate algebra. `TauCeti.CommHopfAlgCat.mul_inl_mul_inv_eq_mapDomain`
identifies its action on points.
-/

public section

open TauCeti
open scoped SemidirectProduct TensorProduct

namespace SemidirectProduct

variable {k K R H Γ : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [CommSemiring R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]
  [CommSemiring H] [HopfAlgebra k H] [Group Γ]
  {φ : Γ →* MulAut (WithConv (H →ₐ[k] R))}

local notation "extendPoints" =>
  AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := R)

/-- If the action of `γ` on `R`-points is induced by a bialgebra endomorphism,
conjugation by the pair of a `K`-point and `γ` acts on the normal factor by pullback
along the scalar extension of that endomorphism composed with inner conjugation
on the coordinate ring. Only the given component needs an algebraic lift. -/
theorem mul_inl_mul_inv_baseChange (a : WithConv (H →ₐ[k] K)) (γ : Γ) (f : H →ₐc[k] H)
    (hf : ∀ b, φ γ b = f.mapDomain b) (x : WithConv (K ⊗[k] H →ₐ[K] R)) :
    let z : WithConv (H →ₐ[k] R) ⋊[φ] Γ := ⟨AlgHom.mapValue (IsScalarTower.toAlgHom k K R) a, γ⟩
    z * inl ((extendPoints).symm x) * z⁻¹ =
      inl ((extendPoints).symm
        (((_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) f).comp
          (TauCeti.HopfAlgebra.pointConjugationBialgEquiv
            (AlgHom.baseChangePointsMulEquiv (K := K) a)).toBialgHom).mapDomain x)) := by
  dsimp only
  rw [mul_inl_mul_inv]
  dsimp only
  rw [hf, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    TauCeti.HopfAlgebra.mapDomain_pointConjugationBialgEquiv, map_mul (extendPoints).symm,
    map_mul (extendPoints).symm, map_inv (extendPoints).symm,
    AlgHom.baseChangePointsMulEquiv_symm_mapValue, MulEquiv.symm_apply_apply,
    BialgHom.baseChangePointsMulEquiv_symm_mapDomain]
  -- Restricting the structure map from K to R gives the same map of k-algebras.
  rfl

end SemidirectProduct

open CategoryTheory SemidirectProduct

namespace TauCeti.CommHopfAlgCat

variable {k K Γ Δ : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat k} [Group Γ] [Monoid Δ]
  (ρ : Δ →* Aut H) (η : Γ →* Δ)
  (g : WithConv (H →ₐ[k] K) ⋊[(pointsAction ρ K).comp η] Γ)

/-- The pullback of conjugation on the normal factor by `g`, defined over `K`.
On points the second component acts first, followed by conjugation by the first
component. On coordinate rings these maps compose in the reverse order. -/
noncomputable def semidirectConjugationBialgEquiv : K ⊗[k] H ≃ₐc[K] K ⊗[k] H :=
  (TauCeti.HopfAlgebra.pointConjugationBialgEquiv
    (AlgHom.baseChangePointsMulEquiv (K := K) g.left)).trans
      ((_root_.CommHopfAlgCat.ofIso ((ρ (η g.right))⁻¹).asIso).baseChange K)

/-- The two pullbacks on coordinate rings, with the inverse of the acting automorphism
because the action on points is by precomposition. -/
@[simp]
theorem semidirectConjugationBialgEquiv_toBialgHom :
    (semidirectConjugationBialgEquiv ρ η g).toBialgHom =
      (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K)
        ((ρ (η g.right))⁻¹).asIso.hom.hom).comp
        (TauCeti.HopfAlgebra.pointConjugationBialgEquiv
          (AlgHom.baseChangePointsMulEquiv (K := K) g.left)).toBialgHom := by
  -- The group and the base ring may live in different universes here.
  have he (e : H ≅ H) : (_root_.CommHopfAlgCat.ofIso e).toBialgHom = e.hom.hom :=
    DFunLike.ext _ _ (_root_.CommHopfAlgCat.ofIso_apply e)
  rw [semidirectConjugationBialgEquiv, BialgEquiv.trans_toBialgHom,
    BialgEquiv.toBialgHom_baseChange, he]

/-- The same coordinate automorphism over `K` induces conjugation by the image of `g`
on points over every `K`-algebra `R`. -/
theorem mul_inl_mul_inv_eq_mapDomain {R : Type*} [CommRing R] [Algebra K R] [Algebra k R]
    [IsScalarTower k K R] (x : WithConv (K ⊗[k] H →ₐ[K] R)) :
    let z : WithConv (H →ₐ[k] R) ⋊[(pointsAction ρ R).comp η] Γ :=
      ⟨AlgHom.mapValue (IsScalarTower.toAlgHom k K R) g.left, g.right⟩
    z * inl ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := R)).symm x) *
        z⁻¹ =
      inl ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := R)).symm
        ((semidirectConjugationBialgEquiv ρ η g).toBialgHom.mapDomain x)) := by
  rw [semidirectConjugationBialgEquiv_toBialgHom]
  exact mul_inl_mul_inv_baseChange (φ := (pointsAction ρ R).comp η) g.left g.right
    ((ρ (η g.right))⁻¹).asIso.hom.hom (pointsAction_apply ρ (η g.right)) x

end TauCeti.CommHopfAlgCat
