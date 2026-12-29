/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.Algebra.Homology.ModuleCat.DualCokernel
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.FiniteProjective

/-!
# Global sections of a flat family are corepresentable

Let `X` be a scheme over a Noetherian ring `R` and `M` a quasi-coherent sheaf on `X`, flat over `R`
and with finite cohomology. The formation of `H⁰(X, M)` need not commute with base change, but the
functor `R' ↦ H⁰(X ×_R R', M_{R'})` on `R`-algebras is corepresented by a finite `R`-module `Q`:
there are isomorphisms `Hom_R(Q, R') ≃ H⁰(X ×_R R', M_{R'})`, compatible with the base change maps
(`TauCeti.AlgebraicGeometry.exists_finite_linearEquiv_cohomology_zero_pullback`). If `Q` is
projective, then `H⁰(X, M)` is the dual of `Q` and its formation commutes with all base changes.

The module `Q` need not be projective, and `R` may have nilpotents. This makes it possible to give
a scheme structure to the loci in `Spec R` cut out by conditions on the sections of `M`, through
ideals attached to `Q` such as its annihilator.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* III, 7.7.6 and 7.8.
* D. Mumford, *Abelian Varieties*, §5 and §10.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] (M : X.Modules)
  [M.IsQuasicoherent]

/-- **Global sections of a flat family are corepresentable** (EGA III, 7.7.6). Let `R` be a
Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent
sheaf on `X` with stalks flat over `R` and finitely generated cohomology. There are a finite
`R`-module `Q` and an isomorphism `e : Hom_R(Q, R) ≃ H⁰(X, M)` such that for every base change
`g : Y = X ×_R R' ⟶ X` there is an isomorphism `e' : Hom_R(Q, R') ≃ H⁰(Y, g^* M)`, under which the
base change map becomes composition with `R → R'`. If `Q` is projective, then the canonical map
`R' ⊗ H⁰(X, M) ⟶ H⁰(Y, g^* M)` is bijective for every such base change. -/
theorem exists_finite_linearEquiv_cohomology_zero_pullback
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q)
      (e : (Q →ₗ[R] R) ≃ₗ[R] Cohomology M 0), Module.Finite R Q ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        (∃ e' : (Q →ₗ[R] R') ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) 0,
          ∀ φ, cohomologyBaseChange H.toCommSq M 0 (1 ⊗ₜ e φ) =
            e' (Algebra.linearMap R R' ∘ₗ φ)) ∧
        (Module.Projective R Q → Function.Bijective (cohomologyBaseChange H.toCommSq M 0)) := by
  obtain ⟨P, e, hP₀, hP, h⟩ := exists_finite_projective_complex_cohomologyBaseChange M hM hfin
  have (i : ℤ) : Module.Finite R (P.X i) := (hP i).1
  have (i : ℤ) : Module.Projective R (P.X i) := (hP i).2
  have hprev := CochainComplex.prev ℤ ((0 : ℕ) : ℤ)
  have hnext := CochainComplex.next ℤ ((0 : ℕ) : ℤ)
  have hd : P.d (((0 : ℕ) : ℤ) - 1) ((0 : ℕ) : ℤ) = 0 :=
    (P.isZero_of_isStrictlyGE 0 _ (by simp)).eq_of_src _ _
  let E := P.homologyEquivDualDualCokernel hprev hnext hd
  refine ⟨_, inferInstance, inferInstance, E.symm ≪≫ₗ e 0, inferInstance, fun R' _ _ Y _ g H ↦ ?_⟩
  obtain ⟨e₁, he₁⟩ := h R' Y g H 0
  let E' := P.homologyExtendScalarsEquivHomDualCokernel hprev hnext hd R'
  have key (φ) : cohomologyBaseChange H.toCommSq M 0 (1 ⊗ₜ (E.symm ≪≫ₗ e 0) φ) =
      (E'.symm ≪≫ₗ e₁) (Algebra.linearMap R R' ∘ₗ φ) := by
    have h₁ := LinearMap.congr_fun he₁ (1 ⊗ₜ E.symm φ)
    have h₂ := P.homologyExtendScalarsEquivHomDualCokernel_homologyBaseChange hprev hnext hd R'
      (E.symm φ)
    rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply] at h₂
    exact h₁.symm.trans (congrArg e₁ h₂)
  refine ⟨⟨E'.symm ≪≫ₗ e₁, key⟩, fun _ ↦ ?_⟩
  -- For projective `Q`, the forms on `Q` base change to the linear maps `Q → R'`.
  have hcomp : cohomologyBaseChange H.toCommSq M 0 ∘ₗ
      ((E.symm ≪≫ₗ e 0).baseChange R R' _ _).toLinearMap =
        (TauCeti.Module.Dual.baseChangeLinearMapEquiv ≪≫ₗ E'.symm ≪≫ₗ e₁).toLinearMap := by
    refine LinearMap.ext_one_tmul fun φ ↦ (key φ).trans (congrArg (E'.symm ≪≫ₗ e₁) ?_)
    ext x
    simp
  have hbij := LinearEquiv.bijective
    (TauCeti.Module.Dual.baseChangeLinearMapEquiv ≪≫ₗ E'.symm ≪≫ₗ e₁)
  rw [← LinearEquiv.coe_toLinearMap, ← hcomp, LinearMap.coe_comp] at hbij
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hbij

end TauCeti.AlgebraicGeometry
