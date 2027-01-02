/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition

/-!
# Quadratic maps as hermitian forms

Let `N` be a module over a commutative ring `S`, with the identity involution. Its coinvariants are
`N`, so the refinement of a hermitian form for the quadratic form parameter is a function
`q : P → N`. It is a quadratic map in the sense of Mathlib, and the underlying pairing is the polar
form `q (v + w) - q v - q w`. Conversely every quadratic map `P → N` arises in this way, from
exactly one hermitian form.

## Main definitions

* `TauCeti.ModuleWithInvolution.FormParameter.HermitianForm.quadraticMapEquiv`: the isomorphism
  from hermitian forms on `P` for the quadratic form parameter of `N` to quadratic maps `P → N`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26 and
  the discussion following it.
-/

public section

namespace TauCeti.ModuleWithInvolution.FormParameter.HermitianForm

variable {S N P P' : Type*} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
  [AddCommGroup P'] [Module S P']

/-- Hermitian forms for the quadratic form parameter of a module `N` over a commutative ring, with
the identity involution, are quadratic maps with values in `N`. -/
def quadraticMapEquiv : (quadratic (trivial S N)).HermitianForm P ≃+ QuadraticMap S P N where
  toFun h :=
    { toFun v := Coinvariants.trivialEquiv S N (h v)
      toFun_smul r v := by
        obtain ⟨n, hn⟩ := Coinvariants.mk_surjective _ (h v)
        simp [← hn, diagonalAction_apply, mul_smul]
      exists_companion' := ⟨(formDualTrivialEquiv P).toLinearMap ∘ₗ h.pairing, fun v w ↦ by
        simp [apply_add]⟩ }
  invFun q :=
    { pairing := (formDualTrivialEquiv P).symm.toLinearMap ∘ₗ q.polarBilin
      toFun v := Coinvariants.mk _ (q v)
      formTranspose_pairing := by
        ext v w
        simp [QuadraticMap.polar_comm q v w]
      apply_smul' r v := by simp [QuadraticMap.map_smul, diagonalAction_apply, mul_smul]
      apply_add' v w := by simp [QuadraticMap.map_add q v w]
      restriction_toFun' v := by simp [norm_apply, two_smul] }
  left_inv h := by
    have hq (v : P) : Coinvariants.mk _ (Coinvariants.trivialEquiv S N (h v)) = h v := by
      rw [← Coinvariants.trivialEquiv_symm_apply, AddEquiv.symm_apply_apply]
    ext v
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, formDualTrivialEquiv_symm_apply,
        QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.coe_mk, apply_add,
        quadratic_transfer, map_add, Coinvariants.trivialEquiv_mk]
      abel
    · exact hq v
  right_inv q := by ext; simp
  map_add' h h' := by ext; simp

/-- The values of the quadratic map of a hermitian form. -/
theorem quadraticMapEquiv_apply (h : (quadratic (trivial S N)).HermitianForm P) (v : P) :
    quadraticMapEquiv h v = Coinvariants.trivialEquiv S N (h v) :=
  (rfl)

/-- The refinement of the hermitian form of a quadratic map. -/
@[simp]
theorem quadraticMapEquiv_symm_apply (q : QuadraticMap S P N) (v : P) :
    quadraticMapEquiv.symm q v = Coinvariants.mk _ (q v) :=
  (rfl)

/-- The quadratic map of a hermitian form vanishes where the refinement does. -/
@[simp]
theorem quadraticMapEquiv_apply_eq_zero_iff {h : (quadratic (trivial S N)).HermitianForm P}
    {v : P} : quadraticMapEquiv h v = 0 ↔ h v = 0 := by
  rw [quadraticMapEquiv_apply, map_eq_zero_iff _ (AddEquiv.injective _)]

/-- The polar form of the quadratic map of a hermitian form is the underlying pairing. -/
@[simp]
theorem polar_quadraticMapEquiv (h : (quadratic (trivial S N)).HermitianForm P) (v w : P) :
    QuadraticMap.polar (quadraticMapEquiv h) v w = h.pairing v w := by
  simp only [QuadraticMap.polar, quadraticMapEquiv_apply, apply_add, quadratic_transfer, map_add,
    Coinvariants.trivialEquiv_mk]
  abel

/-- The pairing of the hermitian form of a quadratic map is its polar form. -/
@[simp]
theorem pairing_quadraticMapEquiv_symm_apply (q : QuadraticMap S P N) (v w : P) :
    (quadraticMapEquiv.symm q).pairing v w = QuadraticMap.polar q v w := by
  rw [← polar_quadraticMapEquiv, AddEquiv.apply_symm_apply]

/-- The pullback of hermitian forms is the composition of quadratic maps with a linear map. -/
@[simp]
theorem quadraticMapEquiv_comap (u : P →ₗ[S] P')
    (h : (quadratic (trivial S N)).HermitianForm P') :
    quadraticMapEquiv (comap u h) = (quadraticMapEquiv h).comp u := by
  ext; simp [quadraticMapEquiv_apply]

/-- The quadratic map of an orthogonal sum is the orthogonal sum of the quadratic maps. -/
@[simp]
theorem quadraticMapEquiv_prod (h : (quadratic (trivial S N)).HermitianForm P)
    (h' : (quadratic (trivial S N)).HermitianForm P') :
    quadraticMapEquiv (h.prod h') = (quadraticMapEquiv h).prod (quadraticMapEquiv h') := by
  ext; simp [quadraticMapEquiv_apply]

/-- The pairing of a hermitian form is bijective if and only if the polar form of its quadratic map
is. -/
theorem bijective_polarBilin_quadraticMapEquiv_iff
    {h : (quadratic (trivial S N)).HermitianForm P} :
    Function.Bijective (quadraticMapEquiv h).polarBilin ↔ Function.Bijective h.pairing := by
  have heq : (quadraticMapEquiv h).polarBilin =
      (formDualTrivialEquiv P).toLinearMap ∘ₗ h.pairing := by
    ext; simp
  rw [heq, LinearMap.coe_comp]
  exact (formDualTrivialEquiv P).bijective.of_comp_iff' _

end TauCeti.ModuleWithInvolution.FormParameter.HermitianForm
