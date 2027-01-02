/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Unimodular
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Restrictions and orthogonal splittings of Wall forms

A Wall form restricts to a Wall form on every submodule on which its pairing is perfect, and it is
the orthogonal sum of this restriction and the restriction to the orthogonal complement.

A vector is *isotropic* when the refinement vanishes on it; this is stronger than `λ x x = 0`.

## Main definitions

* `TauCeti.WallQuadraticForm.restrict`: the restriction to a submodule on which the pairing is
  perfect.

## Main results

* `TauCeti.WallQuadraticForm.equivalent_restrict_prod_orthogonal`: a form is the orthogonal sum of
  its restrictions to such a submodule and to its orthogonal complement.
* `TauCeti.WallQuadraticForm.exists_isotropic_pair`: a vector with `Q.refinement x = 0` pairing
  to one with some vector pairs to one with a vector on which the refinement vanishes.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition, Lemma 5.3.
-/

public section

namespace TauCeti
namespace WallQuadraticForm
section Restrict
variable {R : Type*} [CommRing R] {ε : R} {M : Type*} [AddCommGroup M] [Module R M]

/-- The restriction of a Wall form to a submodule on which its pairing is perfect. -/
def restrict (Q : WallQuadraticForm R ε M) (N : Submodule R M)
    (hN : Function.Bijective (Q.pairing.restrict N)) :
    WallQuadraticForm R ε N where
  pairing := Q.pairing.restrict N
  refinement := Q.refinement.comp N.subtype
  pairing_swap x y := by
    rw [LinearMap.BilinForm.restrict_apply, LinearMap.BilinForm.restrict_apply]
    exact Q.pairing_swap _ _
  bijective_pairing := hN
  polar_refinement x y := by
    rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, ← Q.polar_refinement]
    simp [QuadraticMap.polar]
  pairing_self x a ha := by
    rw [QuadraticMap.comp_apply, Submodule.subtype_apply] at ha
    rw [LinearMap.BilinForm.restrict_apply]
    exact Q.pairing_self (x : M) a ha

/-- The pairing of a restriction is the restriction of the pairing. -/
theorem restrict_pairing (Q : WallQuadraticForm R ε M) (N : Submodule R M)
    (hN : Function.Bijective (Q.pairing.restrict N)) :
    (Q.restrict N hN).pairing = Q.pairing.restrict N := (rfl)

/-- The pairing of a restriction, evaluated. -/
@[simp] theorem restrict_pairing_apply (Q : WallQuadraticForm R ε M) (N : Submodule R M)
    (hN : Function.Bijective (Q.pairing.restrict N)) (x y : N) :
    (Q.restrict N hN).pairing x y = Q.pairing x y := (rfl)

/-- The refinement of a restriction. -/
@[simp] theorem restrict_refinement (Q : WallQuadraticForm R ε M) (N : Submodule R M)
    (hN : Function.Bijective (Q.pairing.restrict N)) (x : N) :
    (Q.restrict N hN).refinement x = Q.refinement x := (rfl)

/-- A submodule on which the pairing is perfect is complementary to its orthogonal. -/
theorem isCompl_orthogonal_of_bijective (Q : WallQuadraticForm R ε M) (N : Submodule R M)
    (hN : Function.Bijective (Q.pairing.restrict N)) :
    IsCompl N (Q.pairing.orthogonal N) := by
  have := (Q.restrict N hN).isPerfPair_pairing
  rw [restrict_pairing] at this
  exact Q.pairing.isCompl_orthogonal_of_flip_restrict_bijective N this.bijective_right

/-- The pairing is perfect on the orthogonal of a submodule on which it is perfect. -/
theorem bijective_pairing_orthogonal (Q : WallQuadraticForm R ε M) (N : Submodule R M)
    (hN : Function.Bijective (Q.pairing.restrict N)) :
    Function.Bijective (Q.pairing.restrict (Q.pairing.orthogonal N)) := by
  have := Q.isPerfPair_pairing
  have := Q.pairing.isPerfPair_restrict_orthogonal (Q.isCompl_orthogonal_of_bijective N hN)
  exact LinearMap.IsPerfPair.bijective_left (Q.pairing.restrict (Q.pairing.orthogonal N))

/-- A form is the orthogonal sum of its restrictions to a submodule on which the pairing is
perfect and to the orthogonal of that submodule. -/
theorem equivalent_restrict_prod_orthogonal (Q : WallQuadraticForm R ε M) (N : Submodule R M)
    (hN : Function.Bijective (Q.pairing.restrict N)) :
    ((Q.restrict N hN).prod (Q.restrict _ (Q.bijective_pairing_orthogonal N hN))).Equivalent Q := by
  have h := Q.isCompl_orthogonal_of_bijective N hN
  have hzero (p : Q.pairing.orthogonal N) (n : N) : Q.pairing n p = 0 := p.property n n.property
  have hzero' (p : Q.pairing.orthogonal N) (n : N) : Q.pairing p n = 0 := by
    rw [Q.pairing_swap, hzero, mul_zero]
  refine ⟨⟨Submodule.prodEquivOfIsCompl _ _ h, fun x y ↦ ?_, fun x ↦ ?_⟩⟩
  · simp [hzero, hzero']
  · simpa [hzero] using Q.refinement_add (x.1 : M) x.2

/-- In a Wall form, every unimodular vector pairs to one with some vector. -/
theorem exists_pairing_eq_one (Q : WallQuadraticForm R ε M) {x : M}
    (hx : Module.IsUnimodular R x) : ∃ y, Q.pairing x y = 1 := by
  have := Q.isPerfPair_pairing
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hx
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right Q.pairing).2 f
  exact ⟨y, (LinearMap.congr_fun hy x).trans hf⟩

/-- Given `x` with `Q.refinement x = 0` pairing to one with `y`, the vector `y` can be chosen with
`Q.refinement y = 0`. -/
theorem exists_isotropic_pair (Q : WallQuadraticForm R ε M) {x y : M}
    (hxy : Q.pairing x y = 1) (hx : Q.refinement x = 0) :
    ∃ z, Q.pairing x z = 1 ∧ Q.refinement z = 0 := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement y)
  have hxx := Q.pairing_self_eq_zero_of_refinement_eq_zero hx
  have hyx : Q.pairing y x = ε := by rw [Q.pairing_swap, hxy, mul_one]
  refine ⟨y - a • x, by simp [hxx, hxy], ?_⟩
  rw [sub_eq_add_neg y, ← neg_smul, Q.refinement_add, QuadraticMap.map_smul, hx, ← ha]
  simp [hyx, TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self]

end Restrict

end WallQuadraticForm
end TauCeti
