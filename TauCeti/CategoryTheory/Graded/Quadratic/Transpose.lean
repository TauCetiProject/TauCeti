/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Orthogonal

/-!
# Transposed multiplication and the dual relations

With finite projective last arrows `V x j` and finite middle support, the ordered pairing
lets us transpose degree-two multiplication into the reversed square. If the multiplication
cokernel is also projective, the image of the transpose consists precisely of the dual
relations. Over a field projectivity is automatic, but both finiteness assumptions remain.
The kernel detects the part of degree two missed by products of arrows. In particular
one can read off generation in degree two without assuming quadraticity.
-/

public section

open TensorProduct Module

namespace TauCeti.Quadratic

noncomputable section

section Semiring

variable {R : Type*} [CommSemiring R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  {i j : ι} {P : Type*} [AddCommMonoid P] [Module R P]
  (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P)
  [∀ x, Module.Finite R (V x j)] [∀ x, Projective R (V x j)]
  (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite)

/-- Transpose multiplication against the ordered pairing. -/
def transpose : Dual R P →ₗ[R] Square R (reverseDual R V) j i :=
  (pairingEquiv h).symm.toLinearMap ∘ₗ (lift m).dualMap

@[simp]
theorem pairing_transpose (φ : Dual R P) :
    pairing R V i j (transpose m h φ) = φ ∘ₗ lift m := by
  rw [← pairingEquiv_apply h, transpose, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.dualMap_apply']

/-- Evaluation on composable arrow pairs characterizes the transpose. -/
theorem transpose_eq_iff (φ : Dual R P) (z : Square R (reverseDual R V) j i) :
    transpose m h φ = z ↔
      ∀ x (a : V x j) (b : V i x), φ (m x a b) = pairing R V i j z (path R x a b) := by
  constructor
  · rintro rfl x a b
    simp
  · intro e
    apply pairing_injective_of_finite_projective
    apply path_ext
    intro x a b
    simp [e]

/-- The transpose kills precisely the functionals vanishing on all products.
This kernel formula already holds over a commutative semiring. -/
theorem ker_transpose :
    LinearMap.ker (transpose m h) = (LinearMap.range (lift m)).dualAnnihilator := by
  rw [transpose, LinearEquiv.ker_comp, LinearMap.ker_dualMap_eq_dualAnnihilator_range]

/-- Every transposed functional is a dual relation, even over a semiring.
This inclusion requires no splitting of the multiplication image. -/
theorem range_transpose_le_quadraticOrthogonal :
    LinearMap.range (transpose m h) ≤ (relations m).quadraticOrthogonal := by
  rw [transpose, LinearMap.range_comp, Submodule.map_equiv_eq_comap_symm,
    LinearEquiv.symm_symm, Submodule.quadraticOrthogonal_eq_comap_dualAnnihilator,
    relations_eq_ker]
  have he : (pairingEquiv h).toLinearMap = pairing R V i j := LinearMap.ext (pairingEquiv_apply h)
  rw [he]
  apply Submodule.comap_mono
  exact LinearMap.range_dualMap_le_dualAnnihilator_ker (lift m)

end Semiring

section Ring

variable {R : Type*} [CommRing R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  {i j : ι} {P : Type*} [AddCommGroup P] [Module R P]
  (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P) [Projective R (P ⧸ LinearMap.range (lift m))]

/-- With projective cokernel, a dual relation is represented on composable pairs by a functional
on the degree-two target, even without finite support or finite dimensions. -/
theorem mem_quadraticOrthogonal_relations_iff (z : Square R (reverseDual R V) j i) :
    z ∈ (relations m).quadraticOrthogonal ↔
      ∃ φ : Dual R P, ∀ x (a : V x j) (b : V i x),
        φ (m x a b) = pairing R V i j z (path R x a b) := by
  rw [quadraticOrthogonal_relations, Submodule.mem_comap, LinearMap.mem_range]
  refine exists_congr fun φ => ⟨fun e x a b => ?_, fun e => ?_⟩
  · rw [← e, LinearMap.dualMap_apply, lift_path]
  · apply path_ext
    intro x a b
    rw [LinearMap.dualMap_apply, lift_path, e]

variable [∀ x, Module.Finite R (V x j)] [∀ x, Projective R (V x j)]
  (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite)

/-- With finite projective last arrows and finite middle support, a projective
multiplication cokernel ensures every dual relation is a transpose. -/
theorem range_transpose :
    LinearMap.range (transpose m h) = (relations m).quadraticOrthogonal := by
  ext z
  simp only [LinearMap.mem_range, transpose_eq_iff, mem_quadraticOrthogonal_relations_iff]

/-- For projective multiplication cokernel, injectivity of the transpose detects
generation in degree two because the cokernel dual separates points. -/
theorem transpose_injective_iff :
    Function.Injective (transpose m h) ↔ Function.Surjective (lift m) := by
  rw [← LinearMap.ker_eq_bot, ker_transpose, Submodule.dualAnnihilator_eq_bot_iff,
    LinearMap.range_eq_top]

end Ring

end

end TauCeti.Quadratic
