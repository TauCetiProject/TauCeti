/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.WeakBialgebra.CounitalSubalgebra

/-!
# Morphisms of weak bialgebras

A morphism of weak bialgebras is a map that is both an algebra and a coalgebra morphism. Mathlib's
bialgebra morphisms `A →ₐc[R] B` and equivalences `A ≃ₐc[R] B` only ask for algebra and coalgebra
structures on `A` and `B`, so they serve as the morphisms and isomorphisms of weak bialgebras
without change.

We show that such morphisms intertwine the target and source counital maps, and hence map the
target (resp. source) base algebra of `A` into the target (resp. source) base algebra of `B`, onto
it when the morphism is surjective.

## Main results

* `TauCeti.WeakBialgebra.map_targetCounit`, `TauCeti.WeakBialgebra.map_sourceCounit`: a
  bialgebra morphism between weak bialgebras commutes with the target and source counital maps.
* `TauCeti.WeakBialgebra.map_targetSubalgebra_le`,
  `TauCeti.WeakBialgebra.map_sourceSubalgebra_le`: such a morphism maps the target and source
  base algebras into the corresponding base algebras.
* `TauCeti.WeakBialgebra.map_targetSubalgebra_of_surjective`,
  `TauCeti.WeakBialgebra.map_sourceSubalgebra_of_surjective`: a surjective morphism, in
  particular an isomorphism, maps them onto the corresponding base algebras.

## References

* [P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, §7.23]
* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2]
-/

public section

open Coalgebra TensorProduct

namespace TauCeti.WeakBialgebra

variable {R A B F : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [WeakBialgebra R A] [WeakBialgebra R B] [FunLike F A B] [BialgHomClass F R A B]

/-- A bialgebra morphism between weak bialgebras commutes with the target counital maps:
`φ(ε_t(a)) = ε_t(φ(a))`. -/
@[simp]
theorem map_targetCounit (φ : F) (a : A) :
    φ (targetCounit R a) = targetCounit R (φ a) := by
  have h (x : A ⊗[R] A) : φ (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit) (x * (a ⊗ₜ 1))) =
      TensorProduct.lift (LinearMap.lsmul R B ∘ₗ counit)
        (map (φ : A →ₗ[R] B) (φ : A →ₗ[R] B) x * (φ a ⊗ₜ 1)) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [← map_mul, CoalgHomClass.counit_comp_apply]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  rw [targetCounit_apply, h, CoalgHomClass.map_comp_comul_apply, map_one, targetCounit_apply]

/-- A bialgebra morphism between weak bialgebras commutes with the source counital maps:
`φ(ε_s(a)) = ε_s(φ(a))`. -/
@[simp]
theorem map_sourceCounit (φ : F) (a : A) :
    φ (sourceCounit R a) = sourceCounit R (φ a) := by
  have h (x : A ⊗[R] A) : φ (TensorProduct.rid R A (counit.lTensor A ((1 ⊗ₜ a) * x))) =
      TensorProduct.rid R B (counit.lTensor B
        ((1 ⊗ₜ φ a) * map (φ : A →ₗ[R] B) (φ : A →ₗ[R] B) x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [← map_mul, CoalgHomClass.counit_comp_apply]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  rw [sourceCounit_apply, h, CoalgHomClass.map_comp_comul_apply, map_one, sourceCounit_apply]

/-- A bialgebra morphism between weak bialgebras commutes with the target counital maps, as a
statement about linear maps. -/
@[simp]
theorem coe_comp_targetCounit (φ : F) :
    (φ : A →ₗ[R] B) ∘ₗ targetCounit R = targetCounit R ∘ₗ (φ : A →ₗ[R] B) :=
  LinearMap.ext (map_targetCounit φ)

/-- A bialgebra morphism between weak bialgebras commutes with the source counital maps, as a
statement about linear maps. -/
@[simp]
theorem coe_comp_sourceCounit (φ : F) :
    (φ : A →ₗ[R] B) ∘ₗ sourceCounit R = sourceCounit R ∘ₗ (φ : A →ₗ[R] B) :=
  LinearMap.ext (map_sourceCounit φ)

/-- A bialgebra morphism between weak bialgebras maps the target base algebra into the target
base algebra. -/
theorem map_targetSubalgebra_le (φ : F) :
    (targetSubalgebra R A).map (AlgHom.ofClass φ) ≤ targetSubalgebra R B := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
  rw [mem_targetSubalgebra_iff] at hx
  rw [← hx]
  simp

/-- A bialgebra morphism between weak bialgebras maps the source base algebra into the source
base algebra. -/
theorem map_sourceSubalgebra_le (φ : F) :
    (sourceSubalgebra R A).map (AlgHom.ofClass φ) ≤ sourceSubalgebra R B := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
  rw [mem_sourceSubalgebra_iff] at hx
  rw [← hx]
  simp

/-- A surjective bialgebra morphism between weak bialgebras maps the target base algebra onto the
target base algebra. -/
theorem map_targetSubalgebra_of_surjective (φ : F) (hφ : Function.Surjective φ) :
    (targetSubalgebra R A).map (AlgHom.ofClass φ) = targetSubalgebra R B := by
  refine (map_targetSubalgebra_le φ).antisymm fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hφ y
  rw [mem_targetSubalgebra_iff] at hy
  exact ⟨targetCounit R x, by simp, by simpa using hy⟩

/-- A surjective bialgebra morphism between weak bialgebras maps the source base algebra onto the
source base algebra. -/
theorem map_sourceSubalgebra_of_surjective (φ : F) (hφ : Function.Surjective φ) :
    (sourceSubalgebra R A).map (AlgHom.ofClass φ) = sourceSubalgebra R B := by
  refine (map_sourceSubalgebra_le φ).antisymm fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hφ y
  rw [mem_sourceSubalgebra_iff] at hy
  exact ⟨sourceCounit R x, by simp, by simpa using hy⟩

end TauCeti.WeakBialgebra
