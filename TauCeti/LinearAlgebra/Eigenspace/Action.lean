/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Eigenspaces of an action given as a ring homomorphism

Let `ρ : S →+* Module.End K V` be an action of a semiring `S` on a module `V` over a commutative
ring `K`, and let `χ : S →+* K` be a ring homomorphism. The eigenspace of `ρ` at `χ` is the largest
submodule `V(χ)` of `V` on which every `a : S` acts as the scalar `χ a`.

No `S`-module structure on `V` is needed, and `S` need not be an algebra over `K`. For an algebra
that acts through a module structure, and an augmentation of it, see `AlgHom.jointEigenspace`.

Let maps `ψ i : W → R` split an algebra `W`, that is, let `R ⊗ W → (ι → R)`,
`r ⊗ w ↦ (r ψ i w)ᵢ`, be surjective, and let a product of `R`-algebras `S i` act on a module `V`.
Then `W` acts on `V` through the `ψ i`, and the eigenspace at `ψ i` is the component of `V` which
belongs to the factor `S i`. The action of the factor `S i` on `V` can be tested on this eigenspace.

## Main definitions

* `RingHom.actionEigenspace ρ χ`: the eigenspace `V(χ)`.

## Main results

* `RingHom.actionEigenspace_le_comap`, `RingHom.map_actionEigenspace`: a linear map that commutes
  with two actions sends `V(χ)` into `W(χ)`, and an isomorphism sends it onto `W(χ)`.
* `RingHom.actionEigenspace_ne_bot_iff_of_linearEquiv`: isomorphic actions have nonzero eigenspaces
  at the same `χ`.
* `AlgHom.apply_single_one_mem_actionEigenspace`,
  `AlgHom.apply_single_one_eq_self_of_mem_actionEigenspace`: for a product of algebras `S i`, the
  idempotent of the factor `S i` maps into the eigenspace at `ψ i`, and is the identity there.
* `AlgHom.apply_single_aeval_eq_zero_iff`: the action of a polynomial in an element of one factor
  `S i` is zero if and only if it is zero on the eigenspace at `ψ i`.
-/

public section

namespace RingHom

variable {S K V : Type*} [NonAssocSemiring S] [CommRing K] [AddCommGroup V] [Module K V]

/-- The **eigenspace** `V(χ)` of an action `ρ` of `S` on a `K`-module `V` at a ring homomorphism
`χ : S →+* K`: the largest submodule on which every `a : S` acts as the scalar `χ a`. -/
def actionEigenspace (ρ : S →+* Module.End K V) (χ : S →+* K) : Submodule K V :=
  ⨅ a : S, Module.End.eigenspace (ρ a) (χ a)

@[simp]
theorem mem_actionEigenspace (ρ : S →+* Module.End K V) {χ : S →+* K} {v : V} :
    v ∈ ρ.actionEigenspace χ ↔ ∀ a : S, ρ a v = χ a • v := by
  simp only [actionEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

variable {W : Type*} [AddCommGroup W] [Module K W] (ρ : S →+* Module.End K V)
  {ρ' : S →+* Module.End K W}

/-- **Functoriality**: a linear map that commutes with the actions sends `V(χ)` into `W(χ)`. -/
theorem actionEigenspace_le_comap (f : V →ₗ[K] W) (hf : ∀ a v, f (ρ a v) = ρ' a (f v))
    (χ : S →+* K) : ρ.actionEigenspace χ ≤ (ρ'.actionEigenspace χ).comap f := fun v hv ↦
  ρ'.mem_actionEigenspace.2 fun a ↦ by rw [← hf, ρ.mem_actionEigenspace.1 hv a, map_smul]

/-- An isomorphism that commutes with the actions sends `V(χ)` onto `W(χ)`. -/
theorem map_actionEigenspace (e : V ≃ₗ[K] W) (he : ∀ a v, e (ρ a v) = ρ' a (e v))
    (χ : S →+* K) : (ρ.actionEigenspace χ).map (e : V →ₗ[K] W) = ρ'.actionEigenspace χ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (ρ.actionEigenspace_le_comap _ he χ)) ?_
  rw [Submodule.map_equiv_eq_comap_symm]
  exact ρ'.actionEigenspace_le_comap _ (fun a w ↦ e.injective (by simp [he])) χ

/-- Isomorphic actions have nonzero eigenspaces at the same ring homomorphisms. -/
theorem actionEigenspace_ne_bot_iff_of_linearEquiv (e : V ≃ₗ[K] W)
    (he : ∀ a v, e (ρ a v) = ρ' a (e v)) (χ : S →+* K) :
    ρ.actionEigenspace χ ≠ ⊥ ↔ ρ'.actionEigenspace χ ≠ ⊥ := by
  rw [← ρ.map_actionEigenspace e he, Ne, Ne, Submodule.map_eq_bot_iff]

end RingHom

namespace AlgHom

open Polynomial TensorProduct

variable {W R A L Z ι : Type*} [CommRing A] [AddCommGroup L] [Module A L] [CommSemiring R]
  [Algebra R A] [Module R L] [IsScalarTower R A L] [CommSemiring Z] [Semiring W] [Algebra Z W]
  [Algebra Z R] [DecidableEq ι] {ψ : ι → W →ₐ[Z] R} {S : ι → Type*} [∀ i, Semiring (S i)]
  [∀ i, Algebra R (S i)] (ρ : (∀ i, S i) →ₐ[R] Module.End A L) {θ : W →+* Module.End A L}
  (hθ : ∀ w, θ w = ρ fun j ↦ algebraMap R (S j) (ψ j w))

include hθ

/-- Let `W` act on `L` by `θ`, through its images `(ψ j w)ⱼ` in a product of `R`-algebras `S j`. The
idempotent of the factor `i` maps `L` to the eigenspace at `ψ i`. -/
theorem apply_single_one_mem_actionEigenspace (i : ι) (l : L) :
    ρ (Pi.single i 1) l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R)) := by
  rw [RingHom.mem_actionEigenspace]
  intro w
  rw [hθ, RingHom.comp_apply, RingHom.coe_coe, ← mul_apply_eq_comp, ← map_mul,
    algebraMap_smul, ← LinearMap.smul_apply, ← map_smul]
  congr 2
  ext j
  obtain rfl | hj := eq_or_ne j i <;> simp [Algebra.smul_def, *]

section Split

variable (hψ : Function.Surjective (Algebra.TensorProduct.productLeftAlgHom
  (Algebra.ofId R (ι → R)) (AlgHom.pi ψ))) {i : ι}

include hψ

/-- If the `ψ i` split `W` over `R`, then the idempotent of the factor `i` is the identity on the
eigenspace at `ψ i`. -/
theorem apply_single_one_eq_self_of_mem_actionEigenspace {l : L}
    (hl : l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))) :
    ρ (Pi.single i 1) l = l := by
  rw [RingHom.mem_actionEigenspace] at hl
  set φ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R)) (AlgHom.pi ψ)
  -- a tensor acts on the eigenspace through the coordinate `i` of its image in `ι → R`
  have key (t : R ⊗[Z] W) : ρ (fun j ↦ algebraMap R (S j) (φ t j)) l = φ t i • l := by
    induction t with
    | add x y hx hy =>
      rw [map_add, Pi.add_apply, add_smul, ← hx, ← hy, ← LinearMap.add_apply, ← map_add ρ]
      congr 2
      ext j
      simp
    | tmul r w =>
      have h : (fun j ↦ algebraMap R (S j) (φ (r ⊗ₜ w) j)) =
          r • fun j ↦ algebraMap R (S j) (ψ j w) := by
        ext j
        simp [φ, Algebra.smul_def, Algebra.ofId_apply]
      rw [h, map_smul, LinearMap.smul_apply, ← hθ, hl, RingHom.comp_apply, RingHom.coe_coe,
        algebraMap_smul, smul_smul]
      simp [φ, Algebra.ofId_apply]
  obtain ⟨t, ht⟩ := hψ (Pi.single i 1)
  have := key t
  rw [ht, Pi.single_eq_same, one_smul] at this
  refine (congrArg (ρ · l) (funext fun j ↦ ?_)).trans this
  obtain rfl | hj := eq_or_ne j i <;> simp [*]

/-- If the `ψ i` split `W` over `R`, then for a family `x` of elements of the algebras `S j`, the
element `f (x i)` of the factor `i` acts on the eigenspace at `ψ i` as the polynomial `f` in the
operator `ρ x`. -/
theorem apply_single_aeval_eq_aeval_of_mem_actionEigenspace (x : ∀ i, S i) {l : L}
    (hl : l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))) (f : R[X]) :
    ρ (Pi.single i (aeval (x i) f)) l = aeval (ρ x) f l := by
  rw [aeval_algHom_apply]
  conv_rhs => rw [← apply_single_one_eq_self_of_mem_actionEigenspace ρ hθ hψ hl]
  rw [← mul_apply_eq_comp, ← map_mul]
  congr 2
  ext j
  obtain rfl | hj := eq_or_ne j i
  · simpa using aeval_algHom_apply (Pi.evalAlgHom R S j) x f
  · simp [hj]

/-- If the `ψ i` split `W` over `R`, then for a family `x` of elements of the algebras `S j`, the
element `f (x i)` of the factor `i` acts as zero on `L` if and only if the polynomial `f` in the
operator `ρ x` is zero on the eigenspace at `ψ i`. -/
theorem apply_single_aeval_eq_zero_iff (x : ∀ i, S i) (f : R[X]) :
    ρ (Pi.single i (aeval (x i) f)) = 0 ↔
      ∀ l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R)), aeval (ρ x) f l = 0 := by
  refine ⟨fun H l hl ↦ ?_, fun H ↦ LinearMap.ext fun l ↦ ?_⟩
  · rw [← apply_single_aeval_eq_aeval_of_mem_actionEigenspace ρ hθ hψ x hl, H, LinearMap.zero_apply]
  · rw [← mul_one (aeval (x i) f), Pi.single_mul, map_mul, mul_apply_eq_comp,
      apply_single_aeval_eq_aeval_of_mem_actionEigenspace ρ hθ hψ x
        (apply_single_one_mem_actionEigenspace ρ hθ i l),
      H _ (apply_single_one_mem_actionEigenspace ρ hθ i l), LinearMap.zero_apply]

end Split

end AlgHom
