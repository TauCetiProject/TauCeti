/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.Eigenspace.Action
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Exterior products in a product of modules

For a family of modules `U i`, an exterior product of vectors of `U i` maps into the exterior
algebra of `Πⱼ U j` along the inclusion `LinearMap.single R U i` of the `i`th factor. The product of
such exterior products over distinct factors is again an exterior product, of the concatenated
family, and that family is linearly independent when each of the original families is: the
families lie in distinct factors.

If a finite product of rings acts on a module, then the vanishing of an element and of an exterior
power of another one can be tested on their components.

## Main results

* `TauCeti.ExteriorAlgebra.exists_linearIndependent_prod_ιMulti_single_eq_ιMulti`: the product,
  along a list of distinct indices, of the exterior products of linearly independent families of the
  factors is the exterior product of a linearly independent family of `Πⱼ U j` vanishing at the
  indices off the list.
* `AlgHom.apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single`: for the action of any finite
  product of rings, the conditions `u v = 0` and `⋀ ^ k u = 0` in terms of the components of `u` and
  `v`, if `v` is `1` outside one index.
* `AlgHom.exteriorPower_map_apply_single_aeval_eq_zero_iff`: the exterior power of the action of a
  polynomial in an element of one factor, in terms of an eigenspace.
-/

public section

namespace TauCeti

variable {R ι : Type*} [CommRing R] [DecidableEq ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
  [∀ i, Module R (U i)]

namespace ExteriorAlgebra

/-- Let `b i` be a linearly independent family of `n i` vectors of `U i` for each `i`. Multiplying
the exterior products of the families `b i`, pushed into `Πⱼ U j` by the inclusions of the factors,
along a list of distinct indices gives the exterior product of a linearly independent family of
vectors of `Πⱼ U j` vanishing at the indices off the list. -/
theorem exists_linearIndependent_prod_ιMulti_single_eq_ιMulti {n : ι → ℕ}
    {b : (i : ι) → Fin (n i) → U i} (hb : ∀ i, LinearIndependent R (b i)) {l : List ι}
    (hl : l.Nodup) :
    ∃ N, ∃ v : Fin N → ((i : ι) → U i), LinearIndependent R v ∧ (∀ k, ∀ j ∉ l, v k j = 0) ∧
      (l.map fun i ↦ _root_.ExteriorAlgebra.ιMulti R (n i) (LinearMap.single R U i ∘ b i)).prod =
        _root_.ExteriorAlgebra.ιMulti R N v := by
  induction l with
  | nil => exact ⟨0, Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0, by simp⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨N, v, hv, hsupp, heq⟩ := ih hl.2
    refine ⟨_, Fin.append (LinearMap.single R U a ∘ b a) v, ?_, ?_, ?_⟩
    · exact linearIndependent_fin_append_single (hb a) hv fun k ↦ hsupp k a hl.1
    · intro k j hj
      rw [List.mem_cons, not_or] at hj
      induction k using Fin.addCases with
      | left k => simp [hj.1]
      | right k => simpa using hsupp k j hj.2
    · rw [List.map_cons, List.prod_cons, heq, _root_.ExteriorAlgebra.ιMulti_mul_ιMulti]

end ExteriorAlgebra

end TauCeti

section Product

variable {R ι : Type*} [CommSemiring R] [_root_.Finite ι] [DecidableEq ι] {i₀ : ι}
  {S : ι → Type*} [∀ i, Semiring (S i)] [∀ i, Algebra R (S i)] {A L : Type*} [CommRing A]
  [Algebra R A] [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- **Eisenstein conditions over a product of rings.** Let a finite product of rings `S i` act on a
module `L` over an `R`-algebra `A`, and let `v` be a family with `v i = 1` for `i ≠ i₀`. Then `u v`
and `⋀ ^ k u` act as zero on `L` if and only if the same holds for the components of `u v` and of
`u` at `i₀`, and the component of `u` at every other index acts as zero. -/
theorem AlgHom.apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single
    (ρ : (∀ i, S i) →ₐ[R] Module.End A L) (u : ∀ i, S i) {v : ∀ i, S i} (hv : ∀ i ≠ i₀, v i = 1)
    (k : ℕ) :
    (ρ (u * v) = 0 ∧ exteriorPower.map k (ρ u) = 0) ↔
      (∀ i ≠ i₀, ρ (Pi.single i (u i)) = 0) ∧ ρ (Pi.single i₀ (u i₀ * v i₀)) = 0 ∧
        exteriorPower.map k (ρ (Pi.single i₀ (u i₀))) = 0 := by
  have := Fintype.ofFinite ι
  have hsum (y : ∀ i, S i) : ρ y = ∑ i, ρ (Pi.single i (y i)) := by
    rw [← map_sum, Finset.univ_sum_single]
  -- the condition `ρ y = 0` can be tested on the components of `y`
  have hcomp (y : ∀ i, S i) : ρ y = 0 ↔ ∀ i, ρ (Pi.single i (y i)) = 0 := by
    refine ⟨fun H i ↦ ?_, fun H ↦ by rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ H i⟩
    rw [show Pi.single i (y i) = y * Pi.single i 1 by rw [← Pi.single_mul_right, mul_one],
      map_mul, H, zero_mul]
  have hsplit : (∀ i, ρ (Pi.single i ((u * v) i)) = 0) ↔
      (∀ i ≠ i₀, ρ (Pi.single i (u i)) = 0) ∧ ρ (Pi.single i₀ (u i₀ * v i₀)) = 0 := by
    refine ⟨fun H ↦ ⟨fun i hi ↦ by simpa [hv i hi] using H i, H i₀⟩, fun H i ↦ ?_⟩
    obtain rfl | hi := eq_or_ne i i₀
    exacts [H.2, by simpa [hv i hi] using H.1 i hi]
  rw [hcomp, hsplit, and_assoc]
  refine and_congr_right fun H ↦ ?_
  rw [hsum u, Finset.sum_eq_single i₀ (fun i _ hi ↦ H i hi) (by simp)]

end Product

section Split

open Polynomial LinearMap

variable {W R A L Z ι : Type*} [CommRing A] [AddCommGroup L] [Module A L] [CommSemiring R]
  [Algebra R A] [Module R L] [IsScalarTower R A L] [CommSemiring Z] [Semiring W] [Algebra Z W]
  [Algebra Z R] [DecidableEq ι] {ψ : ι → W →ₐ[Z] R} {S : ι → Type*} [∀ i, Semiring (S i)]
  [∀ i, Algebra R (S i)]

/-- Let `W` act on `L` by `θ`, through its images `(ψ j w)ⱼ` in a product of `R`-algebras `S j`, and
let `x` be a family of elements of the `S j`. If the `ψ i` split `W` over `R`, then `⋀ ^ k` of the
action of the element `f (x i)` of the factor `i` vanishes if and only if `⋀ ^ k` of the polynomial
`f` in the operator `ρ x`, restricted to the eigenspace at `ψ i`, vanishes. -/
theorem AlgHom.exteriorPower_map_apply_single_aeval_eq_zero_iff
    (ρ : (∀ i, S i) →ₐ[R] Module.End A L) {θ : W →+* Module.End A L}
    (hθ : ∀ w, θ w = ρ fun j ↦ algebraMap R (S j) (ψ j w))
    (hψ : Function.Surjective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
      (AlgHom.pi ψ))) {i : ι} (x : ∀ i, S i) (f : R[X]) (k : ℕ) :
    exteriorPower.map k (ρ (Pi.single i (aeval (x i) f))) = 0 ↔
      exteriorPower.map k (aeval (ρ x) f ∘ₗ
        (θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))).subtype) = 0 := by
  have hmem := ρ.apply_single_one_mem_actionEigenspace hθ i
  have h₁ : aeval (ρ x) f ∘ₗ
      (θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))).subtype =
        ρ (Pi.single i (aeval (x i) f)) ∘ₗ Submodule.subtype _ :=
    LinearMap.ext fun l ↦
      (ρ.apply_single_aeval_eq_aeval_of_mem_actionEigenspace hθ hψ x l.property f).symm
  have h₂ : ρ (Pi.single i (aeval (x i) f)) = (aeval (ρ x) f ∘ₗ
      Submodule.subtype _) ∘ₗ (ρ (Pi.single i 1)).codRestrict _ hmem := by
    ext l
    rw [h₁, LinearMap.comp_assoc, LinearMap.subtype_comp_codRestrict, ← Module.End.mul_eq_comp,
      ← map_mul, ← Pi.single_mul, mul_one]
  constructor <;> intro H
  · rw [h₁, exteriorPower.map_comp, H, LinearMap.zero_comp]
  · rw [h₂, exteriorPower.map_comp, H, LinearMap.zero_comp]

end Split
