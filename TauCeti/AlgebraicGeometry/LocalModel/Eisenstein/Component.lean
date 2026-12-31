/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The Eisenstein conditions on the components of a module

Let `ψ i : W → R`, for `i` in a finite type, be maps which split the `Z`-algebra `W` over `R`, and
let the product of the rings `R[X] ⧸ (p i)` act on a module `L`. In the situation of Rapoport and
Zink, `W` is the ring of integers of the maximal unramified subextension of an extension `F` of
nonarchimedean local fields, the `ψ i` are its embeddings, and the product is the base change to `R`
of the ring of integers of `F`; the family of roots is a uniformizer. The module `L` is the direct
sum of its components, on which `W` acts through the `ψ i` (`TauCeti.embeddingComponent`).

The Eisenstein conditions of Rapoport and Zink are stated on these components. They are equivalent
to two conditions on the action on the whole of `L` of two elements `u` and `v` of the product, with
`v i = 1` for all `i` except one index `i₀`: the product `u v` and the exterior power `⋀ ^ k u` act
as zero. This file proves the equivalence in two steps, first for the components of `u` and `v` in
an arbitrary product of rings, and then for the action on the components of `L` of polynomials in
the uniformizer.

## Main definitions

* `TauCeti.embeddingComponent ρ ψ`: the submodule on which `w` acts as the scalar `ψ w`.

## Main results

* `TauCeti.apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single`: the Eisenstein conditions in
  terms of the components of `u` and `v`.
* `TauCeti.apply_single_mk_eq_zero_iff` and
  `TauCeti.exteriorPower_map_apply_single_mk_eq_zero_iff`: the conditions on one component of `u v`
  or `u` in terms of the action of a polynomial in the uniformizer on one component of `L`.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definition 3.8 of [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

open Polynomial TensorProduct LinearMap

namespace TauCeti

section Product

variable {R ι : Type*} [CommSemiring R] [Finite ι] [DecidableEq ι] {i₀ : ι}
  {S : ι → Type*} [∀ i, Semiring (S i)] [∀ i, Algebra R (S i)] {A L : Type*} [CommRing A]
  [Algebra R A] [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- **The Eisenstein conditions over a product of rings.** Let a product of rings `S i` act on a
module `L` over an `R`-algebra `A`, and let `v` be a family with `v i = 1` for `i ≠ i₀`. Then `u v`
and `⋀ ^ k u` act as zero on `L` if and only if the same holds for the components of `u v` and of
`u` at `i₀`, and the component of `u` at every other index acts as zero. -/
theorem apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single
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

section Component

variable {W R A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]

section Definition

variable [CommSemiring R] [Algebra R A]

/-- The **component** of a module `L` over an `R`-algebra `A` for a map `ψ : W → R`: if `W` acts on
`L` through `ρ`, this is the submodule on which every `w : W` acts as the scalar `ψ w`. -/
def embeddingComponent (ρ : W → Module.End A L) (ψ : W → R) : Submodule A L :=
  ⨅ w, Module.End.eigenspace (ρ w) (algebraMap R A (ψ w))

@[simp]
theorem mem_embeddingComponent_iff {ρ : W → Module.End A L} {ψ : W → R} {l : L} :
    l ∈ embeddingComponent ρ ψ ↔ ∀ w, ρ w l = algebraMap R A (ψ w) • l := by
  simp [embeddingComponent]

end Definition

variable [CommRing R] [Algebra R A] {Z ι : Type*} [CommSemiring Z] [CommSemiring W] [Algebra Z W] [Algebra Z R]
  [DecidableEq ι] [Module R L] [IsScalarTower R A L] {ψ : ι → W →ₐ[Z] R} {p : ι → R[X]}
  (ρ : (∀ i, AdjoinRoot (p i)) →ₐ[R] Module.End A L)

/-- The idempotent of the factor `i` maps `L` to the component of `ψ i`. -/
theorem apply_single_one_mem_embeddingComponent (i : ι) (l : L) :
    ρ (Pi.single i 1) l ∈ embeddingComponent (fun w ↦ ρ fun j ↦ .of (p j) (ψ j w)) (ψ i) := by
  rw [mem_embeddingComponent_iff]
  intro w
  rw [← mul_apply_eq_comp, ← map_mul, algebraMap_smul, ← LinearMap.smul_apply, ← map_smul]
  congr 2
  ext j
  obtain rfl | hj := eq_or_ne j i <;> simp [Algebra.smul_def, *]

section Split

variable (hψ : Function.Surjective (Algebra.TensorProduct.productLeftAlgHom
  (Algebra.ofId R (ι → R)) (AlgHom.pi ψ))) {i : ι}

include hψ

/-- If the `ψ i` split `W`, then the idempotent of the factor `i` is the identity on the component
of `ψ i`. -/
theorem apply_single_one_eq_self {l : L}
    (hl : l ∈ embeddingComponent (fun w ↦ ρ fun j ↦ .of (p j) (ψ j w)) (ψ i)) :
    ρ (Pi.single i 1) l = l := by
  rw [mem_embeddingComponent_iff] at hl
  set φ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R)) (AlgHom.pi ψ)
  -- a tensor acts on the component through the coordinate `i` of its image in `ι → R`
  have key (t : R ⊗[Z] W) : ρ (fun j ↦ .of (p j) (φ t j)) l = φ t i • l := by
    induction t with
    | add x y hx hy =>
      rw [map_add, Pi.add_apply, add_smul, ← hx, ← hy, ← LinearMap.add_apply, ← map_add ρ]
      congr 2
      ext j
      simp
    | tmul r w =>
      have h : (fun j ↦ .of (p j) (φ (r ⊗ₜ w) j)) = r • fun j ↦ AdjoinRoot.of (p j) (ψ j w) := by
        ext j
        simp [φ, Algebra.smul_def, Algebra.ofId_apply]
      rw [h, map_smul, LinearMap.smul_apply, hl, algebraMap_smul, smul_smul]
      simp [φ, Algebra.ofId_apply]
  obtain ⟨t, ht⟩ := hψ (Pi.single i 1)
  have := key t
  rw [ht, Pi.single_eq_same, one_smul] at this
  refine (congrArg (ρ · l) (funext fun j ↦ ?_)).trans this
  obtain rfl | hj := eq_or_ne j i <;> simp [*]

/-- On the component of `ψ i`, the class of `f` in the factor `R[X] ⧸ (p i)` acts as the polynomial
`f` in the operator given by the family of roots. -/
theorem apply_single_mk_eq_aeval {l : L}
    (hl : l ∈ embeddingComponent (fun w ↦ ρ fun j ↦ .of (p j) (ψ j w)) (ψ i)) (f : R[X]) :
    ρ (Pi.single i (.mk (p i) f)) l = aeval (ρ fun j ↦ .root (p j)) f l := by
  rw [aeval_algHom_apply]
  conv_rhs => rw [← apply_single_one_eq_self ρ hψ hl]
  rw [← mul_apply_eq_comp, ← map_mul]
  congr 2
  ext j
  obtain rfl | hj := eq_or_ne j i
  · have := aeval_algHom_apply (Pi.evalAlgHom R (fun j ↦ AdjoinRoot (p j)) j)
      (fun j ↦ .root (p j)) f
    simpa [AdjoinRoot.aeval_eq] using this
  · simp [hj]

/-- The class of `f` in the factor `R[X] ⧸ (p i)` acts as zero on `L` if and only if the polynomial
`f` in the operator given by the family of roots is zero on the component of `ψ i`. -/
theorem apply_single_mk_eq_zero_iff (f : R[X]) :
    ρ (Pi.single i (.mk (p i) f)) = 0 ↔
      ∀ l ∈ embeddingComponent (fun w ↦ ρ fun j ↦ .of (p j) (ψ j w)) (ψ i),
        aeval (ρ fun j ↦ .root (p j)) f l = 0 := by
  refine ⟨fun H l hl ↦ ?_, fun H ↦ LinearMap.ext fun l ↦ ?_⟩
  · rw [← apply_single_mk_eq_aeval ρ hψ hl, H, LinearMap.zero_apply]
  · rw [← mul_one (AdjoinRoot.mk (p i) f), Pi.single_mul, map_mul, mul_apply_eq_comp,
      apply_single_mk_eq_aeval ρ hψ (apply_single_one_mem_embeddingComponent ρ i l),
      H _ (apply_single_one_mem_embeddingComponent ρ i l), LinearMap.zero_apply]

/-- The exterior power `⋀ ^ k` of the action of the class of `f` in the factor `R[X] ⧸ (p i)`
vanishes on `L` if and only if `⋀ ^ k` of the polynomial `f` in the operator given by the family of
roots, restricted to the component of `ψ i`, vanishes. -/
theorem exteriorPower_map_apply_single_mk_eq_zero_iff (f : R[X]) (k : ℕ) :
    exteriorPower.map k (ρ (Pi.single i (.mk (p i) f))) = 0 ↔
      exteriorPower.map k (aeval (ρ fun j ↦ .root (p j)) f ∘ₗ
        (embeddingComponent (fun w ↦ ρ fun j ↦ .of (p j) (ψ j w)) (ψ i)).subtype) = 0 := by
  have hmem := apply_single_one_mem_embeddingComponent ρ (ψ := ψ) i
  have h₁ : aeval (ρ fun j ↦ .root (p j)) f ∘ₗ
      (embeddingComponent (fun w ↦ ρ fun j ↦ .of (p j) (ψ j w)) (ψ i)).subtype =
        ρ (Pi.single i (.mk (p i) f)) ∘ₗ Submodule.subtype _ :=
    LinearMap.ext fun l ↦ (apply_single_mk_eq_aeval ρ hψ l.property f).symm
  have h₂ : ρ (Pi.single i (.mk (p i) f)) = (aeval (ρ fun j ↦ .root (p j)) f ∘ₗ
      Submodule.subtype _) ∘ₗ (ρ (Pi.single i 1)).codRestrict _ hmem := by
    ext l
    rw [h₁, LinearMap.comp_assoc, LinearMap.subtype_comp_codRestrict, ← Module.End.mul_eq_comp,
      ← map_mul, ← Pi.single_mul, mul_one]
  constructor <;> intro H
  · rw [h₁, exteriorPower.map_comp, H, LinearMap.zero_comp]
  · rw [h₂, exteriorPower.map_comp, H, LinearMap.zero_comp]

end Split

end Component

end TauCeti
