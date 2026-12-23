/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Colimit
public import TauCeti.RingTheory.RootsOfUnity.Factorial

/-!
# Points of `lim μ_n` are coherent systems of roots of unity

For a commutative ring `A`, the unity-root colimit `H_A = C_A(1) = colimᵢ A[h]/(h^((i + 1)!) - 1)`
(`TauCeti.factorialRootChart A 1`), with roots `hᵢ`, is the coordinate ring of the diagonalizable
group `lim μ_n`. This file identifies its points: for every commutative `A`-algebra `B`, an
`A`-algebra map `p : H_A → B` is the same as a coherent system of factorial roots of unity in `B`
(`TauCeti.factorialRootsOfUnity B`), namely `i ↦ p(hᵢ)`. The roots `hᵢ` themselves form the
universal such system (`TauCeti.factorialRootChart.universalFactorialRootsOfUnity`), the one
represented by the identity of `H_A`.

The identification `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity` is natural in
`B`, and it turns the precomposition of a point with the antipode `S_A` into inversion of coherent
systems. For the bialgebra structure `TauCeti.factorialRootChart.bialgebra` of `H_A`, it is an
isomorphism `TauCeti.factorialRootChart.convMulEquivFactorialRootsOfUnity` from the convolution
monoid of `B`-points of `lim μ_n` onto the group of coherent systems, so convolution multiplies
root values. Nothing is assumed of `A` or `B`: zero rings, torsion and nilpotents are allowed.

## Main definitions

* `TauCeti.factorialRootChart.universalFactorialRootsOfUnity`: the coherent system `i ↦ hᵢ` of
  roots of unity in `H_A`.
* `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity`: the bijection between
  `A`-algebra maps `H_A → B` and coherent systems of factorial roots of unity in `B`.
* `TauCeti.factorialRootChart.convMulEquivFactorialRootsOfUnity`: the same bijection on the
  convolution monoid of points, as an isomorphism of monoids.

## Main results

* `TauCeti.factorialRootChart.coe_algHomEquivFactorialRootsOfUnity_apply`,
  `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity_symm_apply_root`: the bijection
  sends `p` to `i ↦ p(hᵢ)`, and a coherent system `σ` to the point with `hᵢ ↦ σᵢ`.
* `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity_id`,
  `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity_symm_universalFactorialRootsOfUnity`:
  the identity of `H_A` corresponds to the universal system.
* `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity_comp`,
  `TauCeti.factorialRootChart.comp_algHomEquivFactorialRootsOfUnity_symm`: naturality in `B`.
* `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity_comp_antipode`,
  `TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity_symm_inv`: precomposing with the
  antipode inverts the coherent system.
* `TauCeti.factorialRootChart.convMulEquivFactorialRootsOfUnity_mapValue`: the isomorphism of
  convolution monoids is natural in `B`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the group scheme
  `lim μ_n`, Cartier dual to `ℚ/ℤ`, and its coordinate ring, the colimit of the coordinate rings
  of the `μ_n`.
-/

public section

open scoped Nat
open WithConv

namespace TauCeti

namespace factorialRootChart

variable (A : Type*) [CommRing A]

/-- The universal coherent system of factorial roots of unity: the roots `hᵢ` of the unity-root
colimit `H_A = C_A(1)`, as units with `hᵢ ^ (i + 1)! = 1`. It is the system represented by the
identity of `H_A` (`TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity_id`). -/
noncomputable def universalFactorialRootsOfUnity :
    factorialRootsOfUnity (factorialRootChart A (1 : A)) :=
  ⟨fun i => Units.ofPowEqOne (root A 1 i) (i + 1)! (by simp) (Nat.factorial_ne_zero _),
    mem_factorialRootsOfUnity_iff.2 ⟨Units.ext (by simp), fun i => Units.ext (by simp)⟩⟩

/-- The units of the universal coherent system are the roots `hᵢ`. -/
@[simp]
theorem coe_universalFactorialRootsOfUnity_apply (i : ℕ) :
    ((universalFactorialRootsOfUnity A).val i : factorialRootChart A (1 : A)) = root A 1 i :=
  Units.val_ofPowEqOne _ _ (by simp) (Nat.factorial_ne_zero _)

variable (B : Type*) [CommRing B] [Algebra A B]

/-- **Points of `lim μ_n`.** For a commutative `A`-algebra `B`, the `A`-algebra maps
`p : H_A → B` out of the unity-root colimit correspond to the coherent systems of factorial roots
of unity in `B`: `p` corresponds to `i ↦ p(hᵢ)`, the image of the universal system, and a coherent
system `σ` to the unique point with `hᵢ ↦ σᵢ`. -/
noncomputable def algHomEquivFactorialRootsOfUnity :
    (factorialRootChart A (1 : A) →ₐ[A] B) ≃ factorialRootsOfUnity B where
  toFun p := restrictFactorialRootsOfUnity p (universalFactorialRootsOfUnity A)
  invFun σ := lift (fun i => (σ.val i : B))
    (by rw [factorialRootsOfUnity.apply_zero σ.prop, Units.val_one, map_one])
    (fun i => by rw [← Units.val_pow_eq_pow_val, factorialRootsOfUnity.succ_pow σ.prop])
  left_inv p := algHom_ext fun i => by
    rw [lift_root, restrictFactorialRootsOfUnity_coe_apply,
      coe_universalFactorialRootsOfUnity_apply]
  right_inv σ := Subtype.ext <| funext fun i => Units.ext <| by
    rw [restrictFactorialRootsOfUnity_coe_apply, coe_universalFactorialRootsOfUnity_apply]
    exact lift_root _ _ i

variable {A B}

/-- The coherent system of a point `p : H_A → B` has units `p(hᵢ)`. -/
@[simp]
theorem coe_algHomEquivFactorialRootsOfUnity_apply (p : factorialRootChart A (1 : A) →ₐ[A] B)
    (i : ℕ) :
    ((algHomEquivFactorialRootsOfUnity A B p).val i : B) = p (root A 1 i) := by
  simp [algHomEquivFactorialRootsOfUnity]

/-- The point of a coherent system `σ` sends the root `hᵢ` to `σᵢ`. -/
@[simp]
theorem algHomEquivFactorialRootsOfUnity_symm_apply_root (σ : factorialRootsOfUnity B) (i : ℕ) :
    (algHomEquivFactorialRootsOfUnity A B).symm σ (root A 1 i) = σ.val i := by
  rw [← coe_algHomEquivFactorialRootsOfUnity_apply, Equiv.apply_symm_apply]

/-- The point of a coherent system is determined by its values on the roots: an `A`-algebra map
`H_A → B` sending every `hᵢ` to `σᵢ` is the point of `σ`. -/
theorem eq_algHomEquivFactorialRootsOfUnity_symm {σ : factorialRootsOfUnity B}
    {p : factorialRootChart A (1 : A) →ₐ[A] B} (h : ∀ i, p (root A 1 i) = σ.val i) :
    p = (algHomEquivFactorialRootsOfUnity A B).symm σ :=
  algHom_ext fun i => by rw [h, algHomEquivFactorialRootsOfUnity_symm_apply_root]

variable (A) in
/-- The identity of `H_A` represents the universal coherent system. -/
@[simp]
theorem algHomEquivFactorialRootsOfUnity_id :
    algHomEquivFactorialRootsOfUnity A _ (AlgHom.id A (factorialRootChart A (1 : A))) =
      universalFactorialRootsOfUnity A :=
  Subtype.ext <| funext fun i => Units.ext <| by simp

variable (A) in
/-- The universal coherent system is represented by the identity of `H_A`. -/
@[simp]
theorem algHomEquivFactorialRootsOfUnity_symm_universalFactorialRootsOfUnity :
    (algHomEquivFactorialRootsOfUnity A _).symm (universalFactorialRootsOfUnity A) =
      AlgHom.id A (factorialRootChart A (1 : A)) :=
  (Equiv.symm_apply_eq _).2 (algHomEquivFactorialRootsOfUnity_id A).symm

/-- **Naturality.** For an `A`-algebra map `k : B → C`, the coherent system of `k ∘ p` is the image
of that of `p` under `k`. -/
theorem algHomEquivFactorialRootsOfUnity_comp {C : Type*} [CommRing C] [Algebra A C]
    (k : B →ₐ[A] C) (p : factorialRootChart A (1 : A) →ₐ[A] B) :
    algHomEquivFactorialRootsOfUnity A C (k.comp p) =
      restrictFactorialRootsOfUnity k (algHomEquivFactorialRootsOfUnity A B p) :=
  Subtype.ext <| funext fun i => Units.ext <| by simp

/-- **Naturality** of the inverse: for an `A`-algebra map `k : B → C`, the point of the image of
`σ` under `k` is `k` composed with the point of `σ`. -/
theorem comp_algHomEquivFactorialRootsOfUnity_symm {C : Type*} [CommRing C] [Algebra A C]
    (k : B →ₐ[A] C) (σ : factorialRootsOfUnity B) :
    k.comp ((algHomEquivFactorialRootsOfUnity A B).symm σ) =
      (algHomEquivFactorialRootsOfUnity A C).symm (restrictFactorialRootsOfUnity k σ) := by
  rw [Equiv.eq_symm_apply, algHomEquivFactorialRootsOfUnity_comp, Equiv.apply_symm_apply]

/-- Precomposing a point with the antipode `S_A`, which inverts every root `hᵢ`, inverts its
coherent system. -/
theorem algHomEquivFactorialRootsOfUnity_comp_antipode
    (p : factorialRootChart A (1 : A) →ₐ[A] B) :
    algHomEquivFactorialRootsOfUnity A B (p.comp (antipode A)) =
      (algHomEquivFactorialRootsOfUnity A B p)⁻¹ := by
  refine Subtype.ext <| funext fun i => Units.ext ?_
  rw [coe_algHomEquivFactorialRootsOfUnity_apply, AlgHom.comp_apply, antipode_root, map_pow,
    ← coe_algHomEquivFactorialRootsOfUnity_apply, ← Units.val_pow_eq_pow_val,
    factorialRootsOfUnity.pow_succ_factorial_sub_one_eq_inv (Subtype.prop _)]
  rfl

/-- The point of the inverse of a coherent system `σ` is the point of `σ` composed with the
antipode `S_A`. -/
theorem algHomEquivFactorialRootsOfUnity_symm_inv (σ : factorialRootsOfUnity B) :
    (algHomEquivFactorialRootsOfUnity A B).symm σ⁻¹ =
      ((algHomEquivFactorialRootsOfUnity A B).symm σ).comp (antipode A) := by
  rw [Equiv.symm_apply_eq, algHomEquivFactorialRootsOfUnity_comp_antipode, Equiv.apply_symm_apply]

variable (A B) in
/-- **Convolution points of `lim μ_n`.** For the bialgebra structure
`TauCeti.factorialRootChart.bialgebra` of `H_A`, the bijection
`TauCeti.factorialRootChart.algHomEquivFactorialRootsOfUnity` is an isomorphism from the
convolution monoid of `A`-algebra maps `H_A → B` onto the group of coherent systems of factorial
roots of unity in `B`: the convolution product of two points multiplies their root values, and the
convolution identity is the trivial system. -/
noncomputable def convMulEquivFactorialRootsOfUnity :
    letI := bialgebra A
    WithConv (factorialRootChart A (1 : A) →ₐ[A] B) ≃* factorialRootsOfUnity B :=
  letI := bialgebra A
  { (WithConv.equiv _).trans (algHomEquivFactorialRootsOfUnity A B) with
    map_mul' p q := Subtype.ext <| funext fun i => Units.ext <| by simp }

/-- The isomorphism of convolution monoids is the bijection of points on underlying
`A`-algebra maps. -/
@[simp]
theorem convMulEquivFactorialRootsOfUnity_apply
    (p : WithConv (factorialRootChart A (1 : A) →ₐ[A] B)) :
    convMulEquivFactorialRootsOfUnity A B p = algHomEquivFactorialRootsOfUnity A B p.ofConv :=
  (rfl)

/-- The inverse of the isomorphism of convolution monoids sends a coherent system to its point. -/
@[simp]
theorem convMulEquivFactorialRootsOfUnity_symm_apply (σ : factorialRootsOfUnity B) :
    letI := bialgebra A
    (convMulEquivFactorialRootsOfUnity A B).symm σ =
      toConv ((algHomEquivFactorialRootsOfUnity A B).symm σ) :=
  (rfl)

/-- **Naturality** of the isomorphism of convolution monoids: for an `A`-algebra map `k : B → C`,
the coherent system of the image of a point under `k` is the image under `k` of its coherent
system. -/
theorem convMulEquivFactorialRootsOfUnity_mapValue {C : Type*} [CommRing C] [Algebra A C]
    (k : B →ₐ[A] C) (p : WithConv (factorialRootChart A (1 : A) →ₐ[A] B)) :
    letI := bialgebra A
    convMulEquivFactorialRootsOfUnity A C (AlgHom.mapValue k p) =
      restrictFactorialRootsOfUnity k (convMulEquivFactorialRootsOfUnity A B p) := by
  let := bialgebra A
  rw [convMulEquivFactorialRootsOfUnity_apply, AlgHom.mapValue_apply, ofConv_toConv,
    algHomEquivFactorialRootsOfUnity_comp, convMulEquivFactorialRootsOfUnity_apply]

end factorialRootChart

end TauCeti
