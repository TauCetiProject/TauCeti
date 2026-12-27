/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.LinearAlgebra.Multilinear.Bilinear
import TauCeti.LinearAlgebra.TensorSquare

/-!
# Recognizing a second exterior power

An alternating bilinear map `ω : M → M → N` induces, by the universal property of the exterior
power, a linear map `⋀²M → N` sending `x ∧ y` to `ω x y`. This file records when that map is an
isomorphism: if `M` has a basis `b` indexed by a linearly ordered type and the values
`ω (b i) (b j)` for `i < j` form a basis of `N`, then `⋀²M ≃ N`.

This is how a module presented by a basis of "brackets" of basis vectors, such as the degree-one
piece of the graded Lie algebra of a free group, is identified with an exterior square without
comparing the index set `{(i, j) | i < j}` with Mathlib's index set of two-element subsets.

## Main definitions

* `exteriorPower.antisymmetrizeTwo`: antisymmetrization from the exterior square to the binary
  tensor square.
* `exteriorPower.wedgeTwo`: the projection from the binary tensor square to the exterior square.
* `LinearMap.IsAlt.exteriorSquareEquiv`: the isomorphism `⋀²M ≃ N` induced by an alternating
  bilinear map carrying the ordered pairs of a basis of `M` to a basis of `N`.

## Main results

* `LinearMap.IsAlt.exteriorSquareEquiv_ιMulti`: the isomorphism sends `x ∧ y` to `ω x y`.
* `LinearMap.IsAlt.exteriorSquareEquiv_symm_apply`: its inverse sends the basis vector indexed by
  `i < j` to `b i ∧ b j`.
* `exteriorPower.ιMulti_two_add_left`, `exteriorPower.ιMulti_two_add_right`,
  `exteriorPower.ιMulti_two_smul_left`, `exteriorPower.ιMulti_two_smul_right`,
  `exteriorPower.ιMulti_two_neg_left`, `exteriorPower.ιMulti_two_neg_right`,
  `exteriorPower.ιMulti_two_sub_right`,
  `exteriorPower.ιMulti_two_swap`, and `exteriorPower.ιMulti_two_self`: the wedge `u ∧ w` of two
  vectors is bilinear and alternating.
* `exteriorPower.ιMulti_two_zero_left` and `exteriorPower.ιMulti_two_zero_right`: a wedge with a
  zero factor vanishes.
* `exteriorPower.ιMulti_two_swap_of_lt` and `exteriorPower.ιMulti_two_comp`: wedges of two
  vectors of a family, normalized to increasing order and written as vectors of length two.
* `exteriorPower.ιMulti_two_rev`: the wedge of a family of two vectors, starting from either one.
* `exteriorPower.linearMap_ext_ιMulti_two`: linear maps out of `⋀²M` are determined on pure wedges
  `u ∧ v`.

When `⋀²M` vanishes, as it does for an invertible module or a cyclic one
(`exteriorPower.subsingleton_of_span_eq_top_of_card_lt`), every alternating bilinear map on `M` is
zero (`LinearMap.IsAlt.apply_eq_zero_of_subsingleton_exteriorSquare`), the factors of `M ⊗ M`
commute (`TensorProduct.tmul_comm_of_subsingleton_exteriorSquare`), the values of a linear map from
`M` to an algebra commute (`LinearMap.commute_apply_of_subsingleton_exteriorSquare`), and an
alternating map vanishes when two of its arguments lie in the image of a linear map from `M`
(`AlternatingMap.map_eq_zero_of_subsingleton_exteriorSquare`).
-/

public section

open scoped TensorProduct

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical linear map from the binary tensor square to the exterior square,
sending `u ⊗ₜ v` to `u ∧ v`. -/
noncomputable def wedgeTwo : M ⊗[R] M →ₗ[R] ⋀[R]^2 M :=
  (fromTensorPower R M 2).comp (TauCeti.tensorProductEquivTensorSquare R M).toLinearMap

/-- The projection sends a pure tensor to the wedge of its factors. -/
@[simp]
theorem wedgeTwo_tmul (u v : M) : wedgeTwo (u ⊗ₜ[R] v) = ιMulti R 2 ![u, v] := by
  simp only [wedgeTwo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TauCeti.tensorProductEquivTensorSquare_tmul, fromTensorPower_tprod]

/-- The projection to the exterior square commutes with linear maps of the coefficient module. -/
theorem wedgeTwo_comp_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    wedgeTwo.comp (TensorProduct.map f f) = (map 2 f).comp wedgeTwo :=
  TensorProduct.ext' fun u v ↦ by
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, wedgeTwo_tmul, map_apply_ιMulti_two]

/-- The wedge `u ∧ w` is additive in `u`. -/
theorem ιMulti_two_add_left (u u' w : M) :
    ιMulti R 2 ![u + u', w] = ιMulti R 2 ![u, w] + ιMulti R 2 ![u', w] :=
  Subtype.ext <| by simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, add_mul]

/-- The wedge `u ∧ w` is additive in `w`. -/
theorem ιMulti_two_add_right (u w w' : M) :
    ιMulti R 2 ![u, w + w'] = ιMulti R 2 ![u, w] + ιMulti R 2 ![u, w'] := by
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, mul_add]

/-- The wedge `u ∧ w` is homogeneous in `w`. -/
theorem ιMulti_two_smul_right (u w : M) (c : R) :
    ιMulti R 2 ![u, c • w] = c • ιMulti R 2 ![u, w] := by
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]

/-- The wedge `u ∧ w` is homogeneous in `u`. -/
theorem ιMulti_two_smul_left (u w : M) (c : R) :
    ιMulti R 2 ![c • u, w] = c • ιMulti R 2 ![u, w] := by
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]

/-- The wedge `u ∧ w` changes sign when `w` is negated. -/
theorem ιMulti_two_neg_right (u w : M) :
    ιMulti R 2 ![u, -w] = -ιMulti R 2 ![u, w] := by
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]

/-- The wedge `u ∧ w` changes sign when `u` is negated. -/
theorem ιMulti_two_neg_left (u w : M) :
    ιMulti R 2 ![-u, w] = -ιMulti R 2 ![u, w] := by
  apply Subtype.ext
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]

/-- The wedge `u ∧ w` is subtractive in `w`. -/
theorem ιMulti_two_sub_right (u w w' : M) :
    ιMulti R 2 ![u, w - w'] = ιMulti R 2 ![u, w] - ιMulti R 2 ![u, w'] := by
  rw [sub_eq_add_neg w, ιMulti_two_add_right, ιMulti_two_neg_right, sub_eq_add_neg]

/-- The wedge `u ∧ w` is antisymmetric: `w ∧ u = -(u ∧ w)`. -/
theorem ιMulti_two_swap (u w : M) :
    ιMulti R 2 ![w, u] = -ιMulti R 2 ![u, w] := by
  simpa using (ιMulti R 2).map_swap ![u, w] (i := 0) (j := 1) Fin.zero_ne_one

/-- Wedges of two vectors of a family indexed by a linear order are normalized to increasing
order. The order hypothesis lets `simp` use this rule only in that direction. -/
theorem ιMulti_two_swap_of_lt {ι : Type*} [LinearOrder ι] (v : ι → M) {i j : ι} (_ : j < i) :
    ιMulti R 2 ![v i, v j] = -ιMulti R 2 ![v j, v i] :=
  ιMulti_two_swap _ _

/-- The wedge of the two vectors of a family indexed by `Fin 2`, starting from the vector at `i`,
is `(-1) ^ i` times the wedge in the given order. -/
theorem ιMulti_two_rev (v : Fin 2 → M) (i : Fin 2) :
    ιMulti R 2 ![v i, v i.rev] = (-1 : R) ^ (i : ℕ) • ιMulti R 2 ![v 0, v 1] := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp
  · rw [Fin.val_one, pow_one, ← ιMulti_two_smul_left, neg_one_smul, ιMulti_two_neg_left,
      ← ιMulti_two_swap]
    simp

/-- The wedge of the vectors `v (p 0)` and `v (p 1)` of a family `v`, indexed through
`p : Fin 2 → ι`, written as a vector of length two. -/
theorem ιMulti_two_comp {ι : Type*} (v : ι → M) (p : Fin 2 → ι) :
    ιMulti R 2 (fun j ↦ v (p j)) = ιMulti R 2 ![v (p 0), v (p 1)] := by
  congr 1
  ext j : 1
  fin_cases j <;> rfl

/-- The wedge `u ∧ u` of a vector with itself vanishes. -/
theorem ιMulti_two_self (u : M) : ιMulti R 2 ![u, u] = 0 :=
  (ιMulti R 2).map_vecCons_self u

/-- The wedge `0 ∧ w` vanishes. -/
@[simp]
theorem ιMulti_two_zero_left (w : M) : ιMulti R 2 ![0, w] = 0 :=
  (ιMulti R 2).map_coord_zero 0 rfl

/-- The wedge `u ∧ 0` vanishes. -/
@[simp]
theorem ιMulti_two_zero_right (u : M) : ιMulti R 2 ![u, 0] = 0 :=
  (ιMulti R 2).map_coord_zero 1 rfl

/-- Two linear maps out of `⋀[R]^2 M` agree if they agree on all pure wedges `u ∧ v`. -/
theorem linearMap_ext_ιMulti_two {N : Type*} [AddCommGroup N] [Module R N]
    {f g : ⋀[R]^2 M →ₗ[R] N}
    (h : ∀ u v : M, f (ιMulti R 2 ![u, v]) = g (ιMulti R 2 ![u, v])) : f = g :=
  linearMap_ext <| AlternatingMap.ext fun v ↦ by rw [← FinVec.etaExpand_eq v]; exact h (v 0) (v 1)

/-- Binary antisymmetrization sends an ordered wedge to the difference of the two
ordered tensors. -/
noncomputable def antisymmetrizeTwo : ⋀[R]^2 M →ₗ[R] M ⊗[R] M :=
  (TauCeti.tensorProductEquivTensorSquare R M).symm.toLinearMap ∘ₗ toTensorPower R M 2

/-- Antisymmetrization on a pure wedge has coefficient one on the first ordering. -/
@[simp]
theorem antisymmetrizeTwo_ιMulti (u v : M) :
    antisymmetrizeTwo (ιMulti R 2 ![u, v]) = u ⊗ₜ v - v ⊗ₜ u := by
  simp only [antisymmetrizeTwo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    toTensorPower_ιMulti_two, map_sub, TauCeti.tensorProductEquivTensorSquare_symm_tprod,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Projecting the antisymmetrized tensor back to the exterior square doubles the wedge. -/
@[simp]
theorem wedgeTwo_comp_antisymmetrizeTwo :
    wedgeTwo ∘ₗ antisymmetrizeTwo = (2 : ℕ) • (LinearMap.id : ⋀[R]^2 M →ₗ[R] _) := by
  rw [wedgeTwo, antisymmetrizeTwo, LinearMap.comp_assoc, LinearEquiv.comp_symm_assoc,
    fromTensorPower_comp_toTensorPower 2, Nat.factorial_two]

/-- Antisymmetrization after wedge projection subtracts the transposed tensor. -/
@[simp]
theorem antisymmetrizeTwo_comp_wedgeTwo :
    antisymmetrizeTwo ∘ₗ wedgeTwo = LinearMap.id - (TensorProduct.comm R M M).toLinearMap :=
  TensorProduct.ext' fun u v ↦ by simp

/-- Binary antisymmetrization is natural in the coefficient module. -/
theorem antisymmetrizeTwo_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    antisymmetrizeTwo ∘ₗ map 2 f = TensorProduct.map f f ∘ₗ antisymmetrizeTwo := by
  rw [antisymmetrizeTwo, antisymmetrizeTwo, LinearMap.comp_assoc, toTensorPower_comp_map 2 f]
  exact LinearMap.ext fun x ↦
    TauCeti.tensorProductEquivTensorSquare_symm_map R M f (toTensorPower R M 2 x)

end exteriorPower

namespace LinearMap.IsAlt

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [LinearOrder ι] {ω : M →ₗ[R] M →ₗ[R] N}

/-- **Recognizing an exterior square.** Let `ω` be an alternating bilinear map, `b` a basis of `M`
indexed by a linearly ordered type, and `c` a basis of `N` indexed by the pairs `i < j` with
`c (i, j) = ω (b i) (b j)`. Then the linear map `⋀²M → N` induced by `ω`, which sends `x ∧ y` to
`ω x y` (`LinearMap.IsAlt.exteriorSquareEquiv_ιMulti`), is an isomorphism. -/
noncomputable def exteriorSquareEquiv (hω : ω.IsAlt) (b : Module.Basis ι R M)
    (c : Module.Basis {ij : ι × ι // ij.1 < ij.2} R N)
    (hc : ∀ ij, ω (b ij.val.1) (b ij.val.2) = c ij) : ⋀[R]^2 M ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap (exteriorPower.alternatingMapLinearEquiv hω.toAlternatingMap)
    (c.constr R fun ij ↦ exteriorPower.ιMulti R 2 ![b ij.val.1, b ij.val.2])
    (c.ext fun ij ↦ by
      simp [Module.Basis.constr_basis, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, hc])
    (exteriorPower.linearMap_ext <| b.ext_alternating fun v hv ↦ by
      have hv01 : v 0 ≠ v 1 := hv.ne (by decide)
      have hbv : (fun i ↦ b (v i)) = ![b (v 0), b (v 1)] := by
        ext i
        fin_cases i <;> rfl
      simp only [hbv, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, toAlternatingMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.id_apply]
      rcases hv01.lt_or_gt with h | h
      · rw [hc ⟨(v 0, v 1), h⟩, Module.Basis.constr_basis]
      · -- The pair is out of order: swap it, at the cost of a sign on both sides.
        have hswap : ![b (v 0), b (v 1)] = ![b (v 1), b (v 0)] ∘ Equiv.swap 0 1 := by
          ext i
          fin_cases i <;> rfl
        rw [← hω.neg, hc ⟨(v 1, v 0), h⟩, map_neg, Module.Basis.constr_basis, hswap,
          AlternatingMap.map_swap _ _ (by decide)])

/-- The isomorphism induced by `ω` sends `x ∧ y` to `ω x y`. -/
@[simp]
theorem exteriorSquareEquiv_ιMulti (hω : ω.IsAlt) (b : Module.Basis ι R M)
    (c : Module.Basis {ij : ι × ι // ij.1 < ij.2} R N)
    (hc : ∀ ij, ω (b ij.val.1) (b ij.val.2) = c ij) (v : Fin 2 → M) :
    hω.exteriorSquareEquiv b c hc (exteriorPower.ιMulti R 2 v) = ω (v 0) (v 1) := by
  simp [exteriorSquareEquiv, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- The inverse isomorphism sends the basis vector of `N` indexed by `i < j` to `b i ∧ b j`. -/
@[simp]
theorem exteriorSquareEquiv_symm_apply (hω : ω.IsAlt) (b : Module.Basis ι R M)
    (c : Module.Basis {ij : ι × ι // ij.1 < ij.2} R N)
    (hc : ∀ ij, ω (b ij.val.1) (b ij.val.2) = c ij) (ij : {ij : ι × ι // ij.1 < ij.2}) :
    (hω.exteriorSquareEquiv b c hc).symm (c ij) =
      exteriorPower.ιMulti R 2 ![b ij.val.1, b ij.val.2] := by
  simp [exteriorSquareEquiv, Module.Basis.constr_basis]

end LinearMap.IsAlt

section Subsingleton

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid P] [Module R P]
  [Subsingleton (⋀[R]^2 M)]

/-- If `⋀²M` vanishes, so does every alternating bilinear map on `M`. -/
theorem LinearMap.IsAlt.apply_eq_zero_of_subsingleton_exteriorSquare {ω : M →ₗ[R] M →ₗ[R] P}
    (hω : ω.IsAlt) (x y : M) : ω x y = 0 := by
  -- The universal property of `⋀²M` needs an additive group. `P` has negatives, given by `-1 : R`.
  let := Module.addCommMonoidToAddCommGroup R (M := P)
  have h := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti hω.toAlternatingMap ![x, y]
  rw [Subsingleton.elim (exteriorPower.ιMulti R 2 ![x, y]) 0, map_zero] at h
  simpa using h.symm

variable (R) in
/-- If `⋀²M` vanishes, the two factors of `M ⊗ M` commute. For an invertible module this is
`Module.Invertible.tmul_comm`. -/
theorem TensorProduct.tmul_comm_of_subsingleton_exteriorSquare (x y : M) :
    x ⊗ₜ[R] y = y ⊗ₜ x := by
  have h := exteriorPower.antisymmetrizeTwo_ιMulti (R := R) x y
  rw [Subsingleton.elim (exteriorPower.ιMulti R 2 ![x, y]) 0, map_zero] at h
  exact sub_eq_zero.mp h.symm

/-- If `⋀²M` vanishes, the values of a linear map from `M` to an algebra commute with each other. -/
theorem LinearMap.commute_apply_of_subsingleton_exteriorSquare {A : Type*}
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (f : M →ₗ[R] A) (x y : M) : Commute (f x) (f y) := by
  simpa only [commute_iff_eq, TensorProduct.map_tmul, LinearMap.mul'_apply] using
    congr(LinearMap.mul' R A (TensorProduct.map f f
      $(TensorProduct.tmul_comm_of_subsingleton_exteriorSquare R x y)))

/-- Let `φ : M → N` be a linear map from a module with `⋀²M = 0`. An alternating map on `N`
vanishes when two of its arguments lie in the image of `φ`. -/
theorem AlternatingMap.map_eq_zero_of_subsingleton_exteriorSquare [AddCommMonoid N] [Module R N]
    {ι : Type*} (f : N [⋀^ι]→ₗ[R] P) (φ : M →ₗ[R] N) {v : ι → N} {i j : ι} (hij : i ≠ j) {x y : M}
    (hi : v i = φ x) (hj : v j = φ y) : f v = 0 := by
  classical
  have happly (a b : M) : (f.toMultilinearMap.toLinearMap₂ v hij).compl₁₂ φ φ a b =
      f (Function.update (Function.update v j (φ b)) i (φ a)) := by
    rw [LinearMap.compl₁₂_apply, MultilinearMap.toLinearMap₂_apply,
      AlternatingMap.coe_multilinearMap]
  have hω : ((f.toMultilinearMap.toLinearMap₂ v hij).compl₁₂ φ φ).IsAlt := fun a ↦
    (happly a a).trans (f.map_update_update v hij.symm (φ a))
  simpa only [happly, ← hi, ← hj, Function.update_eq_self] using
    hω.apply_eq_zero_of_subsingleton_exteriorSquare x y

end Subsingleton
