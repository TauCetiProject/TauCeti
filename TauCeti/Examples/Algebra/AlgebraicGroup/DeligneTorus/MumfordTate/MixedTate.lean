/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Product
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# The Mumford–Tate group of the mixed-weight Hodge structure `ℚ(0) ⊕ ℚ(1)`

The direct sum `ℚ(0) ⊕ ℚ(1)` of the trivial Hodge structure, of weight `0`, and the Tate
structure, of weight `-2`, is not pure. In the basis `(e₀, e₁)` of the two summands, a real point
`z ∈ ℂˣ` of the Deligne torus `S` acts by `diag(1, |z|²)`, so its Mumford–Tate group is the torus
`{diag(1, t)} ≅ 𝔾ₘ` of `GL₂`. This file checks the parts of that description that the scalar
clause of the Mumford–Tate API needs:

* the Mumford–Tate group lies in `{diag(1, t)}`: the functions `X₀₁`, `X₁₀` and `X₀₀ - 1` on
  `GL₂` lie in its ideal. The off-diagonal entries come from the endomorphism `diag(1, 0)` of the
  representation; `X₀₀ - 1` comes from the vector `e₀`, which `S` fixes, so `MT` lies in the
  stabilizer of `e₀`;
* it is not trivial: `X₁₁ - 1` is not in its ideal, because `X₁₁` takes the value `|z|²` on the
  points of `S`;
* it contains no scalar matrix other than `1`: a point of `MT` with values in any commutative
  `ℚ`-algebra that is a scalar matrix `t • 1` has `t = 1`.

So the scalar clause, that `MT(V)` contains the scalars `𝔾ₘ ⊆ GL(V)` when `V ≠ 0` is pure of
weight `n ≠ 0`, needs purity: `ℚ(0) ⊕ ℚ(1)` has nonzero weights but its Mumford–Tate group meets
the scalars only in `1`. Compare `MT(ℚ(1)) = 𝔾ₘ`,
`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tateComodule_eq_bot`.

## Main declarations

* `TauCeti.DeligneTorus.mixedTateComodule`: the representation `ℝ(0) × ℝ(1)` of `S`.
* `TauCeti.DeligneTorus.coefficientMatrix_mixedTateComodule`: its coefficient matrix
  `diag(1, Nm)`.
* `TauCeti.DeligneTorus.genericMatrix_zero_one_mem_mumfordTateHopfIdeal_mixedTate`,
  `genericMatrix_one_zero_mem_mumfordTateHopfIdeal_mixedTate`,
  `genericMatrix_zero_zero_sub_one_mem_mumfordTateHopfIdeal_mixedTate`: `MT ⊆ {diag(1, t)}`.
* `TauCeti.DeligneTorus.genericMatrix_one_one_sub_one_notMem_mumfordTateHopfIdeal_mixedTate`,
  `mumfordTateHopfIdeal_mixedTate_ne_augmentation`: `MT` is not trivial.
* `TauCeti.DeligneTorus.eq_one_of_pointToGeneralLinear_eq_scalar_mixedTate`: the only scalar
  point of `MT` is `1`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, p. 31 (the aside after Definition 2.16).
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- `O(S)` as a `ℚ`-algebra through `ℝ`, the target of the rational coordinate maps. -/
private noncomputable local instance : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)

/-- **The representation `ℝ(0) × ℝ(1)` of the Deligne torus**, the real form of the mixed Hodge
structure `ℚ(0) ⊕ ℚ(1)`: the product of the Tate comodules `ℝ(0)` (trivial) and `ℝ(1)` (on
which a point acts by its norm). -/
noncomputable abbrev mixedTateComodule : Comodule ℝ S (ℝ × ℝ) :=
  @Comodule.Prod ℝ _ S _ _ _ ℝ ℝ _ _ (tateComodule ℝ 0) _ _ (tateComodule ℝ 1)

attribute [local instance] mixedTateComodule

/-- **The coefficient matrix of `ℝ(0) × ℝ(1)`** in the basis of the two factors is
`diag(1, Nm)`. -/
theorem coefficientMatrix_mixedTateComodule :
    Comodule.coefficientMatrix (C := S) (Module.Basis.finTwoProd ℝ) =
      !![1, 0; 0, ((normGroupLike : GroupLike ℝ S) : S)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Comodule.coefficientMatrix_apply, Comodule.matrixCoefficient_def]

/-- `Nm ≠ 1` in `O(S)`: the norm character takes the value `2` at the complex point of `S`
with split coordinates `(2, 1)`. -/
theorem normGroupLike_ne_one : ((normGroupLike : GroupLike ℝ S) : S) ≠ 1 := by
  intro h
  let p : WithConv (S →ₐ[ℝ] ℂ) := (complexSplitting ℂ).symm (Units.mk0 2 two_ne_zero, 1)
  have hp : (norm ℂ p : ℂ) = 2 := by
    rw [coe_norm_eq_mul, MulEquiv.apply_symm_apply]
    simp
  have := congr(p.ofConv $h)
  rw [map_one, ← zpow_one (normGroupLike : GroupLike ℝ S), apply_normGroupLike_zpow, zpow_one,
    hp] at this
  norm_num at this

local notation "h₀" => comoduleDeligneHom (M := ℝ × ℝ) (Module.Basis.finTwoProd ℝ)

/-- The rational coordinate map of `ℝ(0) × ℝ(1)` sends the generic matrix to `diag(1, Nm)`. -/
theorem rationalCoordinateMap_genericMatrix_mixedTate (i j : Fin 2) :
    rationalCoordinateMap h₀ (genericMatrix ℚ 2 i j) =
      !![1, 0; 0, ((normGroupLike : GroupLike ℝ S) : S)] i j := by
  rw [rationalCoordinateMap_apply, genericMatrix_apply, comoduleDeligneHom_one_tmul_X,
    coefficientMatrix_mixedTateComodule]

/-- **The off-diagonal entries lie in the Mumford–Tate ideal of `ℚ(0) ⊕ ℚ(1)`**, because the
projection `diag(1, 0)` onto the first summand is an endomorphism of the representation. -/
theorem centralizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTate :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm !![1, 0; 0, 0]) ≤
      mumfordTateHopfIdeal h₀ := by
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) ?_ _ ?_
  · apply LinearMap.prod_ext <;> ext <;> simp [TensorProduct.map_tmul, ← Prod.zero_eq_mk]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]

/-- **`X₀₁` lies in the Mumford–Tate ideal of `ℚ(0) ⊕ ℚ(1)`.** -/
theorem genericMatrix_zero_one_mem_mumfordTateHopfIdeal_mixedTate :
    genericMatrix ℚ 2 0 1 ∈ mumfordTateHopfIdeal h₀ := by
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTate ?_
  rw [← HopfIdeal.mem_toIdeal, centralizerHopfIdeal_toIdeal_eq_map_centralizerIdeal,
    LinearEquiv.apply_symm_apply]
  refine (Ideal.neg_mem_iff _).mp ?_
  convert Ideal.mem_map_of_mem _ (Matrix.commutator_entry_mem_centralizerIdeal
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 1) using 1
  simp [Matrix.mul_apply, genericMatrix_apply]

/-- **`X₁₀` lies in the Mumford–Tate ideal of `ℚ(0) ⊕ ℚ(1)`.** -/
theorem genericMatrix_one_zero_mem_mumfordTateHopfIdeal_mixedTate :
    genericMatrix ℚ 2 1 0 ∈ mumfordTateHopfIdeal h₀ := by
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTate ?_
  rw [← HopfIdeal.mem_toIdeal, centralizerHopfIdeal_toIdeal_eq_map_centralizerIdeal,
    LinearEquiv.apply_symm_apply]
  convert Ideal.mem_map_of_mem _ (Matrix.commutator_entry_mem_centralizerIdeal
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1 0) using 1
  simp [Matrix.mul_apply, genericMatrix_apply]

/-- **`MT(ℚ(0) ⊕ ℚ(1))` fixes the first basis vector**: the stabilizer of `e₀` in the standard
representation of `GL₂` contains the Mumford–Tate group, because `S` acts trivially on the summand
`ℚ(0)`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTate :
    letI := standardComodule ℚ 2
    Comodule.stabilizerHopfIdeal ℚ (coordinateHopfAlgebra ℚ 2) (Pi.single 0 1 : Fin 2 → ℚ) ≤
      mumfordTateHopfIdeal h₀ := by
  let := standardComodule ℚ 2
  -- the rational coordinate map of `h₀`, as a point of `GL₂` with values in `O(S)`
  let g : WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] S) :=
    toConv (rationalCoordinateMap h₀).toRatAlgHom
  have hg : (pointToGeneralLinear 2 g : Matrix (Fin 2) (Fin 2) S) =
      !![1, 0; 0, ((normGroupLike : GroupLike ℝ S) : S)] := by
    ext i j
    rw [pointToGeneralLinear_apply, ← genericMatrix_apply]
    exact rationalCoordinateMap_genericMatrix_mixedTate i j
  have hker : rationalCoordinateKernel h₀ = RingHom.ker g.ofConv := by
    ext x
    simp [mem_rationalCoordinateKernel, g]
  rw [le_mumfordTateHopfIdeal_iff_toIdeal_le_rationalCoordinateKernel, hker,
    Comodule.stabilizerHopfIdeal_le_ker_iff]
  apply (TensorProduct.piScalarRight ℚ S S (Fin 2)).injective
  have := LinearMap.congr_fun (piScalarRight_comp_endOfPoint ℚ 2 g)
    ((1 : S) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [this, Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, hg]
  ext i
  fin_cases i <;> simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Matrix.mulVec, dotProduct]

/-- **`X₀₀ - 1` lies in the Mumford–Tate ideal of `ℚ(0) ⊕ ℚ(1)`.** With
`genericMatrix_zero_one_mem_mumfordTateHopfIdeal_mixedTate` and
`genericMatrix_one_zero_mem_mumfordTateHopfIdeal_mixedTate`, this puts the Mumford–Tate group
inside `{diag(1, t)}`. -/
theorem genericMatrix_zero_zero_sub_one_mem_mumfordTateHopfIdeal_mixedTate :
    genericMatrix ℚ 2 0 0 - 1 ∈ mumfordTateHopfIdeal h₀ := by
  let := standardComodule ℚ 2
  refine stabilizerHopfIdeal_le_mumfordTateHopfIdeal_mixedTate ?_
  have := Comodule.matrixCoefficient_sub_algebraMap_mem_stabilizerHopfIdeal (k := ℚ)
    (H := coordinateHopfAlgebra ℚ 2) (Pi.basisFun ℚ (Fin 2) 0) ((Pi.basisFun ℚ (Fin 2)).coord 0)
  rwa [← Comodule.coefficientMatrix_apply, coefficientMatrix_basisFun, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, map_one, Pi.basisFun_apply] at this

/-- **`X₁₁ - 1` is not in the Mumford–Tate ideal of `ℚ(0) ⊕ ℚ(1)`**: it takes the value
`Nm - 1 ≠ 0` on `S`. -/
theorem genericMatrix_one_one_sub_one_notMem_mumfordTateHopfIdeal_mixedTate :
    genericMatrix ℚ 2 1 1 - 1 ∉ mumfordTateHopfIdeal h₀ := by
  intro hx
  have := mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel h₀ hx
  rw [mem_rationalCoordinateKernel, ← rationalCoordinateMap_apply, map_sub, map_one,
    rationalCoordinateMap_genericMatrix_mixedTate, sub_eq_zero] at this
  exact normGroupLike_ne_one (by simpa using this)

/-- **The Mumford–Tate group of `ℚ(0) ⊕ ℚ(1)` is not trivial.** -/
theorem mumfordTateHopfIdeal_mixedTate_ne_augmentation :
    mumfordTateHopfIdeal h₀ ≠ HopfIdeal.augmentation ℚ (coordinateHopfAlgebra ℚ 2) := by
  rw [Ne, mumfordTateHopfIdeal_eq_augmentation_iff]
  intro h
  have := h ((1 : ℝ) ⊗ₜ[ℚ] genericMatrix ℚ 2 1 1)
  rw [← rationalCoordinateMap_apply, rationalCoordinateMap_genericMatrix_mixedTate] at this
  exact normGroupLike_ne_one (by simpa [genericMatrix_apply] using this)

/-- **The Mumford–Tate group of `ℚ(0) ⊕ ℚ(1)` meets the scalars only in `1`.** A point of `GL₂`
with values in a commutative `ℚ`-algebra `A` that lies in the Mumford–Tate group and is a scalar
matrix `t • 1` has `t = 1`. So the scalar clause for pure Hodge structures of nonzero weight
fails for this mixed one. -/
theorem eq_one_of_pointToGeneralLinear_eq_scalar_mixedTate {A : Type*} [CommRing A]
    [Algebra ℚ A] (g : WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] A))
    (hg : (mumfordTateHopfIdeal h₀).toIdeal ≤ RingHom.ker g.ofConv) {t : A}
    (ht : (pointToGeneralLinear 2 g : Matrix (Fin 2) (Fin 2) A) = Matrix.scalar (Fin 2) t) :
    t = 1 := by
  have h0 := hg genericMatrix_zero_zero_sub_one_mem_mumfordTateHopfIdeal_mixedTate
  have h1 := congr_fun₂ ht 0 0
  rw [pointToGeneralLinear_apply] at h1
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero, genericMatrix_apply] at h0
  simpa [h0] using h1.symm

end TauCeti.DeligneTorus
