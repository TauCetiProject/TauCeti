/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.LinearAlgebra.TensorAlgebra.Projection
import TauCeti.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.SquareZero

/-!
# Exterior powers of a module twisted by an invertible module

Let `M` be a module over a commutative ring `R` and let `L` be an invertible `R`-module. Then

`⋀ⁿ(M ⊗ L) ≃ ⋀ⁿM ⊗ L^{⊗n}`, `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ) ↦ (m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)`

(`exteriorPower.tensorLineEquiv`), naturally in `M` and `L`. There is no condition on `M`.

This computes the exterior powers of a twist by a line bundle. For example, the Koszul complex of a
map `π^*E ⊗ 𝒪(-1) ⟶ 𝒪` on a projective bundle with projection `π` has the terms
`⋀ⁿ(π^*E ⊗ 𝒪(-1))`, and over an affine open set the equivalence identifies them with
`π^*⋀ⁿE ⊗ 𝒪(-n)`.

The only property of `L` that is used is `⋀²L = 0`, which holds for invertible modules
(`exteriorPower.subsingleton_two_of_invertible`) and for cyclic modules
(`exteriorPower.subsingleton_of_span_eq_top_of_card_lt`). It is also necessary: for `M = R` and
`n = 2` the right side vanishes and the left side is `⋀²L`.

To construct the map, send `m ⊗ l` to `m ⊗ l` in the algebra `⋀M ⊗ T(L)`, where `T(L)` is the tensor
algebra. The images have square zero, because `⋀²L = 0` makes the degree one elements of `T(L)`
commute, so the map extends to `⋀(M ⊗ L)`. Its part of degree `n` is the map above.
-/

public section

open TensorProduct

namespace exteriorPower

variable {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
  {n : ℕ}

section Construction

variable (R M L) [Subsingleton (⋀[R]^2 L)]

/-- The algebra map `⋀(M ⊗ L) ⟶ ⋀M ⊗ T(L)` extending `m ⊗ l ↦ m ⊗ l`. -/
private noncomputable def tensorLineAlgHom :
    ExteriorAlgebra R (M ⊗[R] L) →ₐ[R] ExteriorAlgebra R M ⊗[R] TensorAlgebra R L :=
  ExteriorAlgebra.lift R ⟨TensorProduct.map (ExteriorAlgebra.ι R) (TensorAlgebra.ι R),
    TensorProduct.map_mul_self_eq_zero ExteriorAlgebra.ι_sq_zero
      (TensorAlgebra.ι R).commute_apply_of_subsingleton_exteriorSquare⟩

private theorem tensorLineAlgHom_ιMulti (m : Fin n → M) (l : Fin n → L) :
    tensorLineAlgHom R M L (ExteriorAlgebra.ιMulti R n fun i ↦ m i ⊗ₜ l i) =
      ExteriorAlgebra.ιMulti R n m ⊗ₜ TensorAlgebra.tprod R L n l := by
  simp [ExteriorAlgebra.ιMulti_apply, map_list_prod, Function.comp_def, tensorLineAlgHom,
    TensorAlgebra.tprod_apply]

variable (n) in
/-- The part of degree `n` of `tensorLineAlgHom`. -/
private noncomputable def toTensorLine : ⋀[R]^n (M ⊗[R] L) →ₗ[R] ⋀[R]^n M ⊗[R] ⨂[R]^n L :=
  TensorProduct.map (ExteriorAlgebra.toExteriorPower R M n)
      (TensorAlgebra.tensorPowerProjection n) ∘ₗ
    (tensorLineAlgHom R M L).toLinearMap ∘ₗ (⋀[R]^n (M ⊗[R] L)).subtype

private theorem toTensorLine_ιMulti (m : Fin n → M) (l : Fin n → L) :
    toTensorLine R M L n (ιMulti R n fun i ↦ m i ⊗ₜ l i) =
      ιMulti R n m ⊗ₜ PiTensorProduct.tprod R l := by
  simp only [toTensorLine, LinearMap.comp_apply, Submodule.subtype_apply, ιMulti_apply_coe,
    AlgHom.toLinearMap_apply, tensorLineAlgHom_ιMulti, map_tmul,
    TensorAlgebra.tensorPowerProjection_tprod_self]
  rw [← ιMulti_apply_coe, ExteriorAlgebra.toExteriorPower_coe]

variable (n) in
/-- The exterior product `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)`, as an alternating map in `m` whose values are
multilinear maps in `l`. -/
private noncomputable def tmulAlternatingMap :
    M [⋀^Fin n]→ₗ[R] MultilinearMap (.id R) (fun _ : Fin n ↦ L) (⋀[R]^n (M ⊗[R] L)) where
  toMultilinearMap := (MultilinearMap.piLinearMap (ιMulti R n).toMultilinearMap).compLinearMap
    fun _ ↦ TensorProduct.mk R M L
  map_eq_zero_of_eq' m i j h hij := MultilinearMap.ext fun l ↦ by
    simpa using (ιMulti R n).map_eq_zero_of_subsingleton_exteriorSquare
      (v := fun k ↦ m k ⊗ₜ[R] l k) (TensorProduct.mk R M L (m i)) hij
      (x := l i) (y := l j) (by simp) (by simp [h])

private theorem tmulAlternatingMap_apply (m : Fin n → M) (l : Fin n → L) :
    tmulAlternatingMap R M L n m l = ιMulti R n fun i ↦ m i ⊗ₜ l i := by
  simp [tmulAlternatingMap]

variable (n) in
/-- The inverse map `(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ) ↦ (m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)`. -/
private noncomputable def ofTensorLine : ⋀[R]^n M ⊗[R] ⨂[R]^n L →ₗ[R] ⋀[R]^n (M ⊗[R] L) :=
  TensorProduct.lift <| alternatingMapLinearEquiv (N := ⨂[R]^n L →ₗ[R] ⋀[R]^n (M ⊗[R] L)) <|
    PiTensorProduct.lift.toLinearMap.compAlternatingMap (tmulAlternatingMap R M L n)

private theorem ofTensorLine_tmul (m : Fin n → M) (l : Fin n → L) :
    ofTensorLine R M L n (ιMulti R n m ⊗ₜ PiTensorProduct.tprod R l) =
      ιMulti R n fun i ↦ m i ⊗ₜ l i := by
  simp [ofTensorLine, tmulAlternatingMap_apply]

variable (n) in
/-- **Exterior powers of a twist.** If `⋀²L = 0`, for instance if `L` is invertible, then
`⋀ⁿ(M ⊗ L) ≃ ⋀ⁿM ⊗ L^{⊗n}`. On exterior products of pure tensors the map is given by
`exteriorPower.tensorLineEquiv_ιMulti`. -/
noncomputable def tensorLineEquiv : ⋀[R]^n (M ⊗[R] L) ≃ₗ[R] ⋀[R]^n M ⊗[R] ⨂[R]^n L :=
  .ofLinearMap (toTensorLine R M L n) (ofTensorLine R M L n)
    (TensorProduct.ext <| LinearMap.ext_on_range (ιMulti_span R n M) fun m ↦ by
      ext l; simp [ofTensorLine_tmul, toTensorLine_ιMulti])
    (linearMap_ext_tmul fun m l ↦ by simp [ofTensorLine_tmul, toTensorLine_ιMulti])

end Construction

variable [Subsingleton (⋀[R]^2 L)]

/-- `exteriorPower.tensorLineEquiv` sends `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)`. -/
@[simp]
theorem tensorLineEquiv_ιMulti (m : Fin n → M) (l : Fin n → L) :
    tensorLineEquiv R M L n (ιMulti R n fun i ↦ m i ⊗ₜ l i) =
      ιMulti R n m ⊗ₜ PiTensorProduct.tprod R l := by
  simp [tensorLineEquiv, toTensorLine_ιMulti]

/-- The inverse of `exteriorPower.tensorLineEquiv` sends `(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)` to
`(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)`. -/
@[simp]
theorem tensorLineEquiv_symm_tmul (m : Fin n → M) (l : Fin n → L) :
    (tensorLineEquiv R M L n).symm (ιMulti R n m ⊗ₜ PiTensorProduct.tprod R l) =
      ιMulti R n fun i ↦ m i ⊗ₜ l i := by
  simp [tensorLineEquiv, ofTensorLine_tmul]

/-- `exteriorPower.tensorLineEquiv` is natural in both modules. -/
theorem tensorLineEquiv_naturality {M' L' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup L'] [Module R L'] [Subsingleton (⋀[R]^2 L')] (f : M →ₗ[R] M') (g : L →ₗ[R] L') :
    (tensorLineEquiv R M' L' n).toLinearMap ∘ₗ map n (TensorProduct.map f g) =
      TensorProduct.map (map n f) (PiTensorProduct.map fun _ ↦ g) ∘ₗ
        (tensorLineEquiv R M L n).toLinearMap :=
  linearMap_ext_tmul fun m l ↦ by simp [Function.comp_def]

end exteriorPower
