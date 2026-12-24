/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.DirectSum
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul

/-!
# Semi-invariant matrix coefficients

Let `C` be a coalgebra over a commutative ring `R`, let `f : C → D` be a linear map and let `g` be
an element of `D`. A vector `m` of a right comodule `M` is semi-invariant when
`(id ⊗ f)(ρ m) = m ⊗ g` (`LinearMap.semiInvariants`). For the coordinate ring `C` of an affine
group `G`, the restriction `f` of functions to a closed subgroup `N` and `g = 1`, these are the
vectors invariant under `N`; for a character `g` of `N` they are the vectors on which `N` acts
through `g`. On the regular comodule `C` the condition is `(id ⊗ f)(Δ c) = c ⊗ g`: the function
`c` is semi-invariant under right translation by `N`, as an equation of the coaction and not only
on rational points.

This file computes the semi-invariant functions among the matrix coefficients. The comultiplication
of the matrix coefficient `c(φ, m) = (φ ⊗ id)(ρ m)` only involves the coaction on the vector `m`
(`TauCeti.Comodule.lTensor_comul_matrixCoefficientTensor`). So for a family of comodules `Mᵢ`
whose assembled coefficient map `⨁ᵢ Mᵢ* ⊗ Mᵢ → C` is injective, an element of the direct sum has
a semi-invariant coefficient function exactly when each component lies in the image of
`Mᵢ* ⊗ Sᵢ`, where `Sᵢ` is the module of semi-invariant vectors of `Mᵢ`
(`TauCeti.Comodule.directSumMatrixCoefficientTensor_mem_semiInvariants_iff`). When the coefficient
map is bijective, as in the algebraic Peter–Weyl theorem for pairwise non-isomorphic simple
comodules with scalar endomorphisms of a linearly reductive coalgebra over a field
(`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId`), this gives the
decomposition

```text
⨁ᵢ Mᵢ* ⊗ Sᵢ ≃ { c : C | (id ⊗ f)(Δ c) = c ⊗ g }
```

of the semi-invariant functions (`TauCeti.Comodule.matrixCoefficientSemiInvariantsEquiv`). For a
linearly reductive group `G` with simple representations `Vᵢ` and a closed subgroup `N` it reads
`O(G)^N ≃ ⨁ᵢ Vᵢ* ⊗ Vᵢ^N`, for the invariants under right translation by `N`. When `f` is a
morphism of coalgebras and `g = 1`, the semi-invariant vectors are the fixed vectors of the
corestricted comodule (`LinearMap.semiInvariants_one_corestrict`).

The statements hold over a commutative ring when `D` and the dual modules `Mᵢ*` are flat, which is
automatic over a field.

## Main declarations

* `TauCeti.Comodule.lTensor_comul_matrixCoefficientTensor`: the comultiplication of a matrix
  coefficient, with `f` applied to the second factor, in terms of the coaction on the vector.
* `TauCeti.Comodule.directSumMatrixCoefficientTensor_mem_semiInvariants_iff`: the coefficient
  functions that are semi-invariant are those of the semi-invariant vectors.
* `TauCeti.Comodule.matrixCoefficientSemiInvariantsEquiv`: the decomposition of the
  semi-invariant functions when the coefficient map is bijective.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.3.7.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.Comodule

section CommSemiring

variable {R C D M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The comultiplication of a matrix coefficient, with a linear map `f` applied to its second
factor, is the coefficient map applied to the coaction on the vector factor followed by `f`:
`(id ⊗ f)(Δ c(φ, m)) = ∑ c(φ, m₍₀₎) ⊗ f(m₍₁₎)`. -/
theorem lTensor_comul_matrixCoefficientTensor (f : C →ₗ[R] D) (z : Module.Dual R M ⊗[R] M) :
    f.lTensor C (Coalgebra.comul (matrixCoefficientTensor (R := R) (C := C) z)) =
      (matrixCoefficientTensor (R := R) (C := C) (M := M)).rTensor D
        ((TensorProduct.assoc R (Module.Dual R M) M D).symm
          ((f.lTensor M ∘ₗ coact (R := R) (C := C)).lTensor (Module.Dual R M) z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul φ m =>
    rw [matrixCoefficientTensor_tmul, comul_matrixCoefficient, LinearMap.lTensor_tmul,
      LinearMap.comp_apply]
    induction coact (R := R) (C := C) m using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul m' c => simp

end CommSemiring

section CommRing

variable {R C D : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D]

variable {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, Comodule R C (M i)]

/-- The assembled coefficient map intertwines the comultiplication of `C`, with `f` applied to its
second factor, and the direct sum of the coactions on the vector factors followed by `f`. -/
private theorem lTensor_comul_directSumMatrixCoefficientTensor (f : C →ₗ[R] D)
    (x : ⨁ i, Module.Dual R (M i) ⊗[R] M i) :
    f.lTensor C (Coalgebra.comul (directSumMatrixCoefficientTensor (R := R) (C := C) M x)) =
      (directSumMatrixCoefficientTensor (R := R) (C := C) M).rTensor D
        ((TensorProduct.directSumLeft R R (fun i ↦ Module.Dual R (M i) ⊗[R] M i) D).symm
          (DirectSum.lmap (fun i ↦
            (TensorProduct.assoc R (Module.Dual R (M i)) (M i) D).symm.toLinearMap ∘ₗ
              (f.lTensor (M i) ∘ₗ coact (R := R) (C := C)).lTensor (Module.Dual R (M i))) x)) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i z =>
    have hlof : directSumMatrixCoefficientTensor (R := R) (C := C) M ∘ₗ DirectSum.lof R ι _ i =
        matrixCoefficientTensor (R := R) (C := C) (M := M i) :=
      LinearMap.ext fun w ↦ directSumMatrixCoefficientTensor_lof M i w
    rw [← DirectSum.lof_eq_of R, directSumMatrixCoefficientTensor_lof,
      lTensor_comul_matrixCoefficientTensor, DirectSum.lmap_lof, DirectSum.lof_eq_of,
      TensorProduct.directSumLeft_symm_of, ← LinearMap.rTensor_comp_apply, hlof,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- **The semi-invariant coefficient functions are the coefficients of the semi-invariant
vectors.** Let `Mᵢ` be a family of comodules whose assembled coefficient map
`⨁ᵢ Mᵢ* ⊗ Mᵢ → C` is injective, and let `f : C → D` be a linear map and `g` an element of `D`,
with `D` and the dual modules `Mᵢ*` flat. The coefficient function of an element `x` of the direct
sum satisfies `(id ⊗ f)(Δ c) = c ⊗ g` exactly when each component of `x` lies in the image of
`Mᵢ* ⊗ Sᵢ`, where `Sᵢ` is the module of the vectors `m` of `Mᵢ` with `(id ⊗ f)(ρ m) = m ⊗ g`. -/
theorem directSumMatrixCoefficientTensor_mem_semiInvariants_iff [Module.Flat R D]
    [∀ i, Module.Flat R (Module.Dual R (M i))] (f : C →ₗ[R] D) (g : D)
    (hM : Function.Injective (directSumMatrixCoefficientTensor (R := R) (C := C) M))
    {x : ⨁ i, Module.Dual R (M i) ⊗[R] M i} :
    directSumMatrixCoefficientTensor (R := R) (C := C) M x ∈ f.semiInvariants g C ↔
      ∀ i, x i ∈ LinearMap.range
        ((f.semiInvariants g (M i)).subtype.lTensor (Module.Dual R (M i))) := by
  rw [LinearMap.mem_semiInvariants, instSelf_coact, lTensor_comul_directSumMatrixCoefficientTensor,
    ← LinearMap.rTensor_tmul D (directSumMatrixCoefficientTensor (R := R) (C := C) M) g x,
    (Module.Flat.rTensor_preserves_injective_linearMap _ hM).eq_iff, LinearEquiv.symm_apply_eq,
    DirectSum.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [DirectSum.lmap_apply, TensorProduct.directSumLeft_tmul,
    LinearMap.mem_range_lTensor_subtype_semiInvariants_iff, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

variable [Module.Flat R D] [∀ i, Module.Flat R (Module.Dual R (M i))] (f : C →ₗ[R] D) (g : D)
  (hM : Function.Bijective (directSumMatrixCoefficientTensor (R := R) (C := C) M))

/-- The elements of `⨁ᵢ Mᵢ* ⊗ Mᵢ` with semi-invariant coefficient function are the image of
`⨁ᵢ Mᵢ* ⊗ Sᵢ`, for `Sᵢ` the semi-invariant vectors of `Mᵢ`. -/
private theorem range_lmap_lTensor_subtype_semiInvariants :
    LinearMap.range (DirectSum.lmap fun i ↦
        (f.semiInvariants g (M i)).subtype.lTensor (Module.Dual R (M i))) =
      (f.semiInvariants g C).comap (LinearEquiv.ofBijective _ hM).toLinearMap := by
  ext x
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply,
    directSumMatrixCoefficientTensor_mem_semiInvariants_iff M f g hM.injective,
    DirectSum.range_lmap]
  simp

/-- **The decomposition of the semi-invariant functions.** Let `Mᵢ` be a family of comodules
whose assembled coefficient map `⨁ᵢ Mᵢ* ⊗ Mᵢ → C` is bijective, and let `f : C → D` be a linear
map and `g` an element of `D`, with `D` and the dual modules `Mᵢ*` flat. The module of the
elements `c` of `C` with `(id ⊗ f)(Δ c) = c ⊗ g` is the direct sum of the `Mᵢ* ⊗ Sᵢ`, where `Sᵢ`
is the module of the vectors `m` of `Mᵢ` with `(id ⊗ f)(ρ m) = m ⊗ g`. The equivalence sends
`φ ⊗ m` in the summand of `Mᵢ` to the matrix coefficient `(φ ⊗ id) ρ(m)`. -/
def matrixCoefficientSemiInvariantsEquiv :
    (⨁ i, Module.Dual R (M i) ⊗[R] f.semiInvariants g (M i)) ≃ₗ[R] f.semiInvariants g C :=
  (LinearEquiv.ofInjective _ ((DirectSum.lmap_injective _).mpr fun i ↦
      Module.Flat.lTensor_preserves_injective_linearMap _
        (f.semiInvariants g (M i)).injective_subtype)).trans <|
    (LinearEquiv.ofEq _ _ (range_lmap_lTensor_subtype_semiInvariants M f g hM)).trans <|
      LinearEquiv.ofSubmodule' (LinearEquiv.ofBijective _ hM) (f.semiInvariants g C)

/-- The decomposition of the semi-invariant functions is the assembled coefficient map on the
image of `⨁ᵢ Mᵢ* ⊗ Sᵢ` in `⨁ᵢ Mᵢ* ⊗ Mᵢ`. -/
@[simp]
theorem coe_matrixCoefficientSemiInvariantsEquiv_apply
    (x : ⨁ i, Module.Dual R (M i) ⊗[R] f.semiInvariants g (M i)) :
    (matrixCoefficientSemiInvariantsEquiv M f g hM x : C) =
      directSumMatrixCoefficientTensor (R := R) (C := C) M
        (DirectSum.lmap (fun i ↦
          (f.semiInvariants g (M i)).subtype.lTensor (Module.Dual R (M i))) x) := by
  simp [matrixCoefficientSemiInvariantsEquiv]

end CommRing

end TauCeti.Comodule
