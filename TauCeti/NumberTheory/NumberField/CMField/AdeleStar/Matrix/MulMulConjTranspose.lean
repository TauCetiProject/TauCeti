/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices

/-!
# The change of variables `M ↦ t M t*` on adelic matrices

Let `E` be a CM field, with complex conjugation acting on its adeles, and `t` a matrix over `E`.
This file defines the additive map `M ↦ t M t*` on adelic matrices, given by their archimedean and
finite components. It is continuous, preserves the matrices over `E`, and is moved to the other
side of the trace pairing by `tr(T (t M t*)) = tr((t* T t) M)`. For invertible `t` it is surjective.
So it is a change of variables for means over adelic matrices modulo matrices over `E`.

## Main definitions

* `TauCeti.GlobalNumberFields.matrixProdMulMulConjTranspose`: the map `M ↦ t M t*`.

## Main results

* `TauCeti.GlobalNumberFields.matrixProdMulMulConjTranspose_one` and
  `TauCeti.GlobalNumberFields.matrixProdMulMulConjTranspose_mul`: the map for `1` is the identity,
  and the map for `t t'` is the composite of the maps for `t'` and `t`.
* `TauCeti.GlobalNumberFields.continuous_matrixProdMulMulConjTranspose` and
  `TauCeti.GlobalNumberFields.matrixProdMulMulConjTranspose_surjective`: the map is continuous, and
  surjective if `t` is invertible.
* `TauCeti.GlobalNumberFields.principalMatrixProdSubgroup_le_comap_matrixProdMulMulConjTranspose`:
  the map preserves the matrices over `E`.
* `TauCeti.GlobalNumberFields.matrixProdTracePairing_matrixProdMulMulConjTranspose`: the pairing of
  `T` with `t M t*` is the pairing of `t* T t` with `M`.

## Attribution

The change of variables is a step of the proof of `New.Space.Splitting.centreCoeff_rat_mul` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {l m n : Type*} [Fintype n]

/-- For a matrix `t` over `E`, the additive map `M ↦ t M t*` on adelic matrices, given by their
archimedean and finite components. -/
def matrixProdMulMulConjTranspose (t : Matrix m n E) :
    Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E] →+
      Matrix m m (InfiniteAdeleRing E) × Matrix m m 𝔸ᶠ[E] :=
  AddMonoidHom.mk' (fun M ↦ (t.map (algebraMap E _) * M.1 * (t.map (algebraMap E _))ᴴ,
    t.map (algebraMap E _) * M.2 * (t.map (algebraMap E _))ᴴ)) fun M N ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Prod.mk_add_mk]

/-- The components of `t M t*` are `t M_∞ t*` and `t M_f t*`. -/
@[simp]
theorem matrixProdMulMulConjTranspose_apply (t : Matrix m n E)
    (M : Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]) :
    matrixProdMulMulConjTranspose t M =
      (t.map (algebraMap E _) * M.1 * (t.map (algebraMap E _))ᴴ,
        t.map (algebraMap E _) * M.2 * (t.map (algebraMap E _))ᴴ) :=
  (rfl)

/-- For the identity matrix the map is the identity. -/
@[simp]
theorem matrixProdMulMulConjTranspose_one [DecidableEq n] :
    matrixProdMulMulConjTranspose (1 : Matrix n n E) = .id _ := by
  ext1 M
  simp [Matrix.map_one _ (map_zero _) (map_one _)]

/-- The map for a product: `(t t') M (t t')* = t (t' M t'*) t*`. -/
theorem matrixProdMulMulConjTranspose_mul [Fintype m] (t : Matrix l m E) (t' : Matrix m n E)
    (M : Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]) :
    matrixProdMulMulConjTranspose (t * t') M =
      matrixProdMulMulConjTranspose t (matrixProdMulMulConjTranspose t' M) := by
  simp only [matrixProdMulMulConjTranspose_apply, Matrix.map_mul, conjTranspose_mul,
    Matrix.mul_assoc]

/-- The map `M ↦ t M t*` on adelic matrices is continuous. -/
@[fun_prop]
theorem continuous_matrixProdMulMulConjTranspose (t : Matrix m n E) :
    Continuous (matrixProdMulMulConjTranspose t) := by
  simp only [funext (matrixProdMulMulConjTranspose_apply t)]
  fun_prop

/-- For invertible `t` the map `M ↦ t M t*` on adelic matrices is surjective. -/
theorem matrixProdMulMulConjTranspose_surjective [DecidableEq n] (t : GL n E) :
    Function.Surjective (matrixProdMulMulConjTranspose (t : Matrix n n E)) := fun M ↦
  ⟨matrixProdMulMulConjTranspose ((t⁻¹ : GL n E) : Matrix n n E) M, by
    rw [← matrixProdMulMulConjTranspose_mul, Units.mul_inv, matrixProdMulMulConjTranspose_one,
      AddMonoidHom.id_apply]⟩

/-- The map `M ↦ t M t*` sends matrices over `E` to matrices over `E`. -/
theorem principalMatrixProdSubgroup_le_comap_matrixProdMulMulConjTranspose (t : Matrix m n E) :
    principalMatrixProdSubgroup E n n ≤
      (principalMatrixProdSubgroup E m m).comap (matrixProdMulMulConjTranspose t) := fun M hM ↦ by
  obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hM
  refine (mem_principalMatrixProdSubgroup E).mpr ⟨t * q * tᴴ, ?_⟩
  simp only [matrixProdMulMulConjTranspose_apply, Matrix.map_mul,
    conjTranspose_map _ fun x ↦ algebraMap_star_comm x]

/-- The trace pairing of `T` with `t M t*` is that of `t* T t` with `M`. -/
theorem matrixProdTracePairing_matrixProdMulMulConjTranspose [Fintype m] (t : Matrix m n E)
    (T : Matrix m m E) (M : Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]) :
    matrixProdTracePairing T (matrixProdMulMulConjTranspose t M) =
      matrixProdTracePairing (tᴴ * T * t) M := by
  simp only [matrixProdTracePairing_apply, matrixProdMulMulConjTranspose_apply, Matrix.map_mul,
    conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [← Matrix.mul_assoc, trace_mul_comm] <;>
    simp only [Matrix.mul_assoc]

end TauCeti.GlobalNumberFields
