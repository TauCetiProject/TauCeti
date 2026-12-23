/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Lagrangian
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Rank

/-!
# The unipotent radical and characteristic polynomials

Let `J` be an invertible Hermitian matrix over a field `K` with involution, `A` a matrix whose
columns span the subspace `W`, and `u` an element of the unipotent radical `unipotentRadical J A`
(`Matrix.unipotentRadical`): `u` is unitary for `J`, fixes the columns of `A` and does not change
the form `⟨w, v⟩ = w* J v` on `W^⊥ = {v | A* J v = 0}`. Then `u` fixes `W` pointwise, `u - 1` maps
every vector into `W^⊥` and `W^⊥` into `W`, so `u` acts trivially on the graded pieces of the flag
`W ⊆ W^⊥ ⊆ K^n`. For a unitary `g` keeping `W` (hence `W^⊥`), `u g` and `g` therefore have the same
characteristic polynomial (`LinearMap.charpoly_comp_eq_charpoly`).

## Main results

* `Matrix.mulVec_mem_orthogonal_of_mem_unitaryGroupOf_of_mapsTo`: a unitary matrix keeping a
  subspace keeps its orthogonal.
* `Matrix.mulVec_mem_span_range_col_iff_of_mem_unipotentRadical`: `u v ∈ W` exactly when `v ∈ W`.
* `Matrix.charpoly_mul_eq_of_mem_unipotentRadical`: `charpoly (u g) = charpoly g` for `g` unitary
  keeping `W`.

## Attribution

Adapted from `New.orthogonal_mul` and `New.charpoly_radical_mul` in
`src/Lib/Adelic/TraceFormula/IsotropicStabiliser.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the radical is the group of real
dilations of a cusp frame.
-/

public section

open Submodule

namespace Matrix

variable {K n p : Type*} [Field K] [StarRing K] [Fintype n] [DecidableEq n]

/-- **A unitary matrix keeping a subspace keeps its orthogonal.** If `g` is unitary for `J` and
keeps the subspace `W`, it keeps the vectors `v` with `a* J v = 0` for all `a ∈ W`. -/
theorem mulVec_mem_orthogonal_of_mem_unitaryGroupOf_of_mapsTo {J : Matrix n n K} {g : GL n K}
    (hg : g ∈ unitaryGroupOf J) {W : Submodule K (n → K)}
    (hgW : ∀ a ∈ W, (g : Matrix n n K) *ᵥ a ∈ W) {v : n → K}
    (hv : ∀ a ∈ W, star a ⬝ᵥ J *ᵥ v = 0) (a : n → K) (ha : a ∈ W) :
    star a ⬝ᵥ J *ᵥ ((g : Matrix n n K) *ᵥ v) = 0 := by
  -- `g` is injective on `W`, hence onto `W`.
  have hgW' (b : n → K) (hb : b ∈ W) : (g : Matrix n n K).mulVecLin b ∈ W := by
    rw [mulVecLin_apply]
    exact hgW b hb
  set f : W →ₗ[K] W := (g : Matrix n n K).mulVecLin.restrict hgW' with hf_def
  have hf (b : W) : (f b : n → K) = (g : Matrix n n K) *ᵥ b := by
    rw [hf_def, LinearMap.coe_restrict_apply, mulVecLin_apply]
  have hinj : Function.Injective f := fun b c hbc ↦ Subtype.ext <|
    mulVec_injective_iff_isUnit.2 g.isUnit (by rw [← hf, ← hf, hbc])
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨a, ha⟩
  -- `a = f b` as vectors.
  rw [← show (f b : n → K) = a from congrArg Subtype.val hb, hf,
    mem_unitaryGroupOf_iff_forall_dotProduct.1 hg]
  exact hv b b.property

variable {J : Matrix n n K} {A : Matrix n p K} {u : GL n K}

/-- An element `u` of the unipotent radical of `A` fixes the span of the columns of `A`
pointwise. -/
theorem mulVec_eq_of_mem_unipotentRadical [Finite p] (hu : u ∈ unipotentRadical J A) {v : n → K}
    (hv : v ∈ span K (Set.range A.col)) : (u : Matrix n n K) *ᵥ v = v := by
  have := Fintype.ofFinite p
  rw [← range_mulVecLin] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [mulVecLin_apply, mulVec_mulVec, (mem_unipotentRadical_iff.1 hu).2.1]

/-- An element `u` of the unipotent radical of `A` maps `v` into the span of the columns of `A`
exactly when `v` lies in it. -/
theorem mulVec_mem_span_range_col_iff_of_mem_unipotentRadical [Finite p]
    (hu : u ∈ unipotentRadical J A) {v : n → K} :
    (u : Matrix n n K) *ᵥ v ∈ span K (Set.range A.col) ↔ v ∈ span K (Set.range A.col) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [mulVec_eq_of_mem_unipotentRadical hu h]⟩
  -- `u (u v) = u v`, so `u v = v`.
  rwa [mulVec_injective_iff_isUnit.2 u.isUnit (mulVec_eq_of_mem_unipotentRadical hu h)] at h

omit [DecidableEq n] in
/-- The form `w* J v` of a Hermitian matrix is reflexive. -/
private theorem isRefl_toLinearMap₂'Aux_star (hJ : J.IsHermitian) :
    (toLinearMap₂'Aux (S₁ := K) (starRingEnd K) (RingHom.id K) J).IsRefl := fun x y h ↦ by
  rw [toLinearMap₂'Aux_star_apply] at h ⊢
  rw [← hJ.star_dotProduct_mulVec_comm x y, h, star_zero]

/-- The form `w* J v` of an invertible matrix is left-separating. -/
private theorem separatingLeft_toLinearMap₂'Aux_star (hJ : IsUnit J.det) :
    (toLinearMap₂'Aux (S₁ := K) (starRingEnd K) (RingHom.id K) J).SeparatingLeft := fun x hx ↦ by
  have h : star x = 0 := (Nondegenerate.of_det_ne_zero hJ.ne_zero).eq_zero_of_ortho fun w ↦ by
    simpa only [toLinearMap₂'Aux_star_apply] using hx w
  simpa using h

/-- **The unipotent radical does not change characteristic polynomials.** Let `J` be an
invertible Hermitian matrix, `u` an element of the unipotent radical of `A` and `g` a unitary
matrix keeping the span `W` of the columns of `A`. Then `u g` and `g` have the same characteristic
polynomial: `u - 1` maps every vector into `W^⊥` and `W^⊥` into `W`, and `u` fixes `W`. -/
theorem charpoly_mul_eq_of_mem_unipotentRadical [Finite p] (hJ : J.IsHermitian)
    (hJdet : IsUnit J.det) (hu : u ∈ unipotentRadical J A) {g : GL n K} (hg : g ∈ unitaryGroupOf J)
    (hgA : ∀ v ∈ span K (Set.range A.col), (g : Matrix n n K) *ᵥ v ∈ span K (Set.range A.col)) :
    ((u : Matrix n n K) * g).charpoly = (g : Matrix n n K).charpoly := by
  have := Fintype.ofFinite p
  set B := toLinearMap₂'Aux (S₁ := K) (starRingEnd K) (RingHom.id K) J
  set W := span K (Set.range A.col)
  have hW' : W.orthogonalBilin B = LinearMap.ker (Aᴴ * J).mulVecLin := by
    rw [← orthogonalBilin_range_mulVecLin, range_mulVecLin]
  have hmem {v : n → K} : v ∈ W.orthogonalBilin B ↔ ∀ a ∈ W, star a ⬝ᵥ J *ᵥ v = 0 := by
    simp only [Submodule.mem_orthogonalBilin, B, toLinearMap₂'Aux_star_apply]
  have hunit := mem_unitaryGroupOf_iff_forall_dotProduct.1 (unipotentRadical_le_unitaryGroupOf hu)
  -- `u - 1` maps every vector into `W^⊥` and `W^⊥` into `W`.
  have hu₁ (v : n → K) : (u : Matrix n n K) *ᵥ v - v ∈ W.orthogonalBilin B := hmem.2 fun a ha ↦ by
    rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
    calc star a ⬝ᵥ J *ᵥ ((u : Matrix n n K) *ᵥ v)
        = star ((u : Matrix n n K) *ᵥ a) ⬝ᵥ J *ᵥ ((u : Matrix n n K) *ᵥ v) := by
          rw [mulVec_eq_of_mem_unipotentRadical hu ha]
      _ = star a ⬝ᵥ J *ᵥ v := hunit a v
  have hker {v : n → K} (hv : v ∈ W.orthogonalBilin B) : (Aᴴ * J) *ᵥ v = 0 := by
    rwa [hW', LinearMap.mem_ker, mulVecLin_apply] at hv
  have hWW : (W.orthogonalBilin B).orthogonalBilin B = W :=
    W.orthogonalBilin_orthogonalBilin_eq (σ := starRingAut) (isRefl_toLinearMap₂'Aux_star hJ)
      (separatingLeft_toLinearMap₂'Aux_star hJdet)
  have hu₂ (v : n → K) (hv : v ∈ W.orthogonalBilin B) : (u : Matrix n n K) *ᵥ v - v ∈ W := by
    rw [← hWW, Submodule.mem_orthogonalBilin]
    intro w hw
    rw [toLinearMap₂'Aux_star_apply, mulVec_sub, dotProduct_sub, sub_eq_zero]
    exact (mem_unipotentRadical_iff.1 hu).2.2 v w (hker hv) (hker hw)
  rw [charpoly_mul_comm, ← charpoly_mulVecLin, ← charpoly_mulVecLin (g : Matrix n n K),
    mulVecLin_mul]
  exact LinearMap.charpoly_comp_eq_charpoly (W := W) (W' := W.orthogonalBilin B) hgA
    (fun v hv ↦ hmem.2 (mulVec_mem_orthogonal_of_mem_unitaryGroupOf_of_mapsTo hg hgA (hmem.1 hv)))
    hu₁ hu₂ fun v hv ↦ mulVec_eq_of_mem_unipotentRadical hu hv

end Matrix
