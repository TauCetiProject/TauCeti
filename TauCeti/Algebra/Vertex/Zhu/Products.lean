/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Residue
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import Mathlib.Algebra.Module.Submodule.Bilinear
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Zhu's products and the circle span of a vertex operator algebra

Let `V` be a vertex operator algebra with integer grading `V = ⨁_d V_d`. For a homogeneous state
`u ∈ V_d`, Zhu's products are the residues
`u * v = Res_z ((1 + z)^d Y(u,z) v / z) = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₁₎ v` and
`u ∘ v = Res_z ((1 + z)^d Y(u,z) v / z²) = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₂₎ v`,
extended linearly in `u` along the internal decomposition. Weights may be negative: the binomial
series is then infinite, and lower truncation of `Y(u,z) v` makes the sum finite. The span
`O(V)` of all `u ∘ v` is the subspace by which Zhu's algebra `A(V) = V / O(V)` is formed.

We prove the vacuum identities `u * 1 = u`, `1 * v = v`, `u ∘ 1 = (L(-1) + L(0)) u` and
`1 ∘ v = 0`, and the derivative identity `((L(-1) + L(0)) u) * v = u ∘ v`, so that `O(V)` is
also the span of the products `((L(-1) + L(0)) u) * v`. For homogeneous states of nonnegative
weight `n` the products are the finite binomial sums over `i ≤ n`. Both products and `O(V)` are
natural in grading-preserving morphisms of the underlying vertex algebras.

## Main definitions

* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar`: Zhu's product `u * v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuCircle`: Zhu's circle product `u ∘ v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuCircleSpan`: the span `O(V)` of all `u ∘ v`.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar_L_neg_one_add_L_zero_apply`:
  `((L(-1) + L(0)) u) * v = u ∘ v`.
* `TauCeti.VertexOperatorAlgebraAxioms.map₂_zhuStar_comp_L_neg_one_add_L_zero`: `O(V)` is the
  span of the products `((L(-1) + L(0)) u) * v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuCircle_vacuum_right`: `u ∘ 1 = (L(-1) + L(0)) u`, so
  `(L(-1) + L(0)) u ∈ O(V)`.
* `TauCeti.FormalVertexAxioms.Hom.map_zhuStar`, `TauCeti.FormalVertexAxioms.Hom.map_zhuCircle`
  and `TauCeti.FormalVertexAxioms.Hom.map_zhuCircleSpan_of_surjective`: naturality.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, §2.1 (Definition 2.1.1 and Lemma 2.1.2).
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), 67–96, §2.
-/

public section

noncomputable section

open scoped VertexOperator
open VertexOperator

namespace TauCeti

namespace VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- Zhu's product: for `u ∈ V_d`, `u * v = Res_z ((1 + z)^d Y(u,z) v / z)`, extended linearly in
`u` along the grading. -/
def zhuStar : V →ₗ[K] V →ₗ[K] V :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.homogeneousExtend A.grading fun d ↦
    zhuResidue d 1 ∘ₗ A.field ∘ₗ (A.grading d).subtype

/-- Zhu's circle product: for `u ∈ V_d`, `u ∘ v = Res_z ((1 + z)^d Y(u,z) v / z²)`, extended
linearly in `u` along the grading. -/
def zhuCircle : V →ₗ[K] V →ₗ[K] V :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.homogeneousExtend A.grading fun d ↦
    zhuResidue d 2 ∘ₗ A.field ∘ₗ (A.grading d).subtype

/-- On a homogeneous state `u ∈ V_d`, `u * v = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₁₎ v`. -/
theorem zhuStar_apply_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) (v : V) :
    A.zhuStar u v = zhuResidue d 1 (A.field u) v := by
  let _ := A.isInternal_grading.chooseDecomposition
  rw [zhuStar, DirectSum.homogeneousExtend_of_mem A.grading _ hu]
  rfl

/-- On a homogeneous state `u ∈ V_d`, `u ∘ v = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₂₎ v`. -/
theorem zhuCircle_apply_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) (v : V) :
    A.zhuCircle u v = zhuResidue d 2 (A.field u) v := by
  let _ := A.isInternal_grading.chooseDecomposition
  rw [zhuCircle, DirectSum.homogeneousExtend_of_mem A.grading _ hu]
  rfl

/-- For a state `u ∈ V_n` of nonnegative weight, `u * v = ∑_{i ≤ n} (n choose i) u₍ᵢ₋₁₎ v`. -/
theorem zhuStar_apply_of_mem_natCast {n : ℕ} {u : V} (hu : u ∈ A.grading n) (v : V) :
    A.zhuStar u v =
      ∑ i ∈ Finset.range (n + 1), n.choose i • ((A.field u)[[(i : ℤ) - 1]]) v := by
  rw [A.zhuStar_apply_of_mem hu, zhuResidue_natCast, Nat.cast_one]

/-- For a state `u ∈ V_n` of nonnegative weight, `u ∘ v = ∑_{i ≤ n} (n choose i) u₍ᵢ₋₂₎ v`. -/
theorem zhuCircle_apply_of_mem_natCast {n : ℕ} {u : V} (hu : u ∈ A.grading n) (v : V) :
    A.zhuCircle u v =
      ∑ i ∈ Finset.range (n + 1), n.choose i • ((A.field u)[[(i : ℤ) - 2]]) v := by
  rw [A.zhuCircle_apply_of_mem hu, zhuResidue_natCast, Nat.cast_ofNat]

/-! ### The vacuum -/

/-- The vacuum is a right identity for Zhu's product: `u * 1 = u`. -/
@[simp]
theorem zhuStar_vacuum_right (u : V) : A.zhuStar u A.vacuum = u := by
  have h : A.zhuStar.flip A.vacuum = LinearMap.id :=
    Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top fun d u hu ↦ by
      rw [LinearMap.flip_apply, A.zhuStar_apply_of_mem hu,
        FormalVertexAxioms.zhuResidue_field_apply_vacuum_one, LinearMap.id_apply]
  exact LinearMap.congr_fun h u

/-- The vacuum is a left identity for Zhu's product: `1 * v = v`. -/
@[simp]
theorem zhuStar_vacuum_left (v : V) : A.zhuStar A.vacuum v = v := by
  rw [A.zhuStar_apply_of_mem A.vacuum_mem_grading_zero, A.field_vacuum]
  simpa using zhuResidue_idField_succ (R := K) (0 : ℤ) 0 v

/-- The circle product with the vacuum on the right: `u ∘ 1 = (L(-1) + L(0)) u`. -/
@[simp]
theorem zhuCircle_vacuum_right (u : V) :
    A.zhuCircle u A.vacuum = (A.L (-1) + A.L 0) u := by
  have h : A.zhuCircle.flip A.vacuum = A.L (-1) + A.L 0 :=
    Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top fun d u hu ↦ by
      rw [LinearMap.flip_apply, A.zhuCircle_apply_of_mem hu,
        FormalVertexAxioms.zhuResidue_field_apply_vacuum_two, LinearMap.add_apply,
        L_neg_one_eq_translation, A.L_zero_apply hu, Int.cast_smul_eq_zsmul]
  exact LinearMap.congr_fun h u

/-- The circle product with the vacuum on the left vanishes: `1 ∘ v = 0`. -/
@[simp]
theorem zhuCircle_vacuum_left (v : V) : A.zhuCircle A.vacuum v = 0 := by
  rw [A.zhuCircle_apply_of_mem A.vacuum_mem_grading_zero, A.field_vacuum]
  simpa [Ring.choose_zero_succ] using zhuResidue_idField_succ (R := K) (0 : ℤ) 1 v

/-! ### The derivative identity -/

/-- Zhu's derivative identity on a homogeneous state `u ∈ V_d`. -/
private theorem zhuStar_L_neg_one_add_L_zero_apply_of_mem {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (v : V) :
    A.zhuStar ((A.L (-1) + A.L 0) u) v = A.zhuCircle u v := by
  rw [LinearMap.add_apply, L_neg_one_eq_translation, A.L_zero_apply hu, map_add,
    LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    A.zhuStar_apply_of_mem (A.translation_apply_mem_grading hu), A.zhuStar_apply_of_mem hu,
    A.field_translation, Int.cast_smul_eq_zsmul, zhuResidue_derivative,
    A.zhuCircle_apply_of_mem hu]

/-- Zhu's derivative identity as an equality of bilinear maps:
`((L(-1) + L(0)) u) * v = u ∘ v`. -/
theorem zhuStar_comp_L_neg_one_add_L_zero : A.zhuStar ∘ₗ (A.L (-1) + A.L 0) = A.zhuCircle :=
  Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top fun _ _ hu ↦
    LinearMap.ext fun v ↦ A.zhuStar_L_neg_one_add_L_zero_apply_of_mem hu v

/-- Zhu's derivative identity: `((L(-1) + L(0)) u) * v = u ∘ v` for all states `u` and `v`. -/
theorem zhuStar_L_neg_one_add_L_zero_apply (u v : V) :
    A.zhuStar ((A.L (-1) + A.L 0) u) v = A.zhuCircle u v :=
  LinearMap.congr_fun (LinearMap.congr_fun A.zhuStar_comp_L_neg_one_add_L_zero u) v

/-! ### The circle span `O(V)` -/

/-- The circle span `O(V)`: the span of all circle products `u ∘ v`. Zhu's algebra is the
quotient `A(V) = V / O(V)`. -/
def zhuCircleSpan : Submodule K V :=
  Submodule.map₂ A.zhuCircle ⊤ ⊤

/-- Every circle product lies in `O(V)`. -/
@[simp]
theorem zhuCircle_mem_zhuCircleSpan (u v : V) : A.zhuCircle u v ∈ A.zhuCircleSpan :=
  Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top

/-- `O(V)` is the smallest subspace containing every circle product. -/
theorem zhuCircleSpan_le_iff {p : Submodule K V} :
    A.zhuCircleSpan ≤ p ↔ ∀ u v, A.zhuCircle u v ∈ p :=
  ⟨fun h u v ↦ h (A.zhuCircle_mem_zhuCircleSpan u v),
    fun h ↦ Submodule.map₂_le.mpr fun u _ v _ ↦ h u v⟩

/-- `O(V)` is the span of the products `((L(-1) + L(0)) u) * v`. -/
theorem map₂_zhuStar_comp_L_neg_one_add_L_zero :
    Submodule.map₂ (A.zhuStar ∘ₗ (A.L (-1) + A.L 0)) ⊤ ⊤ = A.zhuCircleSpan := by
  rw [zhuStar_comp_L_neg_one_add_L_zero, zhuCircleSpan]

/-- `(L(-1) + L(0)) u = u ∘ 1` lies in `O(V)`. -/
theorem L_neg_one_add_L_zero_apply_mem_zhuCircleSpan (u : V) :
    (A.L (-1) + A.L 0) u ∈ A.zhuCircleSpan := by
  rw [← zhuCircle_vacuum_right]
  exact A.zhuCircle_mem_zhuCircleSpan u A.vacuum

end VertexOperatorAlgebraAxioms

/-! ### Naturality -/

namespace FormalVertexAxioms.Hom

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A : VertexOperatorAlgebraAxioms K V}
  {B : VertexOperatorAlgebraAxioms K W} (f : A.Hom B.toFormalVertexAxioms)

/-- A grading-preserving morphism of vertex algebras preserves Zhu's product. -/
theorem map_zhuStar (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (u v : V) :
    f (A.zhuStar u v) = B.zhuStar (f u) (f v) := by
  suffices h : A.zhuStar.compr₂ (f : V →ₗ[K] W) = B.zhuStar.compl₁₂ f f from
    LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top
    fun d u hu ↦ LinearMap.ext fun v ↦ ?_
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, coe_toLinearMap, A.zhuStar_apply_of_mem hu,
    B.zhuStar_apply_of_mem (hf d u hu), f.map_zhuResidue_field]

/-- A grading-preserving morphism of vertex algebras preserves Zhu's circle product. -/
theorem map_zhuCircle (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (u v : V) :
    f (A.zhuCircle u v) = B.zhuCircle (f u) (f v) := by
  suffices h : A.zhuCircle.compr₂ (f : V →ₗ[K] W) = B.zhuCircle.compl₁₂ f f from
    LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top
    fun d u hu ↦ LinearMap.ext fun v ↦ ?_
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, coe_toLinearMap, A.zhuCircle_apply_of_mem hu,
    B.zhuCircle_apply_of_mem (hf d u hu), f.map_zhuResidue_field]

/-- A grading-preserving morphism of vertex algebras maps `O(V)` into `O(W)`. -/
theorem map_zhuCircleSpan_le (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    A.zhuCircleSpan.map (f : V →ₗ[K] W) ≤ B.zhuCircleSpan := by
  rw [Submodule.map_le_iff_le_comap, VertexOperatorAlgebraAxioms.zhuCircleSpan_le_iff]
  intro u v
  rw [Submodule.mem_comap, coe_toLinearMap, f.map_zhuCircle hf]
  exact B.zhuCircle_mem_zhuCircleSpan _ _

/-- A surjective grading-preserving morphism of vertex algebras maps `O(V)` onto `O(W)`. -/
theorem map_zhuCircleSpan_of_surjective (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d)
    (hs : Function.Surjective f) :
    A.zhuCircleSpan.map (f : V →ₗ[K] W) = B.zhuCircleSpan := by
  refine le_antisymm (f.map_zhuCircleSpan_le hf) ?_
  rw [VertexOperatorAlgebraAxioms.zhuCircleSpan_le_iff]
  intro u v
  obtain ⟨u, rfl⟩ := hs u
  obtain ⟨v, rfl⟩ := hs v
  rw [← f.map_zhuCircle hf]
  exact Submodule.mem_map_of_mem (A.zhuCircle_mem_zhuCircleSpan u v)

end FormalVertexAxioms.Hom

end TauCeti
