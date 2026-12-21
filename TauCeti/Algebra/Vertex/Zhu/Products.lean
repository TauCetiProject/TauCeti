/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Residue
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import TauCeti.Algebra.Vertex.Conformal.Transport
public import Mathlib.Algebra.Module.Submodule.Bilinear
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Zhu's products and the circle span of a vertex operator algebra

Let `V` be a vertex operator algebra with integer grading `V = ⨁_d V_d`. For a homogeneous state
`u ∈ V_d`, an integer shift `n` and a pole order `k`, Zhu's residue product is
`Res_z ((1 + z)^{d + n} Y(u,z) v / z^k)`, extended linearly in `u` along the internal
decomposition. Zhu's products are its cases `n = 0`, `k = 1, 2`:
`u * v = Res_z ((1 + z)^d Y(u,z) v / z) = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₁₎ v` and
`u ∘ v = Res_z ((1 + z)^d Y(u,z) v / z²) = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₂₎ v`.
Weights may be negative: the binomial
series is then infinite, and lower truncation of `Y(u,z) v` makes the sum finite. The span
`O(V)` of all `u ∘ v` is the subspace by which Zhu's algebra `A(V) = V / O(V)` is formed.

We prove the vacuum identities `u * 1 = u`, `1 * v = v`, `u ∘ 1 = (L(-1) + L(0)) u` and
`1 ∘ v = 0`, and the derivative identity `((L(-1) + L(0)) u) * v = u ∘ v`, so that `O(V)` is
also the span `O_D(V)` of the products `((L(-1) + L(0)) u) * v`. For homogeneous states of
nonnegative weight `n` the products are the finite binomial sums over `i ≤ n`. The products and
`O(V)` are natural in grading-preserving morphisms of the underlying vertex algebras, and in
particular compatible with transport along linear equivalences.

## Main definitions

* `TauCeti.VertexOperatorAlgebraAxioms.zhuResidueProduct`: the residue product
  `Res_z ((1 + z)^{d + n} Y(u,z) v / z^k)`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar`: Zhu's product `u * v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuCircle`: Zhu's circle product `u ∘ v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuCircleSpan`: the span `O(V)` of all `u ∘ v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuDerivativeSpan`: the span `O_D(V)` of all
  `((L(-1) + L(0)) u) * v`.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar_L_neg_one_add_L_zero_apply`:
  `((L(-1) + L(0)) u) * v = u ∘ v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuDerivativeSpan_eq_zhuCircleSpan`: `O_D(V) = O(V)`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuCircle_vacuum_right`: `u ∘ 1 = (L(-1) + L(0)) u`, so
  `(L(-1) + L(0)) u ∈ O(V)`.
* `TauCeti.FormalVertexAxioms.Hom.map_zhuResidueProduct`,
  `TauCeti.FormalVertexAxioms.Hom.map_zhuStar`, `TauCeti.FormalVertexAxioms.Hom.map_zhuCircle`,
  `TauCeti.FormalVertexAxioms.Hom.map_zhuCircleSpan_of_surjective` and
  `TauCeti.FormalVertexAxioms.Hom.map_zhuDerivativeSpan_of_surjective`: naturality.
* `TauCeti.VertexOperatorAlgebraAxioms.transport_zhuStar`,
  `TauCeti.VertexOperatorAlgebraAxioms.transport_zhuCircle`,
  `TauCeti.VertexOperatorAlgebraAxioms.transport_zhuCircleSpan` and
  `TauCeti.VertexOperatorAlgebraAxioms.transport_zhuDerivativeSpan`: compatibility with
  transport.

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

/-- Zhu's residue product with shift `n` and pole order `k`: for `u ∈ V_d`, it is
`Res_z ((1 + z)^{d + n} Y(u,z) v / z^k)`, extended linearly in `u` along the grading. -/
def zhuResidueProduct (n : ℤ) (k : ℕ) : V →ₗ[K] V →ₗ[K] V :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.homogeneousExtend A.grading fun d ↦
    zhuResidue (d + n) k ∘ₗ A.field ∘ₗ (A.grading d).subtype

/-- On a homogeneous state `u ∈ V_d`, the residue product is
`∑_{i ∈ ℕ} (d + n choose i) u₍ᵢ₋ₖ₎ v`. -/
theorem zhuResidueProduct_apply_of_mem (n : ℤ) (k : ℕ) {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (v : V) : A.zhuResidueProduct n k u v = zhuResidue (d + n) k (A.field u) v := by
  let _ := A.isInternal_grading.chooseDecomposition
  rw [zhuResidueProduct, DirectSum.homogeneousExtend_of_mem A.grading _ hu, LinearMap.comp_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]

/-- On a homogeneous state `u ∈ V_d` with `d + n = m ≥ 0`, the residue product is the finite
binomial sum `∑_{i ≤ m} (m choose i) u₍ᵢ₋ₖ₎ v`. -/
theorem zhuResidueProduct_apply_of_mem_natCast {n : ℤ} (k : ℕ) {d : ℤ} {m : ℕ} {u : V}
    (hu : u ∈ A.grading d) (hm : d + n = m) (v : V) :
    A.zhuResidueProduct n k u v =
      ∑ i ∈ Finset.range (m + 1), m.choose i • ((A.field u)[[(i : ℤ) - k]]) v := by
  rw [A.zhuResidueProduct_apply_of_mem n k hu, hm, zhuResidue_natCast]

/-- Zhu's product: for `u ∈ V_d`, `u * v = Res_z ((1 + z)^d Y(u,z) v / z)`, extended linearly in
`u` along the grading. -/
def zhuStar : V →ₗ[K] V →ₗ[K] V :=
  A.zhuResidueProduct 0 1

/-- Zhu's circle product: for `u ∈ V_d`, `u ∘ v = Res_z ((1 + z)^d Y(u,z) v / z²)`, extended
linearly in `u` along the grading. -/
def zhuCircle : V →ₗ[K] V →ₗ[K] V :=
  A.zhuResidueProduct 0 2

/-- Zhu's product is the residue product with shift `0` and pole order `1`. -/
theorem zhuStar_eq_zhuResidueProduct : A.zhuStar = A.zhuResidueProduct 0 1 := (rfl)

/-- Zhu's circle product is the residue product with shift `0` and pole order `2`. -/
theorem zhuCircle_eq_zhuResidueProduct : A.zhuCircle = A.zhuResidueProduct 0 2 := (rfl)

/-- On a homogeneous state `u ∈ V_d`, `u * v = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₁₎ v`. -/
theorem zhuStar_apply_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) (v : V) :
    A.zhuStar u v = zhuResidue d 1 (A.field u) v := by
  rw [zhuStar_eq_zhuResidueProduct, A.zhuResidueProduct_apply_of_mem 0 1 hu, add_zero]

/-- On a homogeneous state `u ∈ V_d`, `u ∘ v = ∑_{i ∈ ℕ} (d choose i) u₍ᵢ₋₂₎ v`. -/
theorem zhuCircle_apply_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) (v : V) :
    A.zhuCircle u v = zhuResidue d 2 (A.field u) v := by
  rw [zhuCircle_eq_zhuResidueProduct, A.zhuResidueProduct_apply_of_mem 0 2 hu, add_zero]

/-- For a state `u ∈ V_n` of nonnegative weight, `u * v = ∑_{i ≤ n} (n choose i) u₍ᵢ₋₁₎ v`. -/
theorem zhuStar_apply_of_mem_natCast {n : ℕ} {u : V} (hu : u ∈ A.grading n) (v : V) :
    A.zhuStar u v =
      ∑ i ∈ Finset.range (n + 1), n.choose i • ((A.field u)[[(i : ℤ) - 1]]) v := by
  rw [zhuStar_eq_zhuResidueProduct, A.zhuResidueProduct_apply_of_mem_natCast 1 hu (add_zero _),
    Nat.cast_one]

/-- For a state `u ∈ V_n` of nonnegative weight, `u ∘ v = ∑_{i ≤ n} (n choose i) u₍ᵢ₋₂₎ v`. -/
theorem zhuCircle_apply_of_mem_natCast {n : ℕ} {u : V} (hu : u ∈ A.grading n) (v : V) :
    A.zhuCircle u v =
      ∑ i ∈ Finset.range (n + 1), n.choose i • ((A.field u)[[(i : ℤ) - 2]]) v := by
  rw [zhuCircle_eq_zhuResidueProduct, A.zhuResidueProduct_apply_of_mem_natCast 2 hu (add_zero _),
    Nat.cast_ofNat]

/-! ### The vacuum -/

/-- The vacuum is a right identity for Zhu's product: `u * 1 = u`. -/
@[simp]
theorem zhuStar_vacuum_right (u : V) : A.zhuStar u A.vacuum = u := by
  have h : A.zhuStar.flip A.vacuum = LinearMap.id :=
    Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top fun d u hu ↦ by
      rw [LinearMap.flip_apply, A.zhuStar_apply_of_mem hu,
        FormalVertexAxioms.zhuResidue_one_field_apply_vacuum, LinearMap.id_apply]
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
        FormalVertexAxioms.zhuResidue_two_field_apply_vacuum, LinearMap.add_apply,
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
  rw [LinearMap.add_apply, L_neg_one_eq_translation, A.L_zero_apply hu,
    A.zhuCircle_apply_of_mem hu, ← zhuResidue_derivative]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, Int.cast_smul_eq_zsmul,
    A.zhuStar_apply_of_mem (A.translation_apply_mem_grading hu), A.zhuStar_apply_of_mem hu,
    A.field_translation]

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

/-- `O(V)` is the span of all circle products `u ∘ v`. -/
theorem zhuCircleSpan_eq_span :
    A.zhuCircleSpan = Submodule.span K (Set.range fun p : V × V ↦ A.zhuCircle p.1 p.2) := by
  rw [zhuCircleSpan, Submodule.map₂_eq_span_image2, Submodule.top_coe, ← Set.image_uncurry_prod,
    Set.univ_prod_univ, Set.image_univ, Function.uncurry_def]

/-- Every circle product lies in `O(V)`. -/
@[simp]
theorem zhuCircle_mem_zhuCircleSpan (u v : V) : A.zhuCircle u v ∈ A.zhuCircleSpan :=
  Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top

/-- `O(V)` is the smallest subspace containing every circle product. -/
theorem zhuCircleSpan_le_iff {p : Submodule K V} :
    A.zhuCircleSpan ≤ p ↔ ∀ u v, A.zhuCircle u v ∈ p :=
  ⟨fun h u v ↦ h (A.zhuCircle_mem_zhuCircleSpan u v),
    fun h ↦ Submodule.map₂_le.mpr fun u _ v _ ↦ h u v⟩

/-- `(L(-1) + L(0)) u = u ∘ 1` lies in `O(V)`. -/
theorem L_neg_one_add_L_zero_apply_mem_zhuCircleSpan (u : V) :
    (A.L (-1) + A.L 0) u ∈ A.zhuCircleSpan := by
  rw [← zhuCircle_vacuum_right]
  exact A.zhuCircle_mem_zhuCircleSpan u A.vacuum

/-! ### The derivative span `O_D(V)` -/

/-- The derivative span `O_D(V)`: the span of all products `((L(-1) + L(0)) u) * v`. -/
def zhuDerivativeSpan : Submodule K V :=
  Submodule.map₂ (A.zhuStar ∘ₗ (A.L (-1) + A.L 0)) ⊤ ⊤

/-- Every product `((L(-1) + L(0)) u) * v` lies in `O_D(V)`. -/
theorem zhuStar_L_neg_one_add_L_zero_apply_mem_zhuDerivativeSpan (u v : V) :
    A.zhuStar ((A.L (-1) + A.L 0) u) v ∈ A.zhuDerivativeSpan :=
  Submodule.apply_mem_map₂ (A.zhuStar ∘ₗ (A.L (-1) + A.L 0)) Submodule.mem_top Submodule.mem_top

/-- `O_D(V)` is the smallest subspace containing every product `((L(-1) + L(0)) u) * v`. -/
theorem zhuDerivativeSpan_le_iff {p : Submodule K V} :
    A.zhuDerivativeSpan ≤ p ↔ ∀ u v, A.zhuStar ((A.L (-1) + A.L 0) u) v ∈ p :=
  ⟨fun h u v ↦ h (A.zhuStar_L_neg_one_add_L_zero_apply_mem_zhuDerivativeSpan u v),
    fun h ↦ Submodule.map₂_le.mpr fun u _ v _ ↦ h u v⟩

/-- `O_D(V) = O(V)`: the products `((L(-1) + L(0)) u) * v` span the circle span. -/
theorem zhuDerivativeSpan_eq_zhuCircleSpan : A.zhuDerivativeSpan = A.zhuCircleSpan := by
  rw [zhuDerivativeSpan, zhuStar_comp_L_neg_one_add_L_zero, zhuCircleSpan]

end VertexOperatorAlgebraAxioms

/-! ### Naturality -/

namespace FormalVertexAxioms.Hom

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A : VertexOperatorAlgebraAxioms K V}
  {B : VertexOperatorAlgebraAxioms K W} (f : A.Hom B.toFormalVertexAxioms)

/-- A grading-preserving morphism of vertex algebras intertwines the residue products, as an
equality of bilinear maps. -/
theorem zhuResidueProduct_compr₂ (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (n : ℤ)
    (k : ℕ) :
    (A.zhuResidueProduct n k).compr₂ (f : V →ₗ[K] W) = (B.zhuResidueProduct n k).compl₁₂ f f :=
  Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top
    fun d u hu ↦ LinearMap.ext fun v ↦ by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, coe_toLinearMap,
        A.zhuResidueProduct_apply_of_mem n k hu, B.zhuResidueProduct_apply_of_mem n k (hf d u hu),
        f.map_zhuResidue_field]

/-- A grading-preserving morphism of vertex algebras preserves the residue products. -/
theorem map_zhuResidueProduct (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (n : ℤ)
    (k : ℕ) (u v : V) :
    f (A.zhuResidueProduct n k u v) = B.zhuResidueProduct n k (f u) (f v) :=
  LinearMap.congr_fun (LinearMap.congr_fun (f.zhuResidueProduct_compr₂ hf n k) u) v

/-- A grading-preserving morphism of vertex algebras preserves Zhu's product. -/
theorem map_zhuStar (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (u v : V) :
    f (A.zhuStar u v) = B.zhuStar (f u) (f v) :=
  f.map_zhuResidueProduct hf 0 1 u v

/-- A grading-preserving morphism of vertex algebras preserves Zhu's circle product. -/
theorem map_zhuCircle (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (u v : V) :
    f (A.zhuCircle u v) = B.zhuCircle (f u) (f v) :=
  f.map_zhuResidueProduct hf 0 2 u v

/-- A grading-preserving morphism of vertex algebras intertwines Zhu's products, as an equality
of bilinear maps. -/
theorem zhuStar_compr₂ (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    A.zhuStar.compr₂ (f : V →ₗ[K] W) = B.zhuStar.compl₁₂ f f :=
  f.zhuResidueProduct_compr₂ hf 0 1

/-- A grading-preserving morphism of vertex algebras intertwines the circle products, as an
equality of bilinear maps. -/
theorem zhuCircle_compr₂ (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    A.zhuCircle.compr₂ (f : V →ₗ[K] W) = B.zhuCircle.compl₁₂ f f :=
  f.zhuResidueProduct_compr₂ hf 0 2

/-- A grading-preserving morphism of vertex algebras maps `O(V)` onto the span of the circle
products of its image. -/
private theorem map_zhuCircleSpan_eq (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    A.zhuCircleSpan.map (f : V →ₗ[K] W) =
      Submodule.map₂ B.zhuCircle ((⊤ : Submodule K V).map (f : V →ₗ[K] W))
        ((⊤ : Submodule K V).map (f : V →ₗ[K] W)) := by
  rw [VertexOperatorAlgebraAxioms.zhuCircleSpan, Submodule.map_map₂, f.zhuCircle_compr₂ hf,
    ← Submodule.map₂_map_map]

/-- A grading-preserving morphism of vertex algebras maps `O(V)` into `O(W)`. -/
theorem map_zhuCircleSpan_le (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    A.zhuCircleSpan.map (f : V →ₗ[K] W) ≤ B.zhuCircleSpan := by
  rw [f.map_zhuCircleSpan_eq hf]
  exact Submodule.map₂_le_map₂ le_top le_top

/-- A surjective grading-preserving morphism of vertex algebras maps `O(V)` onto `O(W)`. -/
theorem map_zhuCircleSpan_of_surjective (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d)
    (hs : Function.Surjective f) :
    A.zhuCircleSpan.map (f : V →ₗ[K] W) = B.zhuCircleSpan := by
  rw [f.map_zhuCircleSpan_eq hf, Submodule.map_top, LinearMap.range_eq_top.mpr hs,
    VertexOperatorAlgebraAxioms.zhuCircleSpan]

/-- A grading-preserving morphism of vertex algebras maps `O_D(V)` into `O_D(W)`. -/
theorem map_zhuDerivativeSpan_le (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    A.zhuDerivativeSpan.map (f : V →ₗ[K] W) ≤ B.zhuDerivativeSpan := by
  rw [A.zhuDerivativeSpan_eq_zhuCircleSpan, B.zhuDerivativeSpan_eq_zhuCircleSpan]
  exact f.map_zhuCircleSpan_le hf

/-- A surjective grading-preserving morphism of vertex algebras maps `O_D(V)` onto `O_D(W)`. -/
theorem map_zhuDerivativeSpan_of_surjective (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d)
    (hs : Function.Surjective f) :
    A.zhuDerivativeSpan.map (f : V →ₗ[K] W) = B.zhuDerivativeSpan := by
  rw [A.zhuDerivativeSpan_eq_zhuCircleSpan, B.zhuDerivativeSpan_eq_zhuCircleSpan]
  exact f.map_zhuCircleSpan_of_surjective hf hs

end FormalVertexAxioms.Hom

/-! ### Transport -/

namespace VertexOperatorAlgebraAxioms

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (A : VertexOperatorAlgebraAxioms K V) (e : V ≃ₗ[K] W)

/-- The transport equivalence `A.toFormalVertexAxioms.transportEquiv e`, viewed as a
grading-preserving morphism from `A` to `A.transport e`. -/
private theorem exists_hom_transport :
    ∃ φ : A.Hom (A.transport e).toFormalVertexAxioms, ⇑φ = e ∧
      ∀ d u, u ∈ A.grading d → φ u ∈ (A.transport e).grading d := by
  obtain ⟨φ, hφ⟩ : ∃ φ : A.Hom (A.transport e).toFormalVertexAxioms, ⇑φ = e :=
    transport_toFormalVertexAxioms A e ▸
      ⟨(A.toFormalVertexAxioms.transportEquiv e).toHom, by ext; simp⟩
  refine ⟨φ, hφ, fun d u hu ↦ ?_⟩
  rw [hφ, transport_grading]
  exact Submodule.mem_map_of_mem hu

/-- Transport along `e` carries the residue products of `A` to those of `A.transport e`. -/
@[simp]
theorem transport_zhuResidueProduct (n : ℤ) (k : ℕ) (u v : V) :
    (A.transport e).zhuResidueProduct n k (e u) (e v) = e (A.zhuResidueProduct n k u v) := by
  obtain ⟨φ, hφe, hφ⟩ := A.exists_hom_transport e
  simpa only [hφe] using (φ.map_zhuResidueProduct hφ n k u v).symm

/-- Transport along `e` carries Zhu's product of `A` to that of `A.transport e`. -/
@[simp]
theorem transport_zhuStar (u v : V) :
    (A.transport e).zhuStar (e u) (e v) = e (A.zhuStar u v) :=
  A.transport_zhuResidueProduct e 0 1 u v

/-- Transport along `e` carries Zhu's circle product of `A` to that of `A.transport e`. -/
@[simp]
theorem transport_zhuCircle (u v : V) :
    (A.transport e).zhuCircle (e u) (e v) = e (A.zhuCircle u v) :=
  A.transport_zhuResidueProduct e 0 2 u v

/-- The circle span of the transport is the image of `O(V)`. -/
@[simp]
theorem transport_zhuCircleSpan :
    (A.transport e).zhuCircleSpan = A.zhuCircleSpan.map (e : V →ₗ[K] W) := by
  obtain ⟨φ, hφe, hφ⟩ := A.exists_hom_transport e
  have h : (e : V →ₗ[K] W) = φ := LinearMap.ext fun u ↦ congrFun hφe.symm u
  rw [h, φ.map_zhuCircleSpan_of_surjective hφ (hφe ▸ e.surjective)]

/-- The derivative span of the transport is the image of `O_D(V)`. -/
@[simp]
theorem transport_zhuDerivativeSpan :
    (A.transport e).zhuDerivativeSpan = A.zhuDerivativeSpan.map (e : V →ₗ[K] W) := by
  rw [zhuDerivativeSpan_eq_zhuCircleSpan, zhuDerivativeSpan_eq_zhuCircleSpan,
    transport_zhuCircleSpan]

end VertexOperatorAlgebraAxioms

end TauCeti
