/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Algebra
import TauCeti.Algebra.Vertex.SkewSymmetry
import TauCeti.RingTheory.Binomial.Convolution

/-!
# The commutator formula in Zhu's algebra

Let `V` be a vertex operator algebra and `O(V)` the span of Zhu's circle products. For a
homogeneous state `u ∈ V_d` and any `v`, Zhu's products satisfy
`u * v - v * u ≡ Res_z ((1 + z)^{d - 1} Y(u,z) v) = ∑_{j ∈ ℕ} (d - 1 choose j) u₍ⱼ₎ v`
modulo `O(V)`. Hence the commutator of two classes in Zhu's algebra `A(V) = V / O(V)` is the
class of the residue product `Res_z ((1 + z)^{wt u - 1} Y(u,z) v)`.

The proof follows Zhu and Dong–Li–Mason. The input
`TauCeti.VertexOperatorAlgebraAxioms.ncoeff_field_apply_vacuum_sub_mem_zhuCircleSpan` from
`TauCeti.Algebra.Vertex.Zhu.Products` says that modulo `O(V)` the divided power
`x₍₋ₛ₋₁₎|0⟩ = T^{(s)} x` is congruent to `(-w choose s) x` for a state of weight `w`. Feeding this
into skew symmetry `v₍ₙ₎ u = ∑ₛ (-1)^{n+s+1} T^{(s)} (u₍ₙ₊ₛ₎ v)` expresses `v * u` through the
modes of `u` on `v`, and the Chu–Vandermonde identity collapses the coefficients to
`(d - 1 choose j)`. Weights may be negative; lower truncation keeps every sum finite.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.ncoeff_field_apply_sub_sum_mem_zhuCircleSpan`: skew
  symmetry modulo `O(V)`,
  `v₍ₙ₎ u ≡ ∑_{s < M} (-1)^{n+s+1} (n + s + 1 - d - e choose s) u₍ₙ₊ₛ₎ v`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar_sub_zhuStar_sub_zhuResidueProduct_mem_zhuCircleSpan`:
  `u * v - v * u - Res_z ((1 + z)^{wt u - 1} Y(u,z) v) ∈ O(V)`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mk_mul_mk_sub_mk_mul_mk`: the commutator
  `[u] [v] - [v] [u]` in Zhu's algebra.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.commute_mk_conformalVector`: the class of the
  conformal vector is central in Zhu's algebra.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, §2.1.
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, Lemma 2.1 (iii), the case `n = 0`, and Theorem 2.3 (iii).
-/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- **Skew symmetry modulo `O(V)`.** For `u ∈ V_d`, `v ∈ V_e` and a cutoff `M` with
`u₍ₖ₎ v = 0` for `k ≥ n + M`, the mode `v₍ₙ₎ u` is congruent modulo `O(V)` to
`∑_{s < M} (-1)^{n+s+1} (n + s + 1 - d - e choose s) u₍ₙ₊ₛ₎ v`. -/
theorem ncoeff_field_apply_sub_sum_mem_zhuCircleSpan {d e : ℤ} {u v : V}
    (hu : u ∈ A.grading d) (hv : v ∈ A.grading e) (n : ℤ) (M : ℕ)
    (hM : ∀ k : ℤ, n + M ≤ k → ((A.field u)[[k]]) v = 0) :
    ((A.field v)[[n]]) u - ∑ s ∈ range M, (n + s + 1).negOnePow •
      Ring.choose (n + s + 1 - d - e) s • ((A.field u)[[n + s]]) v ∈ A.zhuCircleSpan := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  have : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  rw [A.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum v u n M hM, ← sum_sub_distrib]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [← smul_sub, Units.smul_def]
  refine zsmul_mem ?_ _
  have hx := (A.hasWeight_field hu).map_mem (n + s) hv
  have h := A.ncoeff_field_apply_vacuum_sub_mem_zhuCircleSpan hx s
  rwa [show -(e + d - (n + s) - 1) = n + s + 1 - d - e by ring] at h

/-- For homogeneous `u ∈ V_d` and any `v`, `v * u` is congruent modulo `O(V)` to
`Res_z ((1 + z)^{d - 1} Y(u,z) v / z)`. -/
private theorem zhuStar_sub_zhuResidue_mem_of_mem {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (v : V) :
    A.zhuStar v u - zhuResidue (d - 1) 1 (A.field u) v ∈ A.zhuCircleSpan := by
  refine A.apply_mem_of_forall_mem_grading
    (A.zhuStar.flip u - zhuResidue (d - 1) 1 (A.field u)) (fun e v hv ↦ ?_) v
  simp only [LinearMap.sub_apply, LinearMap.flip_apply]
  obtain ⟨P, hP⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := (A.field v).exists_forall_ncoeff_apply_eq_zero u
  rw [A.zhuStar_apply_of_mem hv, zhuResidue_eq_sum_range hQ (M := P + Q + 2) (by omega),
    zhuResidue_eq_sum_range hP (M := P + Q + 2) (by omega)]
  -- apply skew symmetry modulo `O(V)` to each `v₍ᵢ₋₁₎ u`, with cutoff `P + Q + 2 - i`
  have hskew := Submodule.sum_mem A.zhuCircleSpan (t := range (P + Q + 2)) fun i _ ↦
    A.zhuCircleSpan.smul_of_tower_mem (Ring.choose e i)
      (A.ncoeff_field_apply_sub_sum_mem_zhuCircleSpan hu hv ((i : ℤ) - 1) (P + Q + 2 - i)
        fun k hk ↦ hP k (by omega))
  simp only [smul_sub, sum_sub_distrib] at hskew
  convert hskew using 2
  simp only [Nat.cast_one, smul_sum]
  -- reindex the double sum by `m = i + s` and contract it with Chu–Vandermonde
  rw [← sum_range_diag_flip (P + Q + 2) fun i s ↦ Ring.choose e i •
    ((((i : ℤ) - 1 + s + 1)).negOnePow • Ring.choose ((i : ℤ) - 1 + s + 1 - d - e) s •
      ((A.field u)[[(i : ℤ) - 1 + s]]) v)]
  refine sum_congr rfl fun m _ ↦ ?_
  have hterm : ∀ k ∈ range (m + 1), Ring.choose e k •
      ((((k : ℤ) - 1 + ↑(m - k) + 1)).negOnePow •
        Ring.choose ((k : ℤ) - 1 + ↑(m - k) + 1 - d - e) (m - k) •
          ((A.field u)[[(k : ℤ) - 1 + ↑(m - k)]]) v) =
      (Ring.choose e k * ((m : ℤ).negOnePow * Ring.choose ((m : ℤ) - d - e) (m - k) : ℤ)) •
        ((A.field u)[[(m : ℤ) - 1]]) v := fun k hk ↦ by
    rw [mem_range] at hk
    rw [show (k : ℤ) - 1 + ↑(m - k) + 1 = m by omega, show (k : ℤ) - 1 + ↑(m - k) = m - 1 by
      omega, Units.smul_def, smul_smul, smul_smul, mul_assoc]
  rw [sum_congr rfl hterm, ← sum_smul, Ring.sum_range_choose_mul_negOnePow_choose]

/-- **Zhu's commutator formula.** For a homogeneous state `u ∈ V_d` and any `v`,
`u * v - v * u ≡ Res_z ((1 + z)^{d - 1} Y(u,z) v) = ∑_{j ∈ ℕ} (d - 1 choose j) u₍ⱼ₎ v`
modulo `O(V)`. -/
theorem zhuStar_sub_zhuStar_sub_zhuResidue_mem_zhuCircleSpan {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (v : V) :
    A.zhuStar u v - A.zhuStar v u - zhuResidue (d - 1) 0 (A.field u) v ∈ A.zhuCircleSpan := by
  have h := A.zhuStar_sub_zhuResidue_mem_of_mem hu v
  -- Pascal's rule splits `u * v` into the residues against `(1 + z)^{d - 1} / z` and
  -- `(1 + z)^{d - 1}`
  have hsplit := zhuResidue_add_one_succ (d - 1) 0 (A.field u) v
  rw [sub_add_cancel, zero_add] at hsplit
  rw [A.zhuStar_apply_of_mem hu, hsplit]
  convert A.zhuCircleSpan.neg_mem h using 1
  abel

/-- **Zhu's commutator formula**, for all states: with the residue product
`Res_z ((1 + z)^{wt u - 1} Y(u,z) v)` extended linearly in `u`,
`u * v - v * u - Res_z ((1 + z)^{wt u - 1} Y(u,z) v) ∈ O(V)`. -/
theorem zhuStar_sub_zhuStar_sub_zhuResidueProduct_mem_zhuCircleSpan (u v : V) :
    A.zhuStar u v - A.zhuStar v u - A.zhuResidueProduct (-1) 0 u v ∈ A.zhuCircleSpan := by
  refine A.apply_mem_of_forall_mem_grading
    (A.zhuStar.flip v - A.zhuStar v - (A.zhuResidueProduct (-1) 0).flip v)
    (fun d u hu ↦ ?_) u
  simpa only [LinearMap.sub_apply, LinearMap.flip_apply, A.zhuResidueProduct_apply_of_mem _ _ hu,
    ← sub_eq_add_neg] using A.zhuStar_sub_zhuStar_sub_zhuResidue_mem_zhuCircleSpan hu v

namespace ZhuAlgebra

/-- **The commutator in Zhu's algebra**: `[u] [v] - [v] [u]` is the class of the residue product
`Res_z ((1 + z)^{wt u - 1} Y(u,z) v)`. -/
theorem mk_mul_mk_sub_mk_mul_mk (u v : V) :
    mk A u * mk A v - mk A v * mk A u = mk A (A.zhuResidueProduct (-1) 0 u v) := by
  rw [← mk_zhuStar, ← mk_zhuStar, ← map_sub, mk_eq_mk_iff]
  exact A.zhuStar_sub_zhuStar_sub_zhuResidueProduct_mem_zhuCircleSpan u v

/-- **The conformal class is central** in Zhu's algebra: the commutator of `[ω]` with `[v]` is
the class of `ω₍₀₎ v + ω₍₁₎ v = (L(-1) + L(0)) v`, which lies in `O(V)`. -/
theorem commute_mk_conformalVector (x : A.ZhuAlgebra) : Commute (mk A A.conformalVector) x := by
  refine induction_on x fun v ↦ sub_eq_zero.mp ?_
  rw [mk_mul_mk_sub_mk_mul_mk, mk_eq_zero_iff,
    A.zhuResidueProduct_apply_of_mem_natCast (n := -1) (m := 1) 0
      A.conformalVector_mem_grading_two (by norm_num)]
  simpa [sum_range_succ, A.L_def, -L_neg_one_eq_translation] using
    A.L_neg_one_add_L_zero_apply_mem_zhuCircleSpan v

end ZhuAlgebra

end TauCeti.VertexOperatorAlgebraAxioms
