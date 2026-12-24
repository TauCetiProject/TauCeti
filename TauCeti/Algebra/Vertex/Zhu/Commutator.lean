/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Algebra
import TauCeti.Algebra.Vertex.SkewSymmetry

/-!
# The commutator formula in Zhu's algebra

Let `V` be a vertex operator algebra and `O(V)` the span of Zhu's circle products. For a
homogeneous state `u ∈ V_d` and any `v`, Zhu's products satisfy
`u * v - v * u ≡ Res_z ((1 + z)^{d - 1} Y(u,z) v) = ∑_{j ∈ ℕ} (d - 1 choose j) u₍ⱼ₎ v`
modulo `O(V)`. Hence the commutator of two classes in Zhu's algebra `A(V) = V / O(V)` is the
class of the residue product `Res_z ((1 + z)^{wt u - 1} Y(u,z) v)`.

The proof follows Zhu and Dong–Li–Mason. Modulo `O(V)` the translation operator acts on a state
of weight `w` as `-w`, since `(L(-1) + L(0)) x ∈ O(V)`; so the divided power
`x₍₋ₛ₋₁₎|0⟩ = T^{(s)} x` is congruent to `(-w choose s) x`. Feeding this into skew symmetry
`v₍ₙ₎ u = ∑ₛ (-1)^{n+s+1} T^{(s)} (u₍ₙ₊ₛ₎ v)` expresses `v * u` through the modes of `u` on `v`,
and the Chu–Vandermonde identity collapses the coefficients to `(d - 1 choose j)`. Weights may
be negative; lower truncation keeps every sum finite.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.ncoeff_field_apply_vacuum_sub_mem_zhuCircleSpan`:
  `x₍₋ₛ₋₁₎|0⟩ - (-w choose s) x ∈ O(V)` for `x ∈ V_w`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar_sub_zhuStar_sub_zhuResidueProduct_mem_zhuCircleSpan`:
  `u * v - v * u - Res_z ((1 + z)^{wt u - 1} Y(u,z) v) ∈ O(V)`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mk_mul_mk_sub_mk_mul_mk`: the commutator
  `[u] [v] - [v] [u]` in Zhu's algebra.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.commute_mk_conformalVector`: the class of the
  conformal vector is central in Zhu's algebra.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, Lemma 2.1.3.
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, Lemma 2.2 (iii), the case `n = 0`.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- **Divided powers of translation modulo `O(V)`.** For `x ∈ V_w`, the creation mode
`x₍₋ₛ₋₁₎|0⟩ = T^{(s)} x` is congruent to `(-w choose s) x` modulo `O(V)`. -/
theorem ncoeff_field_apply_vacuum_sub_mem_zhuCircleSpan {w : ℤ} {x : V} (hx : x ∈ A.grading w)
    (s : ℕ) :
    ((A.field x)[[-(s : ℤ) - 1]]) A.vacuum - Ring.choose (-w) s • x ∈ A.zhuCircleSpan := by
  induction s with
  | zero => simp
  | succ s ih =>
    -- `y = x₍₋ₛ₋₁₎|0⟩` has weight `w + s`, and `T y = (s + 1) x₍₋ₛ₋₂₎|0⟩`
    have hy : ((A.field x)[[-(s : ℤ) - 1]]) A.vacuum ∈ A.grading (w + s) := by
      have h := (A.hasWeight_field hx).map_mem (-(s : ℤ) - 1) A.vacuum_mem_grading_zero
      rwa [show (0 : ℤ) + w - (-(s : ℤ) - 1) - 1 = w + s by ring] at h
    have hT := A.L_neg_one_add_L_zero_apply_mem_zhuCircleSpan
      (((A.field x)[[-(s : ℤ) - 1]]) A.vacuum)
    rw [LinearMap.add_apply, A.L_neg_one_eq_translation, A.L_zero_apply hy,
      A.translation_ncoeff_apply_vacuum, show -(s : ℤ) - 1 - 1 = -((s + 1 : ℕ) : ℤ) - 1 by
        push_cast; ring] at hT
    have hc : ((s : K) + 1) * ((Ring.choose (-w) (s + 1) : ℤ) : K) =
        (-(w : K) - s) * ((Ring.choose (-w) s : ℤ) : K) := by
      have h := Ring.choose_smul_choose (-w) (n := s + 1) (k := s) (by omega)
      rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] at h
      have h' : ((s : ℤ) + 1) * Ring.choose (-w) (s + 1) = (-w - s) * Ring.choose (-w) s := by
        push_cast at h
        linear_combination h
      exact_mod_cast h'
    have hmem : ((s : K) + 1) • (((A.field x)[[-((s + 1 : ℕ) : ℤ) - 1]]) A.vacuum -
        Ring.choose (-w) (s + 1) • x) ∈ A.zhuCircleSpan := by
      have h := A.zhuCircleSpan.sub_mem hT (A.zhuCircleSpan.smul_mem ((w + s : ℤ) : K) ih)
      convert h using 1
      simp only [← Int.cast_smul_eq_zsmul K]
      linear_combination (norm := module) (-hc) • x
    have h := A.zhuCircleSpan.smul_mem ((s : K) + 1)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero s), one_smul] at h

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

/-- The Chu–Vandermonde step: the coefficients produced by skew symmetry in `v * u` sum to
`(d - 1 choose m)`. -/
private theorem sum_range_choose_mul_negOnePow_choose (d e : ℤ) (m : ℕ) :
    ∑ k ∈ range (m + 1), Ring.choose e k * ((m : ℤ).negOnePow *
      Ring.choose ((m : ℤ) - d - e) (m - k) : ℤ) = Ring.choose (d - 1) m := by
  have hv := Ring.add_choose_eq (r := e) (s := (m : ℤ) - d - e) m (Commute.all _ _)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Ring.choose e i *
    Ring.choose ((m : ℤ) - d - e) j) m] at hv
  have hneg := Ring.choose_neg (d - m) m
  rw [show -(d - m) = e + ((m : ℤ) - d - e) by ring,
    show d - m + m - 1 = d - 1 by ring] at hneg
  rw [Nat.succ_eq_add_one] at hv
  calc ∑ k ∈ range (m + 1), Ring.choose e k * ((m : ℤ).negOnePow *
        Ring.choose ((m : ℤ) - d - e) (m - k) : ℤ)
      = ((m : ℤ).negOnePow : ℤ) * ∑ k ∈ range (m + 1),
          Ring.choose e k * Ring.choose ((m : ℤ) - d - e) (m - k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by ring
    _ = Ring.choose (d - 1) m := by
        rw [← hv, hneg, Units.smul_def, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
          ← Int.negOnePow_add, Int.negOnePow_even _ ⟨m, rfl⟩, Units.val_one, one_mul]

/-- For homogeneous `u ∈ V_d` and `v ∈ V_e`, `v * u` is congruent modulo `O(V)` to
`Res_z ((1 + z)^{d - 1} Y(u,z) v / z)`. -/
private theorem zhuStar_sub_zhuResidue_mem_of_mem {d e : ℤ} {u v : V}
    (hu : u ∈ A.grading d) (hv : v ∈ A.grading e) :
    A.zhuStar v u - zhuResidue (d - 1) 1 (A.field u) v ∈ A.zhuCircleSpan := by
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
  rw [sum_congr rfl hterm, ← sum_smul, sum_range_choose_mul_negOnePow_choose]

/-- **Zhu's commutator formula.** For a homogeneous state `u ∈ V_d` and any `v`,
`u * v - v * u ≡ Res_z ((1 + z)^{d - 1} Y(u,z) v) = ∑_{j ∈ ℕ} (d - 1 choose j) u₍ⱼ₎ v`
modulo `O(V)`. -/
theorem zhuStar_sub_zhuStar_sub_zhuResidue_mem_zhuCircleSpan {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (v : V) :
    A.zhuStar u v - A.zhuStar v u - zhuResidue (d - 1) 0 (A.field u) v ∈ A.zhuCircleSpan := by
  refine A.apply_mem_of_forall_mem_grading
    (A.zhuStar u - A.zhuStar.flip u - zhuResidue (d - 1) 0 (A.field u))
    (fun e v hv ↦ ?_) v
  have h := A.zhuStar_sub_zhuResidue_mem_of_mem hu hv
  -- Pascal's rule splits `u * v` into the residues against `(1 + z)^{d - 1} / z` and
  -- `(1 + z)^{d - 1}`
  have hsplit := zhuResidue_add_one_succ (d - 1) 0 (A.field u) v
  rw [sub_add_cancel, zero_add] at hsplit
  simp only [LinearMap.sub_apply, LinearMap.flip_apply]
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
  rw [← mk_zhuStar, ← mk_zhuStar, ← map_sub, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  exact A.zhuStar_sub_zhuStar_sub_zhuResidueProduct_mem_zhuCircleSpan u v

/-- **The conformal class is central** in Zhu's algebra: the commutator of `[ω]` with `[v]` is
the class of `ω₍₀₎ v + ω₍₁₎ v = (L(-1) + L(0)) v`, which lies in `O(V)`. -/
theorem commute_mk_conformalVector (x : A.ZhuAlgebra) : Commute (mk A A.conformalVector) x := by
  refine induction_on x fun v ↦ sub_eq_zero.mp ?_
  rw [mk_mul_mk_sub_mk_mul_mk, mk_eq_zero_iff,
    A.zhuResidueProduct_apply_of_mem _ _ A.conformalVector_mem_grading_two,
    show (2 : ℤ) + -1 = ((1 : ℕ) : ℤ) by norm_num, zhuResidue_natCast]
  simpa [sum_range_succ, A.L_def, -L_neg_one_eq_translation] using
    A.L_neg_one_add_L_zero_apply_mem_zhuCircleSpan v

end ZhuAlgebra

end TauCeti.VertexOperatorAlgebraAxioms
