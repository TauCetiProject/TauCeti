/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Products
public import TauCeti.Algebra.Vertex.Zhu.Borcherds
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The ideal laws and associativity of Zhu's product

Let `V` be a vertex operator algebra and `O(V)` the span of Zhu's circle products `u ∘ v`. For a
homogeneous state `u ∈ V_d`, write `Res_z ((1 + z)^{d + n} Y(u,z) v / z^k)` for Zhu's residue
product with shift `n` and pole order `k`, so that `u * v` and `u ∘ v` are the cases `n = 0` and
`k = 1, 2`.

We prove that `O(V)` is a two-sided ideal for Zhu's product `*` and that `*` is associative
modulo `O(V)`. These are the laws from which Zhu's algebra `A(V) = V / O(V)` acquires its
associative product. The proof follows Zhu:

* every residue product of pole order `m + 2` and shift `n ≤ m` lies in `O(V)`
  (`TauCeti.VertexOperatorAlgebraAxioms.zhuResidueProduct_mem_zhuCircleSpan`), by integration by
  parts against `(1 + z)^{d+1} / z^{m+2}` and Pascal's rule in the shift;
* the Borcherds identity in Zhu's residues (`TauCeti.FormalVertexAxioms.zhuResidue_borcherds`)
  then shows that a residue product of pole order `l + 1` applied to a residue product of pole
  order `k + 1` agrees modulo `O(V)` with the iterated residue products in the opposite order
  (`TauCeti.VertexOperatorAlgebraAxioms.zhuResidueProduct_zhuResidueProduct_sub_mem_zhuCircleSpan`).

Its three cases `(k, l) = (0, 0), (0, 1), (1, 0)` are associativity, the left ideal law and the
right ideal law. No hypothesis on the sign of the weights is needed: for negative weights the
binomial series are infinite, and lower truncation keeps every residue finite.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.zhuResidueProduct_mem_zhuCircleSpan`: for `n ≤ m`,
  `Res_z ((1 + z)^{wt u + n} Y(u,z) v / z^{m+2}) ∈ O(V)`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuResidueProduct_zhuResidueProduct_sub_mem_zhuCircleSpan`:
  the iterated residue products modulo `O(V)`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar_zhuStar_sub_zhuStar_zhuStar_mem_zhuCircleSpan`:
  `(u * v) * w - u * (v * w) ∈ O(V)`.
* `TauCeti.VertexOperatorAlgebraAxioms.zhuStar_mem_zhuCircleSpan_of_right_mem` and
  `TauCeti.VertexOperatorAlgebraAxioms.zhuStar_mem_zhuCircleSpan_of_left_mem`: `O(V)` is a
  two-sided ideal for `*`.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, Lemma 2.1.2 and Theorem 2.1.1.
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), 67–96, Lemma 2.2 and Theorem 2.3.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- A linear map sends every state into `p` once it sends every homogeneous state into `p`. -/
private theorem apply_mem_of_forall_mem_grading {p : Submodule K V} (f : V →ₗ[K] V)
    (h : ∀ d u, u ∈ A.grading d → f u ∈ p) (u : V) : f u ∈ p := by
  have hle : (⨆ d, A.grading d) ≤ p.comap f := iSup_le fun d u hu ↦ h d u hu
  rw [A.isInternal_grading.submodule_iSup_eq_top] at hle
  exact hle Submodule.mem_top

/-! ### Residues of higher pole order lie in `O(V)` -/

/-- For `u ∈ V_d`, `Res_z ((1 + z)^d Y(u,z) v / z^{m+2}) ∈ O(V)`, by induction on `m` using
integration by parts. -/
private theorem zhuResidue_mem_zhuCircleSpan_of_mem_zero (m : ℕ) {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (v : V) :
    zhuResidue d (m + 2) (A.field u) v ∈ A.zhuCircleSpan := by
  induction m generalizing d u with
  | zero =>
    rw [← A.zhuCircle_apply_of_mem hu]
    exact A.zhuCircle_mem_zhuCircleSpan u v
  | succ m ih =>
    have h := zhuResidue_derivative d (m + 2) (A.field u) v
    rw [← A.field_translation] at h
    have hmem : ((m + 2 : ℕ) : ℤ) • zhuResidue d (m + 2 + 1) (A.field u) v ∈ A.zhuCircleSpan := by
      rw [← h]
      exact add_mem (ih (A.translation_apply_mem_grading hu)) (zsmul_mem (ih hu) _)
    rw [← Int.cast_smul_eq_zsmul K, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 (by omega))]
      at hmem
    exact hmem

/-- For `u ∈ V_d` and `n ≤ m`, `Res_z ((1 + z)^{d + n} Y(u,z) v / z^{m+2}) ∈ O(V)`, by
induction on `n` using Pascal's rule. -/
private theorem zhuResidue_mem_zhuCircleSpan_of_mem {n m : ℕ} (hnm : n ≤ m) {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (v : V) :
    zhuResidue (d + n) (m + 2) (A.field u) v ∈ A.zhuCircleSpan := by
  induction n generalizing m with
  | zero => simpa using A.zhuResidue_mem_zhuCircleSpan_of_mem_zero m hu v
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.cast_succ, ← add_assoc, show m + 1 + 2 = m + 2 + 1 by omega, zhuResidue_add_one_succ]
    exact add_mem (ih (by omega)) (ih (by omega))

/-- **Zhu's residues of higher pole order lie in `O(V)`.** For `n ≤ m`, the residue product
`Res_z ((1 + z)^{wt u + n} Y(u,z) v / z^{m+2})` lies in `O(V)`. -/
theorem zhuResidueProduct_mem_zhuCircleSpan {n m : ℕ} (hnm : n ≤ m) (u v : V) :
    A.zhuResidueProduct n (m + 2) u v ∈ A.zhuCircleSpan :=
  A.apply_mem_of_forall_mem_grading ((A.zhuResidueProduct n (m + 2)).flip v) (fun _ _ hu ↦ by
    rw [LinearMap.flip_apply, A.zhuResidueProduct_apply_of_mem _ _ hu]
    exact A.zhuResidue_mem_zhuCircleSpan_of_mem hnm hu v) u

/-! ### Iterated residue products -/

/-- For `u ∈ V_a` and `v ∈ V_b`, the residue product of pole order `l` applied to the residue
product `Res_z ((1 + z)^a Y(u,z) v / z^{k+1})` is the sum over its homogeneous components
`u₍ⱼ₋ₖ₋₁₎ v ∈ V_{a + b + k - j}`. -/
private theorem zhuResidueProduct_zhuResidueProduct_eq_finsum {a b : ℤ} {u v : V}
    (hu : u ∈ A.grading a) (hv : v ∈ A.grading b) (k l : ℕ) (w : V) :
    A.zhuResidueProduct 0 l (A.zhuResidueProduct 0 (k + 1) u v) w =
      ∑ᶠ j : ℕ, Ring.choose a j • zhuResidue (a + (b + k) - j) l
        (A.field (((A.field u)[[(j : ℤ) - (k + 1 : ℕ)]]) v)) w := by
  obtain ⟨N, hN⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  rw [A.zhuResidueProduct_apply_of_mem 0 (k + 1) hu, add_zero, zhuResidue_eq_sum_range hN le_rfl,
    map_sum, LinearMap.sum_apply,
    finsum_eq_sum_range_of_forall_eq_zero (K := N + (k + 1)) fun j hj ↦ ?_]
  · refine sum_congr rfl fun j _ ↦ ?_
    have hmem : ((A.field u)[[(j : ℤ) - (k + 1 : ℕ)]]) v ∈ A.grading (a + (b + k) - j) := by
      have h := (A.hasWeight_field hu).map_mem ((j : ℤ) - (k + 1 : ℕ)) hv
      rwa [show b + a - ((j : ℤ) - (k + 1 : ℕ)) - 1 = a + (b + k) - j by push_cast; ring] at h
    rw [map_zsmul, LinearMap.smul_apply, A.zhuResidueProduct_apply_of_mem 0 l hmem, add_zero]
  · rw [hN _ (by omega), map_zero, map_zero, LinearMap.zero_apply, smul_zero]

/-- The iterated residue products on homogeneous states. -/
private theorem zhuResidueProduct_zhuResidueProduct_sub_mem_of_mem {a b : ℤ} {u v : V}
    (hu : u ∈ A.grading a) (hv : v ∈ A.grading b) (k l : ℕ) (w : V) :
    A.zhuResidueProduct 0 (l + 1) (A.zhuResidueProduct 0 (k + 1) u v) w -
      A.zhuResidueProduct 0 (k + 1) u (A.zhuResidueProduct k (l + 1) v w) ∈ A.zhuCircleSpan := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  have : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  obtain ⟨N₁, hN₁⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero w
  obtain ⟨N₂, hN₂⟩ := (A.field v).exists_forall_ncoeff_apply_eq_zero w
  rw [A.zhuResidueProduct_zhuResidueProduct_eq_finsum hu hv k (l + 1) w,
    A.zhuResidue_borcherds u v w a (b + k) (k + 1) (l + 1),
    finsum_eq_sum_range_of_forall_eq_zero (K := N₁ + N₂ + l + 1) fun j hj ↦ ?_]
  · rw [sum_range_succ', add_sub_assoc]
    refine add_mem (sum_mem fun j _ ↦ zsmul_mem (sub_mem ?_ (zsmul_mem ?_ _)) _) ?_
    · rw [show k + 1 + (j + 1) = k + j + 2 by omega]
      simpa using A.zhuResidue_mem_zhuCircleSpan_of_mem (n := 0) (Nat.zero_le (k + j)) hu _
    · rw [show k + 1 + (j + 1) + (l + 1) = k + j + l + 1 + 2 by omega]
      exact A.zhuResidue_mem_zhuCircleSpan_of_mem (by omega) hv _
    · have hX : (∑ᶠ s : ℕ, Ring.choose (b + k) s •
          ((A.field v)[[(s : ℤ) + ((0 : ℕ) : ℤ) - (l + 1 : ℕ)]]) w) =
          A.zhuResidueProduct k (l + 1) v w := by
        rw [A.zhuResidueProduct_apply_of_mem _ _ hv, zhuResidue_apply]
        simp
      rw [hX, A.zhuResidueProduct_apply_of_mem 0 (k + 1) hu, add_zero]
      simp only [pow_zero, Ring.choose_zero_right, mul_one, one_smul, add_zero,
        sub_sub_cancel_left]
      refine neg_mem (zsmul_mem ?_ _)
      rw [show k + 1 + (l + 1) = k + l + 2 by omega]
      exact A.zhuResidue_mem_zhuCircleSpan_of_mem (by omega) hv _
  · have hX : (∑ᶠ s : ℕ, Ring.choose (b + k) s •
        ((A.field v)[[(s : ℤ) + j - (l + 1 : ℕ)]]) w) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun s ↦ by rw [hN₂ _ (by omega), smul_zero]
    have hZ : (∑ᶠ m : ℕ, Ring.choose a m • ((A.field u)[[(m : ℤ) + j]]) w) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun m ↦ by rw [hN₁ _ (by omega), smul_zero]
    rw [hX, hZ, map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- **Iterated residue products modulo `O(V)`.** For all states `u, v, w` and `k, l : ℕ`, applying
the residue product of pole order `l + 1` to `Res_z ((1 + z)^{wt u} Y(u,z) v / z^{k+1})` agrees
modulo `O(V)` with `Res_z ((1 + z)^{wt u} Y(u,z) x / z^{k+1})` for
`x = Res_w ((1 + w)^{wt v + k} Y(v,w) w / w^{l+1})`. -/
theorem zhuResidueProduct_zhuResidueProduct_sub_mem_zhuCircleSpan (k l : ℕ) (u v w : V) :
    A.zhuResidueProduct 0 (l + 1) (A.zhuResidueProduct 0 (k + 1) u v) w -
      A.zhuResidueProduct 0 (k + 1) u (A.zhuResidueProduct k (l + 1) v w) ∈ A.zhuCircleSpan := by
  have key (a : ℤ) (u : V) (hu : u ∈ A.grading a) (v : V) :
      A.zhuResidueProduct 0 (l + 1) (A.zhuResidueProduct 0 (k + 1) u v) w -
        A.zhuResidueProduct 0 (k + 1) u (A.zhuResidueProduct k (l + 1) v w) ∈
          A.zhuCircleSpan := by
    simpa using A.apply_mem_of_forall_mem_grading
      ((A.zhuResidueProduct 0 (l + 1)).flip w ∘ₗ A.zhuResidueProduct 0 (k + 1) u -
        A.zhuResidueProduct 0 (k + 1) u ∘ₗ (A.zhuResidueProduct k (l + 1)).flip w)
      (fun b v hv ↦ by
        simpa using A.zhuResidueProduct_zhuResidueProduct_sub_mem_of_mem hu hv k l w) v
  simpa using A.apply_mem_of_forall_mem_grading
    ((A.zhuResidueProduct 0 (l + 1)).flip w ∘ₗ (A.zhuResidueProduct 0 (k + 1)).flip v -
      (A.zhuResidueProduct 0 (k + 1)).flip (A.zhuResidueProduct k (l + 1) v w))
    (fun a u hu ↦ by simpa using key a u hu v) u

/-! ### Associativity and the ideal laws -/

/-- **Associativity of Zhu's product modulo `O(V)`**: `(u * v) * w - u * (v * w) ∈ O(V)`. -/
theorem zhuStar_zhuStar_sub_zhuStar_zhuStar_mem_zhuCircleSpan (u v w : V) :
    A.zhuStar (A.zhuStar u v) w - A.zhuStar u (A.zhuStar v w) ∈ A.zhuCircleSpan := by
  simpa [zhuStar_eq_zhuResidueProduct] using
    A.zhuResidueProduct_zhuResidueProduct_sub_mem_zhuCircleSpan 0 0 u v w

/-- `(u * v) ∘ w - u * (v ∘ w) ∈ O(V)`. -/
private theorem zhuCircle_zhuStar_sub_zhuStar_zhuCircle_mem_zhuCircleSpan (u v w : V) :
    A.zhuCircle (A.zhuStar u v) w - A.zhuStar u (A.zhuCircle v w) ∈ A.zhuCircleSpan := by
  simpa [zhuStar_eq_zhuResidueProduct, zhuCircle_eq_zhuResidueProduct] using
    A.zhuResidueProduct_zhuResidueProduct_sub_mem_zhuCircleSpan 0 1 u v w

/-- **`O(V)` is a left ideal**: `u * x ∈ O(V)` for every `x ∈ O(V)`. -/
theorem zhuStar_mem_zhuCircleSpan_left (u : V) {x : V} (hx : x ∈ A.zhuCircleSpan) :
    A.zhuStar u x ∈ A.zhuCircleSpan := by
  have hle : A.zhuCircleSpan ≤ A.zhuCircleSpan.comap (A.zhuStar u) :=
    A.zhuCircleSpan_le_iff.2 fun v w ↦ (Submodule.sub_mem_iff_right _
      (A.zhuCircle_mem_zhuCircleSpan _ w)).1
        (A.zhuCircle_zhuStar_sub_zhuStar_zhuCircle_mem_zhuCircleSpan u v w)
  exact hle hx

/-- **`O(V)` is a right ideal**: `x * w ∈ O(V)` for every `x ∈ O(V)`. -/
theorem zhuStar_mem_zhuCircleSpan_right {x : V} (hx : x ∈ A.zhuCircleSpan) (w : V) :
    A.zhuStar x w ∈ A.zhuCircleSpan := by
  have hle : A.zhuCircleSpan ≤ A.zhuCircleSpan.comap (A.zhuStar.flip w) :=
    A.zhuCircleSpan_le_iff.2 fun u v ↦ by
      have h := A.zhuResidueProduct_zhuResidueProduct_sub_mem_zhuCircleSpan 1 0 u v w
      simp only [Nat.reduceAdd, ← zhuStar_eq_zhuResidueProduct,
        ← zhuCircle_eq_zhuResidueProduct] at h
      rw [Submodule.mem_comap, LinearMap.flip_apply]
      exact (Submodule.sub_mem_iff_left _ (A.zhuCircle_mem_zhuCircleSpan u _)).1 h
  exact hle hx

end TauCeti.VertexOperatorAlgebraAxioms
