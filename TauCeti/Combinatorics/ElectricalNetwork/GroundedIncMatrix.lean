/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Combinatorics.ElectricalNetwork.TransferCurrent
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric
import TauCeti.Order.Hom.PowersetCard

/-!
# The weighted grounded incidence matrix of a network

Orient every edge of the graph of a network `N`, and ground it at a vertex `z`. The weighted
grounded incidence matrix `A` has a row for every vertex `u ≠ z` and a column for every chosen
dart `d`, from `d⁻` to `d⁺`; its entry is `√c(d) ([u = d⁻] - [u = d⁺])`. This file proves the
three facts about `A` through which the uniform spanning tree becomes the measure on bases defined
by `A`:

* `A Aᵀ = L_z`, the grounded Laplacian, so `det (A Aᵀ)` is the total weight `Z` of the spanning
  trees;
* the squared maximal minor of `A` on a set `s` of chosen darts is the weight `∏_{e ∈ s} c e` of
  `s` if `s` is a spanning tree, and `0` otherwise;
* `Aᵀ (A Aᵀ)⁻¹ A`, on a connected network the orthogonal projection onto the row space of `A`, is
  the transfer-current matrix `Y(d, d')` up to the diagonal similarity by `diag(√c)`, so the two
  have the same principal minors, also after adding any diagonal matrix.

The last fact rests on a bilinear form of the grounded Green function: for all vertices
`z, x, y, a, b`, with `b_{xy}` the vector `δ_x - δ_y` with the coordinate `z` deleted,
`b_{xy}ᵀ (L_z)⁻¹ b_{ab} = v_{ab}(x) - v_{ab}(y)`, the voltage drop from `x` to `y` of the unit
current from `a` to `b`. For `x = a`, `y = b` this is the effective resistance `R(a ↔ b)`
(`TauCeti.ElectricalNetwork.dotProduct_inv_groundedLaplacian_mulVec`).

No connectivity is assumed anywhere: on a disconnected network `L_z` is singular, its inverse is
Mathlib's junk value `0`, and every voltage and transfer current is `0`.

## Main definitions

* `TauCeti.ElectricalNetwork.groundedIncMatrix`: the weighted grounded incidence matrix.

## Main statements

* `TauCeti.ElectricalNetwork.dotProduct_inv_groundedLaplacian_mulVec_eq_voltage_sub`: the bilinear
  form of the grounded Green function is the voltage drop.
* `TauCeti.ElectricalNetwork.groundedIncMatrix_mul_transpose`: `A Aᵀ = L_z`.
* `TauCeti.ElectricalNetwork.plucker_groundedIncMatrix_sq`: the squared Plücker coordinates of `A`
  are the weights of the spanning trees, and `0` on the other sets of darts.
* `TauCeti.ElectricalNetwork.transpose_groundedIncMatrix_mul_inv_mul_eq`: the projection
  `Aᵀ (A Aᵀ)⁻¹ A` is `diag(√c) Y diag(√c)⁻¹`.
* `TauCeti.ElectricalNetwork.det_submatrix_transpose_groundedIncMatrix_mul_inv_mul_add_diagonal`:
  the projection and the transfer-current matrix have the same principal minors after adding any
  diagonal matrix.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: §2.4, pp. 34-35, and the transfer-current theorem
  (4.5), p. 108.
* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), 167-212, §5.
-/

public section

open Finset Matrix SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [DecidableEq V] (N : ElectricalNetwork V)

/-! ### The weighted grounded incidence matrix -/

variable (O : DoubledQuiver.Orientation N.graph) (z : V)

/-- The weighted grounded incidence matrix of the network `N` at `z`, for an orientation `O` of
its graph: its rows are the vertices other than `z`, its columns the chosen darts, and the column
of a dart `d` from `d⁻` to `d⁺` is `√c(d) (δ_{d⁻} - δ_{d⁺})` with the coordinate `z` deleted. It is
the oriented incidence matrix times `diag(√c)`, with the row of `z` deleted. -/
noncomputable def groundedIncMatrix : Matrix {x // x ≠ z} O.carrier ℝ :=
  Matrix.of fun x d => N.graph.orientedIncMatrix O ℝ x d * √(N.edgeCond d.val.edge)

/-- The entry of the weighted grounded incidence matrix at `x ≠ z` and a chosen dart `d` is the
entry of the oriented incidence matrix scaled by `√c(d)`. -/
@[simp]
theorem groundedIncMatrix_apply (x : {x // x ≠ z}) (d : O.carrier) :
    N.groundedIncMatrix O z x d =
      N.graph.orientedIncMatrix O ℝ x d * √(N.edgeCond d.val.edge) :=
  (rfl)

/-- The column of a chosen dart `d` in the weighted grounded incidence matrix is
`√c(d) (δ_{d⁻} - δ_{d⁺})`, with the coordinate `z` deleted. -/
theorem transpose_groundedIncMatrix_apply (d : O.carrier) :
    (N.groundedIncMatrix O z)ᵀ d = √(N.edgeCond d.val.edge) •
      ((Pi.single d.val.fst 1 - Pi.single d.val.snd 1 : V → ℝ) ∘ Subtype.val) := by
  funext x
  simp [orientedIncMatrix_apply, Pi.single_apply, eq_comm, mul_comm]

/-- The cancellation `diag(√c) diag(√c)ᵀ = diag(c)`, the conductances being nonnegative. -/
private theorem diagonal_sqrt_mul_transpose [Fintype O.carrier] :
    (diagonal fun d : O.carrier => √(N.edgeCond d.val.edge)) *
        (diagonal fun d : O.carrier => √(N.edgeCond d.val.edge))ᵀ =
      diagonal fun d : O.carrier => N.edgeCond d.val.edge := by
  rw [diagonal_transpose, diagonal_mul_diagonal]
  congr 1
  funext d
  exact Real.mul_self_sqrt (N.edgeCond_nonneg _)

variable [Fintype V]

/-! ### The bilinear form of the grounded Green function -/

/-- The indicator of a vertex `x`, with the coordinate `z` deleted, paired through the inverse of
the grounded Laplacian with the indicator of `a`, is the voltage at `x` of the unit current from
`a` to `z`. -/
private theorem single_dotProduct_inv_groundedLaplacian_mulVec_single (z x a : V) :
    (Pi.single x 1 ∘ (Subtype.val : {t // t ≠ z} → V) : {t // t ≠ z} → ℝ) ⬝ᵥ
        (N.groundedLaplacian z)⁻¹ *ᵥ (Pi.single a 1 ∘ Subtype.val) =
      N.voltage a z x := by
  -- Away from `z`, the indicator of a vertex `u ≠ z` is the indicator of `⟨u, _⟩`.
  have hsingle (u : V) (hu : u ≠ z) :
      (Pi.single u 1 ∘ (Subtype.val : {t // t ≠ z} → V) : {t // t ≠ z} → ℝ) =
        Pi.single ⟨u, hu⟩ 1 := by
    funext t
    simp [Pi.single_apply, Subtype.ext_iff]
  -- The indicator of `z` itself vanishes.
  have hz : (Pi.single z 1 ∘ (Subtype.val : {t // t ≠ z} → V) : {t // t ≠ z} → ℝ) = 0 := by
    funext t
    simp [t.property]
  rcases eq_or_ne a z with rfl | ha
  · simp [hz]
  rcases eq_or_ne x z with rfl | hx
  · simp [hz]
  rw [hsingle a ha, hsingle x hx, single_one_dotProduct, mulVec_single_one,
    N.voltage_apply_of_ne ha hx, col_apply]

/-- **Voltage drops through the grounded Green function.** For all vertices `z`, `x`, `y`, `a`,
`b`, let `b_{xy}` be `δ_x - δ_y` with the coordinate `z` deleted, and let `L_z` be the grounded
Laplacian at `z`. Then `b_{xy}ᵀ (L_z)⁻¹ b_{ab} = v_{ab}(x) - v_{ab}(y)`, the voltage drop from `x`
to `y` of the unit current from `a` to `b`. The grounded vertex `z` is arbitrary. No connectivity
is assumed: on a disconnected network both sides are `0`. -/
theorem dotProduct_inv_groundedLaplacian_mulVec_eq_voltage_sub (z x y a b : V) :
    ((Pi.single x 1 - Pi.single y 1 : V → ℝ) ∘ (Subtype.val : {t // t ≠ z} → V)) ⬝ᵥ
        (N.groundedLaplacian z)⁻¹ *ᵥ ((Pi.single a 1 - Pi.single b 1 : V → ℝ) ∘ Subtype.val) =
      N.voltage a b x - N.voltage a b y := by
  have hcomp (f g : V → ℝ) :
      ((f - g) ∘ (Subtype.val : {t // t ≠ z} → V)) = f ∘ Subtype.val - g ∘ Subtype.val := rfl
  rw [hcomp, hcomp, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    single_dotProduct_inv_groundedLaplacian_mulVec_single,
    single_dotProduct_inv_groundedLaplacian_mulVec_single,
    single_dotProduct_inv_groundedLaplacian_mulVec_single,
    single_dotProduct_inv_groundedLaplacian_mulVec_single]
  -- Superposition: `v_{az} - v_{bz}` and `v_{ab}` differ by the constant `v_{ab}(z)`.
  have hx := N.voltage_add_voltage a b z x
  have hy := N.voltage_add_voltage a b z y
  linarith

/-- **The grounded Laplacian factors through the weighted grounded incidence matrix**:
`A Aᵀ = L_z`, for every orientation and every grounded vertex. -/
theorem groundedIncMatrix_mul_transpose [Fintype O.carrier] :
    N.groundedIncMatrix O z * (N.groundedIncMatrix O z)ᵀ = N.groundedLaplacian z := by
  classical
  set B := N.graph.orientedIncMatrix O ℝ
  set D := diagonal fun d : O.carrier => √(N.edgeCond d.val.edge)
  have hA : N.groundedIncMatrix O z = (B * D).submatrix Subtype.val id := by
    ext x d
    simp [B, D, mul_diagonal]
  have hBD : B * D * (B * D)ᵀ = B * diagonal (fun d : O.carrier => N.edgeCond d.val.edge) * Bᵀ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, diagonal_sqrt_mul_transpose,
      ← Matrix.mul_assoc]
  rw [hA, transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hBD,
    orientedIncMatrix_mul_diagonal_mul_transpose, ← laplacian_eq_laplacian_weightMatrix,
    groundedLaplacian_def]

/-- The Gram determinant of the weighted grounded incidence matrix is the total weight
`∑_T ∏_{e ∈ T} c e` of the spanning trees. -/
theorem det_groundedIncMatrix_mul_transpose [DecidableRel N.graph.Adj] [Fintype O.carrier] :
    (N.groundedIncMatrix O z * (N.groundedIncMatrix O z)ᵀ).det =
      ∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e := by
  rw [groundedIncMatrix_mul_transpose, det_groundedLaplacian]

/-- **Squared minors of the weighted grounded incidence matrix.** Enumerate the vertices other
than `z` by `r`, and order the chosen darts. The square of the Plücker coordinate of the rows of
the weighted grounded incidence matrix at a set `s` of chosen darts is the weight
`∏_{e ∈ F} c e` of the set `F` of their edges if `F` is a spanning tree, and `0` otherwise. -/
theorem plucker_groundedIncMatrix_sq [DecidableRel N.graph.Adj] [LinearOrder O.carrier] {p : ℕ}
    (r : Fin p ≃ {x // x ≠ z}) (s : Set.powersetCard O.carrier p) :
    plucker ((N.groundedIncMatrix O z).submatrix r id).row s ^ 2 =
      if s.val.image (fun d => d.val.edge) ∈ N.graph.spanningTrees then
        ∏ e ∈ s.val.image (fun d => d.val.edge), N.edgeCond e else 0 := by
  set c := Set.powersetCard.ofFinEmbEquiv.symm s
  -- The minor is the minor of the oriented incidence matrix, with its columns scaled.
  have hminor : (Matrix.of fun i j => ((N.groundedIncMatrix O z).submatrix r id).row i (c j)) =
      (N.graph.orientedIncMatrix O ℝ).submatrix (fun i => (r i).val) c *
        diagonal fun j => √(N.edgeCond (c j).val.edge) := by
    ext i j
    simp [mul_diagonal]
  -- The darts `c j` enumerate `s`.
  have himage : (univ.image fun i => (c i).val.edge) = s.val.image fun d => d.val.edge := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨c i, Set.powersetCard.mem_coe_iff.2
        ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).1 ⟨i, rfl⟩), rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s d).2
        (Set.powersetCard.mem_coe_iff.1 hd)
      exact ⟨i, rfl⟩
  -- The squared minor of the oriented incidence matrix detects the forests rooted at `{z}`.
  have hsq : ((N.graph.orientedIncMatrix O ℝ).submatrix (fun i => (r i).val) c).det ^ 2 =
      if (univ.image fun i => (c i).val.edge) ∈ N.graph.rootedForests {z} then 1 else 0 :=
    det_submatrix_orientedIncMatrix_sq (r.trans (Equiv.subtypeEquivRight fun x => by simp)) c
  rw [himage, rootedForests_singleton] at hsq
  have hprod : (∏ j, √(N.edgeCond (c j).val.edge)) ^ 2 =
      ∏ e ∈ s.val.image (fun d => d.val.edge), N.edgeCond e := by
    rw [← prod_pow, prod_image fun d _ d' _ h => O.edge_injective h,
      ← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s fun d => N.edgeCond d.val.edge]
    exact prod_congr rfl fun j _ => Real.sq_sqrt (N.edgeCond_nonneg _)
  rw [plucker_apply, hminor, det_mul, det_diagonal, mul_pow, hprod, hsq]
  split_ifs <;> simp

/-! ### The projection onto the star space -/

/-- **The projection in voltages.** The entry of `Aᵀ (L_z)⁻¹ A` at chosen darts `d` and `d'` is
`√(c(d) c(d')) (v_{d'}(d⁻) - v_{d'}(d⁺))`, where `v_{d'}` is the voltage of the unit current along
`d'`. -/
theorem transpose_groundedIncMatrix_mul_inv_mul_apply (d d' : O.carrier) :
    ((N.groundedIncMatrix O z)ᵀ * (N.groundedLaplacian z)⁻¹ * N.groundedIncMatrix O z) d d' =
      √(N.edgeCond d.val.edge) * √(N.edgeCond d'.val.edge) *
        (N.voltage d'.val.fst d'.val.snd d.val.fst -
          N.voltage d'.val.fst d'.val.snd d.val.snd) := by
  have hcol (d : O.carrier) := N.transpose_groundedIncMatrix_apply O z d
  rw [mul_mul_apply]
  simp only [hcol, mulVec_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_inv_groundedLaplacian_mulVec_eq_voltage_sub, smul_eq_mul]
  ring

/-- **The projection onto the star space is the transfer-current matrix.** The matrix
`Aᵀ (A Aᵀ)⁻¹ A` of the weighted grounded incidence matrix `A` is `diag(√c) Y diag(√c)⁻¹`, where
`Y(d, d')` is the transfer current between the chosen darts `d` and `d'`, read as ordered pairs.
On a connected network it is the orthogonal projection onto the row space of `A`; on a
disconnected one both sides are `0`. -/
theorem transpose_groundedIncMatrix_mul_inv_mul_eq [Fintype O.carrier] :
    (N.groundedIncMatrix O z)ᵀ * (N.groundedIncMatrix O z * (N.groundedIncMatrix O z)ᵀ)⁻¹ *
        N.groundedIncMatrix O z =
      diagonal (fun d : O.carrier => √(N.edgeCond d.val.edge)) *
        (Matrix.of fun d d' : O.carrier => N.transferCurrent d.val.toProd d'.val.toProd) *
          diagonal (fun d : O.carrier => (√(N.edgeCond d.val.edge))⁻¹) := by
  ext d d'
  have hpos : 0 < √(N.edgeCond d'.val.edge) :=
    Real.sqrt_pos.2 (N.edgeCond_pos_of_mem_edgeSet d'.val.edge_mem)
  have hc : N.edgeCond s(d'.val.fst, d'.val.snd) = √(N.edgeCond d'.val.edge) ^ 2 :=
    (Real.sq_sqrt (N.edgeCond_nonneg _)).symm
  rw [groundedIncMatrix_mul_transpose, transpose_groundedIncMatrix_mul_inv_mul_apply, mul_diagonal,
    diagonal_mul, of_apply, transferCurrent_eq_cond_mul_voltage_sub, ← N.edgeCond_mk, hc]
  field_simp

/-- **Principal minors of the projection.** For every family `f` of chosen darts and every
`x : O.carrier → ℝ`, the principal minor of `Aᵀ (A Aᵀ)⁻¹ A + diag(x)` on `f` equals that of
`Y + diag(x)`, `Y` the transfer-current matrix of the chosen darts. -/
theorem det_submatrix_transpose_groundedIncMatrix_mul_inv_mul_add_diagonal [Fintype O.carrier]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → O.carrier) (x : O.carrier → ℝ) :
    (((N.groundedIncMatrix O z)ᵀ * (N.groundedIncMatrix O z * (N.groundedIncMatrix O z)ᵀ)⁻¹ *
        N.groundedIncMatrix O z + diagonal x).submatrix f f).det =
      (((Matrix.of fun d d' : O.carrier => N.transferCurrent d.val.toProd d'.val.toProd) +
        diagonal x).submatrix f f).det := by
  set g : ι → ℝ := fun i => √(N.edgeCond (f i).val.edge)
  have hg (i : ι) : g i ≠ 0 :=
    (Real.sqrt_pos.2 (N.edgeCond_pos_of_mem_edgeSet (f i).val.edge_mem)).ne'
  -- Conjugating by `diag(√c)` fixes `diag(x)`, and restricts to `f` as conjugation by `diag(g)`.
  have hconj : ((N.groundedIncMatrix O z)ᵀ *
      (N.groundedIncMatrix O z * (N.groundedIncMatrix O z)ᵀ)⁻¹ * N.groundedIncMatrix O z +
        diagonal x).submatrix f f =
      diagonal g * (((Matrix.of fun d d' : O.carrier =>
        N.transferCurrent d.val.toProd d'.val.toProd) + diagonal x).submatrix f f) *
          diagonal fun i => (g i)⁻¹ := by
    ext i j
    rw [transpose_groundedIncMatrix_mul_inv_mul_eq]
    by_cases hij : f i = f j
    · have hj := hg j
      simp only [g] at hj
      simp [g, mul_diagonal, diagonal_mul, hij]
      field_simp
    · simp [g, mul_diagonal, diagonal_mul, hij]
  rw [hconj, det_mul, det_mul, det_diagonal, det_diagonal, mul_comm, ← mul_assoc,
    ← prod_mul_distrib]
  simp [hg]

end TauCeti.ElectricalNetwork
