/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Grone's bound on Laplacian eigenvalue sums

For a vertex set `S` in a finite simple graph, the sum of the `|S|` largest Laplacian
eigenvalues is at least the sum of the degrees in `S` plus the number of induced components
that have an edge leaving `S` (`SimpleGraph.card_add_sum_degree_le`).

The columns of the positive square root of the Laplacian have the Laplacian as their Gram
matrix. Projecting onto the span of the columns indexed by `S` retains their full squared
norms, which are the degrees. The column sums over distinct induced components are
orthogonal. Each component with an edge leaving `S` gives a unit direction along which the
exterior columns contribute at least one to the sum of squared projections. Ky Fan's trace
inequality bounds the resulting sum from above.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Proposition 3.10.1 (second proof,
  the bound for arbitrary vertex sets), https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf.
-/

public section

open Finset Matrix
open scoped InnerProductSpace MatrixOrder

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G} in
/-- The vertices of a component of an induced graph, viewed in the ambient vertex type. -/
private noncomputable def componentVertices {S : Finset V}
    (c : (G.induce (S : Set V)).ConnectedComponent) : Finset V :=
  (Subtype.val '' c.supp : Set V).toFinset

variable {G} in
omit [Fintype V] in
private theorem componentVertices_subset {S : Finset V}
    (c : (G.induce (S : Set V)).ConnectedComponent) : componentVertices c ⊆ S :=
  fun _ hv ↦ (c.mem_image_val_supp_iff.mp (Set.mem_toFinset.mp hv)).choose

variable {G} in
/-- Sum of the columns indexed by an induced component, in the span of the columns on `S`. -/
private noncomputable def componentColumn {S : Finset V} (f : V → EuclideanSpace ℝ V)
    (c : (G.induce (S : Set V)).ConnectedComponent) :
    Submodule.span ℝ (f '' (S : Set V)) :=
  ⟨∑ v ∈ componentVertices c, f v, Submodule.sum_mem _ fun v hv ↦
    Submodule.subset_span ⟨v, componentVertices_subset c hv, rfl⟩⟩

/-- Pairing the column sum with a column outside the component gives the negative number of
neighbours in the component. -/
private theorem inner_componentColumn_of_notMem {S : Finset V} (f : V → EuclideanSpace ℝ V)
    (hGram : ∀ v w, ⟪f v, f w⟫_ℝ = G.lapMatrix ℝ v w)
    (c : (G.induce (S : Set V)).ConnectedComponent) {w : V} (hw : w ∉ componentVertices c) :
    ⟪f w, (componentColumn f c : EuclideanSpace ℝ V)⟫_ℝ =
      -(#((componentVertices c).filter (G.Adj w)) : ℝ) := by
  simp only [componentColumn, inner_sum]
  rw [natCast_card_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun v hv ↦ ?_
  have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
  rw [hGram, lapMatrix_apply_of_ne _ hne]
  simp [adjMatrix_apply]

/-- A column over another induced component is orthogonal to this component's column sum. -/
private theorem inner_componentColumn_eq_zero {S : Finset V} (f : V → EuclideanSpace ℝ V)
    (hGram : ∀ v w, ⟪f v, f w⟫_ℝ = G.lapMatrix ℝ v w)
    (c : (G.induce (S : Set V)).ConnectedComponent) {w : V} (hw : w ∈ S)
    (hwc : w ∉ componentVertices c) :
    ⟪f w, (componentColumn f c : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
  have hfilter : (componentVertices c).filter (G.Adj w) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro v hv hadj
    exact hwc (Set.mem_toFinset.mpr (ConnectedComponent.mem_image_val_supp_of_adj
      (Set.mem_toFinset.mp hv) hadj.symm hw))
  simp [G.inner_componentColumn_of_notMem f hGram c hwc, hfilter]

/-- The squared norm of a component's column sum counts its edges to the exterior of `S`. -/
private theorem norm_componentColumn_sq {S : Finset V} (f : V → EuclideanSpace ℝ V)
    (hGram : ∀ v w, ⟪f v, f w⟫_ℝ = G.lapMatrix ℝ v w)
    (c : (G.induce (S : Set V)).ConnectedComponent) :
    ‖componentColumn f c‖ ^ 2 = ∑ w ∈ Sᶜ, (#((componentVertices c).filter (G.Adj w)) : ℝ) := by
  let a := componentColumn f c
  have hzero : ∑ w, ⟪f w, (a : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
    simp only [a, componentColumn, inner_sum, hGram]
    rw [sum_comm (s := (univ : Finset V)) (t := componentVertices c)
      (f := fun w v ↦ G.lapMatrix ℝ w v)]
    refine sum_eq_zero fun v _ ↦ ?_
    simpa only [one_dotProduct, mulVec_single_one, col_apply] using
      G.one_dotProduct_mulVec_lapMatrix (Pi.single v (1 : ℝ))
  have hin : ∑ w ∈ S, ⟪f w, (a : EuclideanSpace ℝ V)⟫_ℝ = ‖a‖ ^ 2 := by
    rw [← sum_subset (componentVertices_subset c)
      (fun _ hw hwc ↦ G.inner_componentColumn_eq_zero f hGram c hw hwc), ← sum_inner,
      ← real_inner_self_eq_norm_sq]
    exact (Submodule.coe_inner _ a a).symm
  have hout := sum_congr (s₁ := Sᶜ) rfl fun w hw ↦ G.inner_componentColumn_of_notMem f hGram c
    (fun h ↦ (mem_compl.mp hw) (componentVertices_subset c h))
  have hsum := sum_compl_add_sum S (fun w ↦ ⟪f w, (a : EuclideanSpace ℝ V)⟫_ℝ)
  rw [hzero, hin, hout, sum_neg_distrib] at hsum
  have heq : ‖a‖ ^ 2 = ∑ w ∈ Sᶜ, (#((componentVertices c).filter (G.Adj w)) : ℝ) := by
    linarith only [hsum]
  exact heq

/-- Components meeting the exterior give an orthonormal family in the span of the columns on
`S`, by normalizing their column sums. -/
private theorem orthonormal_componentColumns (S : Finset V) (f : V → EuclideanSpace ℝ V)
    (hGram : ∀ v w, ⟪f v, f w⟫_ℝ = G.lapMatrix ℝ v w)
    (C : Set (G.induce (S : Set V)).ConnectedComponent)
    (hne : ∀ c : C, componentColumn f c.val ≠ 0) :
    Orthonormal ℝ (fun c : C ↦ ‖componentColumn f c.val‖⁻¹ • componentColumn f c.val) := by
  classical
  refine ⟨fun c ↦ norm_smul_inv_norm (𝕜 := ℝ) (hne c), ?_⟩
  intro c e h
  let a := componentColumn f c.val
  let b := componentColumn f e.val
  have horth : ⟪a, b⟫_ℝ = 0 := by
    rw [Submodule.coe_inner]
    simp only [a, componentColumn, sum_inner]
    refine sum_eq_zero fun v hv ↦ ?_
    have hv' : v ∉ componentVertices e.val := fun he ↦ h (Subtype.ext
      (ConnectedComponent.eq_of_mem_image_val_supp (Set.mem_toFinset.mp hv)
        (Set.mem_toFinset.mp he)))
    exact G.inner_componentColumn_eq_zero f hGram e.val (componentVertices_subset c.val hv) hv'
  have hscaled : ⟪‖a‖⁻¹ • a, ‖b‖⁻¹ • b⟫_ℝ = 0 := by
    rw [Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_smul, real_inner_smul_left,
      real_inner_smul_right, ← Submodule.coe_inner, horth, mul_zero, mul_zero]
  exact hscaled

/-- The exterior column projections contribute at least one per component meeting the exterior. -/
private theorem card_boundaryComponents_le_sum_projection_sq (S : Finset V)
    (f : V → EuclideanSpace ℝ V) (hGram : ∀ v w, ⟪f v, f w⟫_ℝ = G.lapMatrix ℝ v w) :
    (({c : (G.induce (S : Set V)).ConnectedComponent |
      ∃ v ∈ Subtype.val '' c.supp, ∃ w ∉ S, G.Adj v w} : Set _).ncard : ℝ) ≤
      ∑ w ∈ Sᶜ, ‖(Submodule.span ℝ (f '' (S : Set V))).orthogonalProjectionOnto (f w)‖ ^ 2 := by
  classical
  let C := {c : (G.induce (S : Set V)).ConnectedComponent |
    ∃ v ∈ Subtype.val '' c.supp, ∃ w ∉ S, G.Adj v w}
  let : Fintype C := Fintype.ofFinite C
  let U := Submodule.span ℝ (f '' (S : Set V))
  let a (c : C) := componentColumn f c.val
  let d (c : C) (w : V) := #((componentVertices c.val).filter (G.Adj w))
  have hne (c : C) : a c ≠ 0 := by
    obtain ⟨v, hv, w, hw, hadj⟩ := c.property
    have hd : 0 < d c w := card_pos.mpr ⟨v, mem_filter.mpr ⟨Set.mem_toFinset.mpr hv, hadj.symm⟩⟩
    have hpos : 0 < ∑ x ∈ Sᶜ, (d c x : ℝ) :=
      sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨w, mem_compl.mpr hw, by exact_mod_cast hd⟩
    intro h
    have hnorm : ‖a c‖ ^ 2 = ∑ x ∈ Sᶜ, (d c x : ℝ) := G.norm_componentColumn_sq f hGram c.val
    rw [← hnorm, h, norm_zero] at hpos
    norm_num at hpos
  let u (c : C) : U := ‖a c‖⁻¹ • a c
  have hu : Orthonormal ℝ u := G.orthonormal_componentColumns S f hGram C hne
  have hsq (c : C) (w : V) (hw : w ∈ Sᶜ) :
      ‖⟪u c, U.orthogonalProjectionOnto (f w)⟫_ℝ‖ ^ 2 =
        (d c w : ℝ) ^ 2 / ‖a c‖ ^ 2 := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
    simp only [u, Submodule.coe_smul, real_inner_smul_right,
      G.inner_componentColumn_of_notMem f hGram c.val
        (fun h ↦ (mem_compl.mp hw) (componentVertices_subset c.val h)),
      Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, inv_pow, div_eq_mul_inv, d, a, mul_comm]
  calc
    (C.ncard : ℝ) = ∑ _c : C, (1 : ℝ) := by
      simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, Set.fintypeCard_eq_ncard]
    _ ≤ ∑ c : C, ∑ w ∈ Sᶜ, ‖⟪u c, U.orthogonalProjectionOnto (f w)⟫_ℝ‖ ^ 2 := by
      gcongr with c
      rw [sum_congr rfl (hsq c), ← sum_div,
        le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne c))), one_mul,
        G.norm_componentColumn_sq f hGram c.val]
      exact sum_le_sum fun w _ ↦ by
        exact_mod_cast (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (d c w))
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun w _ ↦ hu.sum_inner_products_le (U.orthogonalProjectionOnto (f w))

omit [DecidableEq V] in
/-- The columns indexed by `S` lie in their span and have squared norms equal to the degrees. -/
private theorem sum_projection_sq_eq_sum_degree (S : Finset V) (f : V → EuclideanSpace ℝ V)
    (hdiag : ∀ v ∈ S, ⟪f v, f v⟫_ℝ = G.degree v) :
    (∑ v ∈ S, ‖(Submodule.span ℝ (f '' (S : Set V))).orthogonalProjectionOnto (f v)‖ ^ 2) =
      ∑ v ∈ S, (G.degree v : ℝ) := by
  let U := Submodule.span ℝ (f '' (S : Set V))
  refine sum_congr rfl fun v hv ↦ ?_
  let fv : U := ⟨f v, Submodule.subset_span ⟨v, hv, rfl⟩⟩
  rw [U.orthogonalProjectionOnto_mem_subspace_eq_self fv, ← real_inner_self_eq_norm_sq,
    U.coe_inner]
  exact hdiag v hv

/-- **Grone's degree bound.** The sum of the `|S|` largest Laplacian eigenvalues bounds the
sum of the degrees in `S` plus the number of components of the induced subgraph on `S` with
an edge to a vertex outside `S`. -/
theorem card_add_sum_degree_le (S : Finset V) :
    (({c : (G.induce (S : Set V)).ConnectedComponent |
      ∃ v ∈ Subtype.val '' c.supp, ∃ w ∉ S, G.Adj v w} : Set _).ncard : ℝ) +
      ∑ v ∈ S, (G.degree v : ℝ) ≤ TauCeti.prefixSum #S G.lapEigenvalues := by
  classical
  let L := G.lapMatrix ℝ
  let T := (CFC.sqrt L).toEuclideanLin
  let e := EuclideanSpace.basisFun V ℝ
  let f (v : V) := T (e v)
  let U := Submodule.span ℝ (f '' (S : Set V))
  have hA := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hTT (x : EuclideanSpace ℝ V) : T (T x) = L.toEuclideanLin x := by
    have h := CFC.sqrt_mul_sqrt_self L (posSemidef_lapMatrix ℝ G).nonneg
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      congrArg (fun M : Matrix V V ℝ ↦ M.toEuclideanLin x) h
  have hGram (v w : V) : ⟪f v, f w⟫_ℝ = L v w := by
    calc
      ⟪f v, f w⟫_ℝ = ⟪e v, L.toEuclideanLin (e w)⟫_ℝ := by
        simp only [f, hT (e v) (T (e w)), hTT]
      _ = L v w := by
        dsimp only [e]
        rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply,
          PiLp.ofLp_single, Matrix.mulVec_single_one, PiLp.toLp_apply, Matrix.col_apply]
  have hdegree := G.sum_projection_sq_eq_sum_degree S f
    (fun v _ ↦ (hGram v v).trans (lapMatrix_apply_self G v))
  let b := stdOrthonormalBasis ℝ U
  have htrace : ∑ v, ‖U.orthogonalProjectionOnto (f v)‖ ^ 2 =
      ∑ i, ⟪L.toEuclideanLin (b i : EuclideanSpace ℝ V), (b i : EuclideanSpace ℝ V)⟫_ℝ := by
    simp_rw [← b.sum_sq_inner_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← hTT, hT (T (b i : EuclideanSpace ℝ V)) (b i), real_inner_self_eq_norm_sq,
      ← e.sum_sq_inner_left]
    simp only [f, hT _ (e _)]
  have hdim : Module.finrank ℝ U ≤ #S := by
    calc
      Module.finrank ℝ U ≤ (f '' (S : Set V)).ncard :=
        finrank_span_le_ncard _ (S.finite_toSet.image f)
      _ ≤ #S := (Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S)
  have hL := isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hKy := hL.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace
    (b.orthonormal.comp_linearIsometry U.subtypeₗᵢ)
  rw [← hdegree, add_comm]
  calc
    _ ≤ (∑ v ∈ S, ‖U.orthogonalProjectionOnto (f v)‖ ^ 2) +
        ∑ w ∈ Sᶜ, ‖U.orthogonalProjectionOnto (f w)‖ ^ 2 :=
      add_le_add_right (G.card_boundaryComponents_le_sum_projection_sq S f hGram) _
    _ = ∑ v, ‖U.orthogonalProjectionOnto (f v)‖ ^ 2 := sum_add_sum_compl _ _
    _ ≤ TauCeti.prefixSum (Module.finrank ℝ U) G.lapEigenvalues := by
      rw [htrace, TauCeti.prefixSum_def, lapEigenvalues_def]
      simpa only [RCLike.re_to_real, Fintype.card_fin, Submodule.coe_subtypeₗᵢ,
        Submodule.coe_subtype, Function.comp_apply, Matrix.IsHermitian.eigenvalues₀] using hKy
    _ ≤ _ := TauCeti.monotone_prefixSum G.lapEigenvalues_nonneg hdim

/-- A vertex set with a crossing edge contributes at least one in addition to its degree sum.
In a connected graph every nonempty proper vertex set has such an edge. -/
theorem one_add_sum_degree_le_of_exists_adj (S : Finset V)
    (hS : ∃ v ∈ S, ∃ w ∉ S, G.Adj v w) :
    1 + ∑ v ∈ S, (G.degree v : ℝ) ≤ TauCeti.prefixSum #S G.lapEigenvalues := by
  obtain ⟨v, hv, w, hw, hvw⟩ := hS
  let C := {c : (G.induce (S : Set V)).ConnectedComponent |
    ∃ v ∈ Subtype.val '' c.supp, ∃ w ∉ S, G.Adj v w}
  have hpos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr
    ⟨_, v, ConnectedComponent.mem_image_val_supp_iff.mpr ⟨hv, rfl⟩, w, hw, hvw⟩
  have hcard : (1 : ℝ) ≤ (C.ncard : ℝ) := by exact_mod_cast hpos
  exact (add_le_add_left hcard _).trans (G.card_add_sum_degree_le S)

end SimpleGraph
