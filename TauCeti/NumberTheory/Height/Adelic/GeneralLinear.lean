/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.Height.Local.GeneralLinear
public import TauCeti.NumberTheory.Height.Adelic.Tuple
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.Height.Matrix
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# The dual-augmented height of an adelic matrix

Let `K` be a number field. The **dual-augmented height** of `g ∈ GL_ι(𝔸_K)` is the height
`TauCeti.GlobalNumberFields.adelicTupleHeight` of the tuple of the entries of `g` and of `g⁻¹`. In
positive rank it is

`∏_w (∑ |g_{ij}|_w ^ 2 + ∑ |(g⁻¹)_{ij}|_w ^ 2) ^ (mult w / 2)
  * ∏_v max (|g_{ij}|_v, |(g⁻¹)_{ij}|_v)`,

over the infinite places `w` and the finite places `v`
(`Matrix.GeneralLinearGroup.dualAugmentedHeight_eq`): the product of the local norms of the block
matrix `diag(g, (g⁻¹)ᵀ)`, the Hilbert–Schmidt norm to the power `[K_w : ℝ]` at `w` and the largest
normalised absolute value of an entry at `v`. In rank zero it is `1`, although the Hilbert–Schmidt
norm of the empty matrix is `0`.

## Main definitions

* `Matrix.GeneralLinearGroup.dualAugmentedHeight`: the dual-augmented height.

## Main results

* `Matrix.GeneralLinearGroup.dualAugmentedHeight_mul_le`: the height is submultiplicative.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_inv`: it is invariant under inversion.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_inverseTranspose`: it is invariant under
  `g ↦ (g⁻¹)ᵀ`.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_conj_le`: the height of `k * g * k⁻¹` is at most
  the height of `g` times the square of the height of `k`.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_le_of_map_snd_eq_one`: replacing the finite
  component by `1` does not increase the height.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_mul_of_integral`: it is unchanged under right
  multiplication by a matrix that is `1` at the infinite places and integral, with integral inverse,
  at the finite places.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_one`: the identity of `GL_ι` with `ι` nonempty has
  height `√(2 * card ι) ^ [K : ℚ]`.
* `Matrix.GeneralLinearGroup.norm_entriesAndInv_fst_le`: the entries of `g` and `g⁻¹` at an infinite
  place are at most the height of `g`.
* `Matrix.GeneralLinearGroup.exists_dualAugmentedHeight_leftCornerGL_zero_le`: the height of
  `[[x, 0], [0, 1]]` is at most a constant times the height of `x`.
* `Matrix.GeneralLinearGroup.exists_row_eq_hasModerateGrowth_dualAugmentedHeight`: nonzero vectors
  over `K` are rows of invertible matrices over `K` whose height is bounded by a power of the affine
  height of the vector.
* `Matrix.GeneralLinearGroup.hasModerateGrowth_ideleNorm_det_rpow`: every real power of
  `|det g|` is bounded by a multiple of a power of the height of `g`, and
  `Matrix.GeneralLinearGroup.exists_forall_ideleNorm_det_rpow_le`: this is uniform for exponents in
  a bounded interval.
* `Matrix.GeneralLinearGroup.exists_dualAugmentedHeight_transvectionUnit_le`: elementary matrices
  with parameter in a compact set of adeles have bounded height.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §13, p. 70, which
  uses the height of an adelic matrix over `ℚ`.
-/

public section

open Function Height IsDedekindDomain NumberField TauCeti TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **dual-augmented height** of an invertible adelic matrix: the height of the tuple of its
entries and the entries of its inverse. -/
noncomputable def dualAugmentedHeight (g : GL ι 𝔸[K]) : ℝ := adelicTupleHeight g.entriesAndInv

theorem dualAugmentedHeight_def (g : GL ι 𝔸[K]) :
    dualAugmentedHeight g = adelicTupleHeight g.entriesAndInv := (rfl)

/-- The tuple of entries of the component of `g` at an infinite place. -/
theorem entriesAndInv_map_infiniteProj (g : GL ι 𝔸[K]) (w : InfinitePlace K) :
    (map (AdeleRing.infiniteProj K w : 𝔸[K] →+* w.Completion) g).entriesAndInv =
      fun s ↦ (g.entriesAndInv s).1 w := by
  rw [entriesAndInv_map]
  exact funext fun s ↦ AdeleRing.infiniteProj_apply w _

/-- The tuple of entries of the component of `g` at a finite place. -/
theorem entriesAndInv_map_proj (g : GL ι 𝔸[K]) (v : HeightOneSpectrum (𝓞 K)) :
    (map (AdeleRing.proj K v : 𝔸[K] →+* v.adicCompletion K) g).entriesAndInv =
      fun s ↦ (g.entriesAndInv s).2 v := by
  rw [entriesAndInv_map]
  exact funext fun s ↦ AdeleRing.proj_apply v _

theorem one_le_dualAugmentedHeight (g : GL ι 𝔸[K]) : 1 ≤ dualAugmentedHeight g :=
  one_le_adelicTupleHeight _

theorem dualAugmentedHeight_pos (g : GL ι 𝔸[K]) : 0 < dualAugmentedHeight g :=
  adelicTupleHeight_pos _

@[simp]
theorem abs_dualAugmentedHeight (g : GL ι 𝔸[K]) : |dualAugmentedHeight g| = dualAugmentedHeight g :=
  abs_of_pos (dualAugmentedHeight_pos g)

@[fun_prop]
theorem continuous_dualAugmentedHeight : Continuous (dualAugmentedHeight : GL ι 𝔸[K] → ℝ) :=
  continuous_adelicTupleHeight.comp continuous_entriesAndInv

/-- **The dual-augmented height is invariant under inversion.** -/
@[simp]
theorem dualAugmentedHeight_inv (g : GL ι 𝔸[K]) :
    dualAugmentedHeight g⁻¹ = dualAugmentedHeight g := by
  rw [dualAugmentedHeight, entriesAndInv_inv, adelicTupleHeight_comp_equiv, dualAugmentedHeight]

/-- **The dual-augmented height is invariant under the inverse transpose.** -/
@[simp]
theorem dualAugmentedHeight_inverseTranspose (g : GL ι 𝔸[K]) :
    dualAugmentedHeight (inverseTranspose g) = dualAugmentedHeight g := by
  have h : (inverseTranspose g).entriesAndInv = g.entriesAndInv ∘
      ((Equiv.prodComm ι ι).sumCongr (Equiv.prodComm ι ι)).trans (Equiv.sumComm _ _) := by
    ext (p | p)
    · simp [coe_inverseTranspose]
    · rw [entriesAndInv_inr, coe_inv_inverseTranspose]
      simp
  rw [dualAugmentedHeight, h, adelicTupleHeight_comp_equiv, dualAugmentedHeight]

/-- If the finite component of `g` is `1`, the local factors of the height of `g` at the finite
places are `1`. -/
theorem supLocalHeight_entriesAndInv_of_map_snd_eq_one {g : GL ι 𝔸[K]}
    (hg : map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) g = 1) (v : HeightOneSpectrum (𝓞 K)) :
    supLocalHeight (fun s ↦ (g.entriesAndInv s).2 v) = 1 := by
  have h : (fun s ↦ (g.entriesAndInv s).2 v) =
      (map (FiniteAdeleRing.proj K v : 𝔸ᶠ[K] →+* v.adicCompletion K)
        (map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) g)).entriesAndInv := by
    simp only [entriesAndInv_map, funext_iff, Function.comp_apply, RingHom.coe_snd, RingHom.coe_coe,
      FiniteAdeleRing.proj_apply, implies_true]
  rw [h, hg, map_one, supLocalHeight_entriesAndInv_one]

/-- **Replacing the finite component by `1` does not increase the height**: every local factor
of the height is at least `1`. -/
theorem dualAugmentedHeight_le_of_map_snd_eq_one {g h : GL ι 𝔸[K]}
    (hinf : map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]) g =
      map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]) h)
    (hfin : map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) g = 1) :
    dualAugmentedHeight g ≤ dualAugmentedHeight h := by
  have hi s : (g.entriesAndInv s).1 = (h.entriesAndInv s).1 := by
    simpa only [entriesAndInv_map, Function.comp_apply, RingHom.coe_fst] using
      congrFun (congrArg entriesAndInv hinf) s
  simp only [dualAugmentedHeight, adelicTupleHeight_def, hi,
    supLocalHeight_entriesAndInv_of_map_snd_eq_one hfin, finprod_one, mul_one]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (euclideanLocalHeight_pos _).le _)
    (one_le_finprod fun _ ↦ one_le_supLocalHeight _)

/-- **The dual-augmented height is submultiplicative.** -/
theorem dualAugmentedHeight_mul_le (g h : GL ι 𝔸[K]) :
    dualAugmentedHeight (g * h) ≤ dualAugmentedHeight g * dualAugmentedHeight h := by
  have hsupp (x : GL ι 𝔸[K]) := hasFiniteMulSupport_supLocalHeight fun s ↦ (x.entriesAndInv s).2
  rw [dualAugmentedHeight, dualAugmentedHeight, dualAugmentedHeight,
    adelicTupleHeight_def g.entriesAndInv, adelicTupleHeight_def h.entriesAndInv]
  refine adelicTupleHeight_le_mul (hsupp g) (hsupp h) (fun w ↦ ?_) fun v ↦ ?_
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (euclideanLocalHeight_pos _).le ?_ _
    simp only [← entriesAndInv_map_infiniteProj, map_mul]
    exact euclideanLocalHeight_entriesAndInv_mul_le _ _
  · simp only [← entriesAndInv_map_proj, map_mul]
    exact supLocalHeight_entriesAndInv_mul_le _ _

/-- **The dual-augmented height is right invariant under integral matrices**: it is unchanged under
right multiplication by a matrix `u` that is `1` at every infinite place and such that `u` and `u⁻¹`
have integral entries at every finite place. -/
theorem dualAugmentedHeight_mul_of_integral (g : GL ι 𝔸[K]) {u : GL ι 𝔸[K]}
    (hinf : ∀ w : InfinitePlace K,
      map (AdeleRing.infiniteProj K w : 𝔸[K] →+* w.Completion) u = 1)
    (hfin : ∀ (v : HeightOneSpectrum (𝓞 K)) s,
      (u.entriesAndInv s).2 v ∈ v.adicCompletionIntegers K) :
    dualAugmentedHeight (g * u) = dualAugmentedHeight g := by
  rw [dualAugmentedHeight, dualAugmentedHeight, adelicTupleHeight_def, adelicTupleHeight_def]
  simp only [← entriesAndInv_map_infiniteProj, ← entriesAndInv_map_proj, map_mul, hinf, mul_one]
  refine congrArg _ (finprod_congr fun v ↦ supLocalHeight_entriesAndInv_mul_of_eq_one _ ?_)
  rw [entriesAndInv_map_proj]
  exact supLocalHeight_eq_one_iff_mem_adicCompletionIntegers.2 (hfin v)

/-- The height of the empty matrix is `1`. -/
@[simp]
theorem dualAugmentedHeight_of_isEmpty [IsEmpty ι] (g : GL ι 𝔸[K]) : dualAugmentedHeight g = 1 :=
  adelicTupleHeight_of_isEmpty _

/-- **The defining formula of the dual-augmented height in positive rank**: the product over the
infinite places `w` of the Hilbert–Schmidt norm of `diag(g_w, (g_w⁻¹)ᵀ)` to the power `[K_w : ℝ]`
and over the finite places of the largest absolute value of an entry of `g_v` or `g_v⁻¹`. -/
theorem dualAugmentedHeight_eq [Nonempty ι] (g : GL ι 𝔸[K]) :
    dualAugmentedHeight g =
      (∏ w : InfinitePlace K, √(∑ s, ‖(g.entriesAndInv s).1 w‖ ^ 2) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖fun s ↦ (g.entriesAndInv s).2 v‖ := by
  rw [dualAugmentedHeight, adelicTupleHeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← entriesAndInv_map_infiniteProj, euclideanLocalHeight_entriesAndInv,
      entriesAndInv_map_infiniteProj]
  · refine finprod_congr fun v ↦ ?_
    rw [← entriesAndInv_map_proj, supLocalHeight_entriesAndInv]

/-- The identity matrix of positive rank has height `√(2 * card ι) ^ [K : ℚ]`. -/
@[simp]
theorem dualAugmentedHeight_one [Nonempty ι] :
    dualAugmentedHeight (1 : GL ι 𝔸[K]) = √(2 * Fintype.card ι) ^ Module.finrank ℚ K := by
  rw [dualAugmentedHeight, adelicTupleHeight_def]
  simp only [← entriesAndInv_map_infiniteProj, ← entriesAndInv_map_proj, map_one,
    supLocalHeight_entriesAndInv_one, euclideanLocalHeight_entriesAndInv_one, finprod_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

/-- The height of a conjugate `k g k⁻¹`: the loss is the square of the height of `k`. -/
theorem dualAugmentedHeight_conj_le (k g : GL ι 𝔸[K]) :
    dualAugmentedHeight (k * g * k⁻¹) ≤
      dualAugmentedHeight k * dualAugmentedHeight g * dualAugmentedHeight k := by
  refine (dualAugmentedHeight_mul_le _ _).trans ?_
  rw [dualAugmentedHeight_inv]
  exact mul_le_mul_of_nonneg_right (dualAugmentedHeight_mul_le _ _) (dualAugmentedHeight_pos k).le

/-- The entries of `g` and of `g⁻¹` at an infinite place are at most the height of `g`. -/
theorem norm_entriesAndInv_fst_le (g : GL ι 𝔸[K]) (s : (ι × ι) ⊕ (ι × ι)) (w : InfinitePlace K) :
    ‖(g.entriesAndInv s).1 w‖ ≤ dualAugmentedHeight g :=
  (norm_apply_le_euclideanLocalHeight (fun s ↦ (g.entriesAndInv s).1 w) s).trans
    (euclideanLocalHeight_le_adelicTupleHeight g.entriesAndInv w)

variable (K) in
/-- The height of the corner matrix `[[x, 0], [0, 1]]` is at most a constant times the height of
`x`. -/
theorem exists_dualAugmentedHeight_leftCornerGL_zero_le (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : GL (Fin n) 𝔸[K],
      dualAugmentedHeight (leftCornerGL x 0) ≤ C * dualAugmentedHeight x := by
  -- the entries of `[[x, 0], [0, 1]]` and of its inverse are polynomials of degree at most `1`
  let q (i j : Fin (n + 1)) (f : Fin n → Fin n → (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
      MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) K :=
    Fin.lastCases (if j = Fin.last n then 1 else 0)
      (fun i ↦ Fin.lastCases 0 (fun j ↦ MvPolynomial.X (f i j)) j) i
  have hq (i j f) : (q i j f).totalDegree ≤ 1 := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [q]
  obtain ⟨C, hC, h⟩ := exists_adelicTupleHeight_aeval_le (K := K) (N := 1)
    (p := Sum.elim (fun s : Fin (n + 1) × Fin (n + 1) ↦ q s.1 s.2 fun i j ↦ .inl (i, j))
      (fun s : Fin (n + 1) × Fin (n + 1) ↦ q s.1 s.2 fun i j ↦ .inr (i, j)))
    (by rintro (s | s) <;> exact hq _ _ _)
  refine ⟨C, hC, fun x ↦ ?_⟩
  rw [dualAugmentedHeight_def, dualAugmentedHeight_def]
  convert h x.entriesAndInv using 2
  · ext1 s
    rcases s with ⟨i, j⟩ | ⟨i, j⟩ <;>
    · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [q, Fin.castSucc_ne_last]
  · rw [pow_one]

variable (K) in
/-- **Completing a row with controlled adelic height.** The nonzero vectors `ξ` over `K` are the
`i`-th rows of invertible matrices `s ξ` over `K` whose dual-augmented height, over the adeles, is
bounded by a power of the affine height of `ξ`. -/
theorem exists_row_eq_hasModerateGrowth_dualAugmentedHeight (i : ι) :
    ∃ s : {ξ : ι → K // ξ ≠ 0} → GL ι K, (∀ ξ, (s ξ).val.row i = ξ) ∧
      HasModerateGrowth (fun ξ ↦ mulHeightAff ξ.val)
        fun ξ ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (s ξ)) := by
  choose s hs hh using fun ξ : {ξ : ι → K // ξ ≠ 0} ↦
    exists_row_eq_mulHeight₁_entriesAndInv_le ξ.property i
  obtain ⟨C, hC, h⟩ := exists_adelicTupleHeight_algebraMap_le K ((ι × ι) ⊕ (ι × ι))
  refine ⟨s, hs, (HasModerateGrowth.iff_nat fun ξ ↦ one_le_mulHeightAff _).2
    ⟨C, 2 * Fintype.card ((ι × ι) ⊕ (ι × ι)), fun ξ ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, abs_dualAugmentedHeight, dualAugmentedHeight_def, entriesAndInv_map]
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
  refine (mulHeightAff_le_prod_mulHeight₁ _).trans ?_
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ mulHeight₁_nonneg _) fun s _ ↦ hh ξ s).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, pow_mul]

/-- **Every real power of `|det g|` has moderate growth** in `g ∈ GL_ι(𝔸_K)`: it is at most a
multiple of a power of the height of `g`. -/
theorem hasModerateGrowth_ideleNorm_det_rpow (r : ℝ) :
    HasModerateGrowth (dualAugmentedHeight : GL ι 𝔸[K] → ℝ)
      fun g ↦ ((ideleNorm (det g) : ℝ≥0) : ℝ) ^ r := by
  have h0 (g : GL ι 𝔸[K]) : 0 ≤ dualAugmentedHeight g := (dualAugmentedHeight_pos g).le
  -- the determinant is a polynomial in the entries
  have h1 : HasModerateGrowth (dualAugmentedHeight : GL ι 𝔸[K] → ℝ)
      fun g ↦ ((ideleNorm (det g) : ℝ≥0) : ℝ) := by
    let p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) K :=
      MvPolynomial.rename Sum.inl (Matrix.mvPolynomialX ι ι K).det
    obtain ⟨C, -, hC⟩ := exists_adelicTupleHeight_aeval_le (κ := Unit) (p := fun _ ↦ p)
      fun _ ↦ le_rfl
    refine (HasModerateGrowth.iff_nat one_le_dualAugmentedHeight).2 ⟨C, p.totalDegree, fun g ↦ ?_⟩
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    refine (coe_ideleNorm_le_adelicTupleHeight (i := ()) ?_).trans (hC g.entriesAndInv)
    have he : g.entriesAndInv ∘ Sum.inl = fun p ↦ (g : Matrix ι ι 𝔸[K]) p.1 p.2 :=
      funext (entriesAndInv_inl g)
    rw [MvPolynomial.aeval_rename, he, AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval,
      val_det_apply]
  obtain hr | hr := le_total 0 r
  · exact h1.rpow_const h0 hr
  · have h2 := (h1.comp (φ := fun g ↦ g⁻¹) (F := dualAugmentedHeight)
      (by simpa only [Function.comp_def, dualAugmentedHeight_inv] using .height h0) h0).rpow_const
        h0 (neg_nonneg.2 hr)
    exact h2.of_norm_le fun g ↦ by simp [Real.rpow_neg, Real.inv_rpow]

variable (K ι) in
/-- The powers `|det g| ^ r` with `r` in a bounded interval are at most `C H(g) ^ N`, with the same
`C` and `N` for all `r`, where `H(g)` is the height of `g`. -/
theorem exists_forall_ideleNorm_det_rpow_le (a b : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ g : GL ι 𝔸[K],
      ((ideleNorm (det g) : ℝ≥0) : ℝ) ^ r ≤ C * dualAugmentedHeight g ^ N := by
  obtain ⟨C, N, hC, h⟩ := ((hasModerateGrowth_ideleNorm_det_rpow (ι := ι) (K := K) a).add
    (hasModerateGrowth_ideleNorm_det_rpow b) one_le_dualAugmentedHeight).exists_nonneg_nat
      one_le_dualAugmentedHeight
  exact ⟨C, N, hC, fun r hr g ↦ (Real.rpow_le_rpow_add_rpow_of_mem_Icc
    (coe_ideleNorm_pos _) hr).trans ((Real.le_norm_self _).trans (h g))⟩

variable (ι) in
/-- The elementary matrices with parameter in a compact set of adeles have bounded height. -/
theorem exists_dualAugmentedHeight_transvectionUnit_le {S : Set 𝔸[K]} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a b : ι} (hab : a ≠ b), ∀ t ∈ S,
      dualAugmentedHeight (transvectionUnit hab t) ≤ B := by
  have h (p : {p : ι × ι // p.1 ≠ p.2}) : ∃ B : ℝ, ∀ t ∈ S,
      dualAugmentedHeight (transvectionUnit p.property t) ≤ B := by
    obtain ⟨B, hB⟩ := hS.bddAbove_image
      (continuous_dualAugmentedHeight.comp (continuous_transvectionUnit p.property)).continuousOn
    exact ⟨B, fun t ht ↦ hB ⟨t, ht, rfl⟩⟩
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.bddAbove_range B
  exact ⟨max M 0, le_max_right _ _, fun {a b} hab t ht ↦
    (hB ⟨(a, b), hab⟩ t ht).trans ((hM ⟨_, rfl⟩).trans (le_max_left _ _))⟩

end Matrix.GeneralLinearGroup
