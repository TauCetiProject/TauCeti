/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# Jacobians in coarea coordinates

An invertible linear change of coordinates into a Euclidean product identifies the fibers of
its first coordinate with the second factor. The coarea Jacobian of the first coordinate times
the volume Jacobian of the inverse chart equals the area Jacobian of that fiber parametrization.
This identity is the linear algebra needed to compare change of variables with the area formula
on fibers in the coarea formula; see Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition, §3.4.2.

The second identity compares coarea Jacobians in a parametrization. If `A : U → V` parametrizes a
subspace and `L : V → F` vanishes on its orthogonal complement, then
`J(L†) J(A) = J((L ∘ A)†) J(A|_{ker (L ∘ A)})`. It is the linear algebra in the coarea formula on
rectifiable sets; see Federer, *Geometric Measure Theory*, 3.2.22.

## Main declarations

* `ContinuousLinearEquiv.normDet_adjoint_fst_mul_normDet_symm`: the identity in coarea coordinates.
* `LinearMap.exists_continuousLinearEquiv_withLp_prod_ker`: coarea coordinates
  `U ≃ F × ker B` with first coordinate a given surjective linear map `B`.
* `LinearMap.normDet_adjoint_mul_normDet`: the identity for a parametrized subspace.
-/

public section

open scoped RealInnerProductSpace

namespace ContinuousLinearEquiv

variable {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ K]

/-- In chart coordinates, `e ∘ C` is lower triangular with identity on the fiber block, so its
determinant is that of `L ∘ L†`, where `L` is the first coordinate of `e`. -/
private lemma det_comp_coprod_adjoint_fst (e : E ≃L[ℝ] WithLp 2 (F × K)) :
    (e.toLinearMap ∘ₗ (((WithLp.fstₗ 2 ℝ F K) ∘ₗ e.toLinearMap).adjoint.coprod
      (e.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (F × K)).symm.toLinearMap ∘ₗ
        LinearMap.inr ℝ F K) ∘ₗ (WithLp.linearEquiv 2 ℝ (F × K)).toLinearMap)).det =
      (((WithLp.fstₗ 2 ℝ F K) ∘ₗ e.toLinearMap) ∘ₗ
        ((WithLp.fstₗ 2 ℝ F K) ∘ₗ e.toLinearMap).adjoint).det := by
  classical
  let P := WithLp.linearEquiv 2 ℝ (F × K)
  let L := (WithLp.fstₗ 2 ℝ F K) ∘ₗ e.toLinearMap
  let B := e.symm.toLinearMap ∘ₗ P.symm.toLinearMap ∘ₗ LinearMap.inr ℝ F K
  let C := L.adjoint.coprod B ∘ₗ P.toLinearMap
  let bF := stdOrthonormalBasis ℝ F
  let bK := stdOrthonormalBasis ℝ K
  let D := (P.toLinearMap ∘ₗ e.toLinearMap ∘ₗ L.adjoint)
  let T := (P.toLinearMap ∘ₗ e.toLinearMap ∘ₗ C) ∘ₗ P.symm.toLinearMap
  have hmatrix : T.toMatrix (bF.toBasis.prod bK.toBasis) (bF.toBasis.prod bK.toBasis) =
      Matrix.fromBlocks ((L ∘ₗ L.adjoint).toMatrix bF.toBasis bF.toBasis) 0
        ((LinearMap.snd ℝ F K ∘ₗ D).toMatrix bF.toBasis bK.toBasis) 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, T, D, L, B, C, P, Matrix.one_apply]
  have hT : e.toLinearMap ∘ₗ C = P.symm.conj T := by ext; simp [T, P]
  rw [hT, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
    ← LinearMap.det_toMatrix (bF.toBasis.prod bK.toBasis), hmatrix,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, LinearMap.det_toMatrix]

/-- The Jacobian identity for coarea coordinates: the coarea Jacobian of the first coordinate,
multiplied by the volume Jacobian of the inverse chart, is the area Jacobian along the fibers. -/
theorem normDet_adjoint_fst_mul_normDet_symm
    (e : E ≃L[ℝ] WithLp 2 (F × K)) :
    ((WithLp.fstₗ 2 ℝ F K) ∘ₗ e.toLinearMap).adjoint.normDet * e.symm.toLinearMap.normDet =
      (e.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (F × K)).symm.toLinearMap ∘ₗ
        LinearMap.inr ℝ F K).normDet := by
  classical
  let P := WithLp.linearEquiv 2 ℝ (F × K)
  let L := (WithLp.fstₗ 2 ℝ F K) ∘ₗ e.toLinearMap
  let B := e.symm.toLinearMap ∘ₗ P.symm.toLinearMap ∘ₗ LinearMap.inr ℝ F K
  let C := L.adjoint.coprod B ∘ₗ P.toLinearMap
  have hLB : L ∘ₗ B = 0 := by ext; simp [L, B, P]
  have horth (x : F) (y : K) : ⟪L.adjoint x, B y⟫ = 0 := by
    rw [LinearMap.adjoint_inner_left]
    have := LinearMap.congr_fun hLB y
    simpa using congrArg (fun z => ⟪x, z⟫) this
  have hC : C.normDet = L.adjoint.normDet * B.normDet :=
    LinearMap.normDet_coprod_of_orthogonal L.adjoint B horth
  have hdet : (e.toLinearMap ∘ₗ C).det = (L ∘ₗ L.adjoint).det := det_comp_coprod_adjoint_fst e
  have heC : (e.toLinearMap ∘ₗ C).normDet = L.adjoint.normDet ^ 2 := by
    have hL := L.adjoint.normDet_sq
    simp only [RCLike.ofReal_real_eq_id, id_eq, LinearMap.adjoint_adjoint] at hL
    rw [LinearMap.normDet_eq_abs_det, hdet, ← hL, abs_of_nonneg (sq_nonneg _)]
  have hmul := LinearMap.normDet_comp_of_finrank_eq C e.toLinearMap e.toLinearEquiv.finrank_eq.symm
  have hinv := LinearMap.normDet_comp_of_finrank_eq e.toLinearMap e.symm.toLinearMap
    e.toLinearEquiv.finrank_eq
  have hsurj : Function.Surjective L := by
    intro y
    exact ⟨e.symm (WithLp.toLp 2 (y, 0)), by simp [L]⟩
  have hpos : 0 < L.adjoint.normDet := lt_of_le_of_ne L.adjoint.normDet_nonneg
    (Ne.symm fun h => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h)
      (by
        rw [← LinearMap.orthogonal_range, LinearMap.range_eq_top.mpr hsurj,
          Submodule.top_orthogonal_eq_bot]))
  have hcomp : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by ext; simp
  rw [hcomp, LinearMap.normDet_id] at hinv
  rw [heC, hC] at hmul
  have hcancel : L.adjoint.normDet = e.toLinearMap.normDet * B.normDet := by
    apply mul_left_cancel₀ hpos.ne'
    nlinarith [hmul]
  have hresult : L.adjoint.normDet * e.symm.toLinearMap.normDet = B.normDet := by
    rw [hcancel]
    calc
      e.toLinearMap.normDet * B.normDet * e.symm.toLinearMap.normDet =
          (e.symm.toLinearMap.normDet * e.toLinearMap.normDet) * B.normDet := by ring
      _ = B.normDet := by rw [← hinv, one_mul]
  exact hresult

end ContinuousLinearEquiv

namespace LinearMap

variable {U V F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- For a surjective linear map `B : U → F` there are coarea coordinates `U ≃ F × ker B`: an
equivalence whose first coordinate is `B` and whose inverse restricts to the inclusion on the fibre
`ker B`. -/
theorem exists_continuousLinearEquiv_withLp_prod_ker (B : U →ₗ[ℝ] F) (hB : Function.Surjective B) :
    ∃ e : U ≃L[ℝ] WithLp 2 (F × ker B), (∀ u, (e u).fst = B u) ∧
      ∀ v : ker B, e.symm (WithLp.toLp 2 (0, v)) = v := by
  let e := ((B.equivProdOfSurjectiveOfIsCompl (ker B).orthogonalProjectionOnto.toLinearMap
    (range_eq_top.2 hB)
    (range_eq_top.2 fun v ↦ ⟨v, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v⟩)
    (by simpa using (ker B).isCompl_orthogonal)).trans
      (WithLp.linearEquiv 2 ℝ (F × ker B)).symm).toContinuousLinearEquiv
  have he (u : U) : e u = WithLp.toLp 2 (B u, (ker B).orthogonalProjectionOnto u) := by
    simp [e]
  refine ⟨e, fun u ↦ congrArg WithLp.fst (he u), fun v ↦ ?_⟩
  rw [ContinuousLinearEquiv.symm_apply_eq, he, mem_ker.1 v.property,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
/-- Restricting the codomain of `A` to its range does not change the Jacobian of `A ∘ f`. -/
private lemma normDet_comp_eq_of_coe_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {A : U →ₗ[ℝ] V} {A' : U →ₗ[ℝ] range A} (hA' : ∀ u, (A' u : V) = A u)
    (f : X →ₗ[ℝ] U) : (A' ∘ₗ f).normDet = (A ∘ₗ f).normDet := by
  rw [← normDet_codRestrict (p := range A) (f := A ∘ₗ f) fun x ↦ mem_range_self A (f x)]
  exact congrArg normDet (LinearMap.ext fun x ↦ Subtype.ext (hA' (f x)))

/-- The main case of `LinearMap.normDet_adjoint_mul_normDet`, with `A` injective and `L ∘ A` onto.

Let `e : U ≃ F × ker (L ∘ A)` be coarea coordinates for `L ∘ A`. Precomposed with the inverse of
`A : U ≃ range A` they are coarea coordinates for the restriction of `L` to `range A`. The
identity `ContinuousLinearEquiv.normDet_adjoint_fst_mul_normDet_symm` for the two charts reads
`J((L ∘ A)†) J(e⁻¹) = 1` and `J(L†) (J(A) J(e⁻¹)) = J(A|_{ker (L ∘ A)})`, and eliminating
`J(e⁻¹)` gives the claim. -/
private lemma normDet_adjoint_mul_normDet_of_surjective {A : U →ₗ[ℝ] V} {L : V →ₗ[ℝ] F}
    (hL : (range A)ᗮ ≤ ker L) (hA : ker A = ⊥) (hB : Function.Surjective (L ∘ₗ A)) :
    L.adjoint.normDet * A.normDet =
      (L ∘ₗ A).adjoint.normDet * (A ∘ₗ (ker (L ∘ₗ A)).subtype).normDet := by
  obtain ⟨e, he, hsymm⟩ := exists_continuousLinearEquiv_withLp_prod_ker (L ∘ₗ A) hB
  let P := range A
  let K := ker (L ∘ₗ A)
  let A' : U ≃L[ℝ] P := (LinearEquiv.ofInjective A (ker_eq_bot.1 hA)).toContinuousLinearEquiv
  have hA' (u : U) : (A' u : V) = A u := by
    simp only [A', LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofInjective_apply]
  -- the fibre `K` in the chart `e`
  let ι := (WithLp.linearEquiv 2 ℝ (F × K)).symm.toLinearMap ∘ₗ inr ℝ F K
  have hι : e.symm.toLinearMap ∘ₗ ι = K.subtype := by
    ext v
    simpa [ι] using hsymm v
  -- the identity for the chart `e` of `U`
  have hU : (L ∘ₗ A).adjoint.normDet * e.symm.toLinearMap.normDet = 1 := by
    have h1 : WithLp.fstₗ 2 ℝ F K ∘ₗ e.toLinearMap = L ∘ₗ A := by
      ext u
      simpa using he u
    have h := e.normDet_adjoint_fst_mul_normDet_symm
    rwa [h1, hι, normDet_subtype] at h
  -- the identity for the chart `e ∘ A'⁻¹` of `range A`
  have hP : L.adjoint.normDet * (A.normDet * e.symm.toLinearMap.normDet) =
      (A ∘ₗ K.subtype).normDet := by
    have hfst : WithLp.fstₗ 2 ℝ F K ∘ₗ (A'.symm.trans e).toLinearMap = L ∘ₗ P.subtype := by
      ext p
      obtain ⟨u, rfl⟩ := A'.surjective p
      simpa [hA'] using he u
    have hinv : (A'.symm.trans e).symm.toLinearMap = A'.toLinearMap ∘ₗ e.symm.toLinearMap := by
      ext v
      simp
    have hJ : (A'.toLinearMap ∘ₗ e.symm.toLinearMap).normDet =
        A.normDet * e.symm.toLinearMap.normDet := by
      rw [normDet_comp_of_finrank_eq _ _ e.symm.toLinearEquiv.finrank_eq]
      simpa only [comp_id] using
        congrArg (· * e.symm.toLinearMap.normDet) (normDet_comp_eq_of_coe_eq hA' id)
    have hfib : ((A'.toLinearMap ∘ₗ e.symm.toLinearMap) ∘ₗ ι).normDet =
        (A ∘ₗ K.subtype).normDet := by
      rw [comp_assoc, hι, normDet_comp_eq_of_coe_eq hA']
    have h := (A'.symm.trans e).normDet_adjoint_fst_mul_normDet_symm
    rwa [hfst, normDet_adjoint_comp_subtype_of_orthogonal_le_ker L hL, hinv, hJ, hfib] at h
  calc L.adjoint.normDet * A.normDet
      = L.adjoint.normDet * A.normDet *
          ((L ∘ₗ A).adjoint.normDet * e.symm.toLinearMap.normDet) := by rw [hU, mul_one]
    _ = (L ∘ₗ A).adjoint.normDet *
          (L.adjoint.normDet * (A.normDet * e.symm.toLinearMap.normDet)) := by ring
    _ = (L ∘ₗ A).adjoint.normDet * (A ∘ₗ K.subtype).normDet := by rw [hP]

/-- **Coarea Jacobians in a parametrization.** Let `A : U → V` be linear and let `L : V → F` vanish
on the orthogonal complement of the range of `A`. The coarea Jacobian of `L` times the area
Jacobian of `A` is the coarea Jacobian of `L ∘ A` times the area Jacobian of the restriction of `A`
to the kernel of `L ∘ A`. -/
theorem normDet_adjoint_mul_normDet (A : U →ₗ[ℝ] V) (L : V →ₗ[ℝ] F)
    (hL : (range A)ᗮ ≤ ker L) :
    L.adjoint.normDet * A.normDet =
      (L ∘ₗ A).adjoint.normDet * (A ∘ₗ (ker (L ∘ₗ A)).subtype).normDet := by
  by_cases hA : ker A = ⊥
  swap
  · have h : ker (A ∘ₗ (ker (L ∘ₗ A)).subtype) ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
      have hu' : A u = 0 := mem_ker.1 hu
      refine (Submodule.ne_bot_iff _).2 ⟨⟨u, by simp [hu']⟩, by simp [hu'], ?_⟩
      simpa using hu0
    rw [normDet_eq_zero_iff_ker_ne_bot.2 hA, normDet_eq_zero_iff_ker_ne_bot.2 h, mul_zero, mul_zero]
  -- `L` and `L ∘ A` have the same range, since `L` vanishes on `(range A)ᗮ`.
  by_cases hB : Function.Surjective (L ∘ₗ A)
  swap
  · have hLs : ¬Function.Surjective L := fun hLs ↦ hB fun y ↦ by
      obtain ⟨v, rfl⟩ := hLs y
      obtain ⟨p, ⟨u, rfl⟩, q, hq, rfl⟩ := (Submodule.exists_add_mem_mem_orthogonal (K := range A) v)
      exact ⟨u, by simp [mem_ker.1 (hL hq)]⟩
    rw [normDet_adjoint_eq_zero_iff.2 hB, normDet_adjoint_eq_zero_iff.2 hLs, zero_mul, zero_mul]
  exact normDet_adjoint_mul_normDet_of_surjective hL hA hB

end LinearMap
