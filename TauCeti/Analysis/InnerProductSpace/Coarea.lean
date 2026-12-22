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
* `LinearMap.exists_continuousLinearEquiv_withLp_prod_ker`: a surjective linear map and the
  orthogonal projection onto its kernel form a system of coarea coordinates.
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

/-- A surjective linear map `B : U → F`, together with the orthogonal projection onto its kernel,
is a system of coarea coordinates `U ≃ F × ker B`. The first coordinate is `B`, and the inverse
restricts to the inclusion on the fibre `ker B`. -/
theorem exists_continuousLinearEquiv_withLp_prod_ker (B : U →ₗ[ℝ] F) (hB : Function.Surjective B) :
    ∃ e : U ≃L[ℝ] WithLp 2 (F × ker B), (∀ u, (e u).fst = B u) ∧
      ∀ v : ker B, e.symm (WithLp.toLp 2 (0, v)) = v := by
  let T : U →ₗ[ℝ] WithLp 2 (F × ker B) :=
    (WithLp.linearEquiv 2 ℝ (F × ker B)).symm.toLinearMap ∘ₗ
      B.prod (ker B).orthogonalProjectionOnto.toLinearMap
  have hTker (v : ker B) : T v = WithLp.toLp 2 (0, v) := by
    simp [T]
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun u hu ↦ ?_
    have hBu : B u = 0 := by simpa [T] using congrArg WithLp.fst hu
    have h := hTker ⟨u, hBu⟩
    have h' : (⟨u, hBu⟩ : ker B) = 0 := by simpa [hu] using congrArg WithLp.snd h.symm
    simpa using congrArg Subtype.val h'
  have hrank : Module.finrank ℝ U = Module.finrank ℝ (WithLp 2 (F × ker B)) := by
    rw [(WithLp.linearEquiv 2 ℝ (F × ker B)).finrank_eq, Module.finrank_prod,
      ← B.finrank_range_add_finrank_ker, range_eq_top.2 hB, finrank_top]
  let e := (LinearEquiv.ofInjectiveOfFinrankEq T hinj hrank).toContinuousLinearEquiv
  have he (u : U) : e u = T u :=
    LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq T hinj hrank) u
  refine ⟨e, fun u ↦ by simp [he, T], fun v ↦ ?_⟩
  rw [ContinuousLinearEquiv.symm_apply_eq, he, hTker]

/-- If `L` vanishes on the orthogonal complement of `P`, then restricting `L` to `P` does not change
its coarea Jacobian. -/
theorem normDet_adjoint_comp_subtype_of_orthogonal_le_ker (L : V →ₗ[ℝ] F) {P : Submodule ℝ V}
    (hL : Pᗮ ≤ ker L) : (L ∘ₗ P.subtype).adjoint.normDet = L.adjoint.normDet := by
  have hmem (y : F) : L.adjoint y ∈ P := by
    rw [← P.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro v hv
    rw [adjoint_inner_right, mem_ker.1 (hL hv), inner_zero_left]
  rw [← normDet_codRestrict hmem]
  congr 1
  rw [eq_comm, eq_adjoint_iff]
  intro y w
  simp [adjoint_inner_left]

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
      have hu' : A u = 0 := hu
      refine (Submodule.ne_bot_iff _).2 ⟨⟨u, by simp [hu']⟩, by simp [hu'], ?_⟩
      simpa using hu0
    rw [normDet_eq_zero_iff_ker_ne_bot.2 hA, normDet_eq_zero_iff_ker_ne_bot.2 h, mul_zero, mul_zero]
  -- `L` and `L ∘ A` have the same range, since `L` vanishes on `(range A)ᗮ`.
  let P := range A
  by_cases hB : Function.Surjective (L ∘ₗ A)
  swap
  · have hLs : ¬Function.Surjective L := fun hLs ↦ hB fun y ↦ by
      obtain ⟨v, rfl⟩ := hLs y
      obtain ⟨p, ⟨u, rfl⟩, q, hq, rfl⟩ := (Submodule.exists_add_mem_mem_orthogonal (K := P) v)
      exact ⟨u, by simp [mem_ker.1 (hL hq)]⟩
    rw [normDet_adjoint_eq_zero_iff.2 hB, normDet_adjoint_eq_zero_iff.2 hLs, zero_mul, zero_mul]
  obtain ⟨e, he, hsymm⟩ := exists_continuousLinearEquiv_withLp_prod_ker (L ∘ₗ A) hB
  let A' : U ≃L[ℝ] P := (LinearEquiv.ofInjective A (ker_eq_bot.1 hA)).toContinuousLinearEquiv
  have hA' (u : U) : (A' u : V) = A u := by
    simp only [A', LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofInjective_apply]
  let K := ker (L ∘ₗ A)
  let ι := (WithLp.linearEquiv 2 ℝ (F × K)).symm.toLinearMap ∘ₗ inr ℝ F K
  have hι (v : K) : e.symm (ι v) = v := hsymm v
  have hU := e.normDet_adjoint_fst_mul_normDet_symm
  have hP := (A'.symm.trans e).normDet_adjoint_fst_mul_normDet_symm
  have h1 : WithLp.fstₗ 2 ℝ F K ∘ₗ e.toLinearMap = L ∘ₗ A := by ext u; exact he u
  have h2 : e.symm.toLinearMap ∘ₗ ι = K.subtype := by ext v; exact hι v
  have h3 : WithLp.fstₗ 2 ℝ F K ∘ₗ (A'.symm.trans e).toLinearMap = L ∘ₗ P.subtype := by
    ext p
    obtain ⟨u, rfl⟩ := A'.surjective p
    simpa [hA'] using he u
  have h4 : (A'.symm.trans e).symm.toLinearMap = A'.toLinearMap ∘ₗ e.symm.toLinearMap := by
    ext v; simp
  have hnA (M : Submodule ℝ U) : (A'.toLinearMap ∘ₗ M.subtype).normDet =
      (A ∘ₗ M.subtype).normDet := by
    rw [← normDet_codRestrict (p := P) (f := A ∘ₗ M.subtype) fun u ↦ mem_range_self A u]
    congr 1
  have hnA' : A'.toLinearMap.normDet = A.normDet := by
    rw [← normDet_codRestrict (p := P) (f := A) A.mem_range_self]
    congr 1
  rw [h1, h2, normDet_subtype] at hU
  rw [h3, h4, normDet_adjoint_comp_subtype_of_orthogonal_le_ker L hL, comp_assoc, h2, hnA,
    normDet_comp_of_finrank_eq _ _ e.symm.toLinearEquiv.finrank_eq, hnA'] at hP
  linear_combination L.adjoint.normDet * A.normDet * (-hU) + (L ∘ₗ A).adjoint.normDet * hP

end LinearMap
