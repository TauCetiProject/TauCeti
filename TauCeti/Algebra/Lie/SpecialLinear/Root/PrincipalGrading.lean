/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Eigenvalue
public import TauCeti.Algebra.Lie.Sl2.Principal
public import TauCeti.Algebra.Lie.SpecialLinear.BaseChange
public import TauCeti.Algebra.Lie.SpecialLinear.Root.Base
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Automorphism
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# The principal grading of `sl (Fin (r + 1))`

Let `L = sl (Fin (r + 1)) K` over a field `K` of characteristic zero, with its diagonal Cartan
subalgebra and the base of the simple roots `εₖ - εₖ₊₁`. The sum `2ρ^∨` of the positive coroots acts
on the entry of a matrix in position `(i, j)` by `2 (j - i)`, twice the height of `εᵢ - εⱼ`. This
file describes the filtration of `L` by the eigenvalues of `ad (2ρ^∨)`, and its extension to
`B ⊗ L` for a commutative `K`-algebra `B`, in terms of matrices: weight at least `0` means upper
triangular, and weight at least `2` means strictly upper triangular.

For `r ≥ 1` it also shows that there is a principal `sl₂` triple `(2ρ^∨, e, f)` for which `f` has
ones on the subdiagonal and zeros elsewhere. This is the normalization for which the connections
`f + 𝔟` are given by unit upper Hessenberg matrices.

## Main results

* `TauCeti.lie_twoWeylVector_flip_specialLinearPositiveBase_apply`: the bracket with `2ρ^∨`.
* `TauCeti.apply_eq_zero_of_lie_twoWeylVector_flip_specialLinearPositiveBase_eq_smul`: the nonzero
  entries of an eigenvector of weight `l` are in the positions `(i, j)` with `2 (j - i) = l`.
* `TauCeti.mem_ofEigenspaceAd_twoWeylVector_flip_specialLinearPositiveBase_layer_iff` and
  `TauCeti.mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_specialLinearPositiveBase_layer_iff`:
  the filtration in terms of matrix entries.
* `TauCeti.isUnitUpperHessenberg_iff_sub_mem_layer_zero`: the unit upper Hessenberg matrices are the
  elements of `f + B ⊗ 𝔟`, for a unit upper Hessenberg matrix `f` over `K`.
* `IsSl2Triple.coe_f_apply_of_ne_succ`: in every triple `(2ρ^∨, e, f)`, the nonzero entries of `f`
  are on the subdiagonal, and by `IsSl2Triple.coe_f_apply_succ_ne_zero` no entry there is zero.
* `IsSl2Triple.exists_lieEquiv_isUnitUpperHessenberg`: an automorphism of `L` which fixes the
  diagonal matrices carries `f` to the matrix with ones on the subdiagonal.
* `TauCeti.exists_isSl2Triple_twoWeylVector_flip_isUnitUpperHessenberg`: the principal triple with
  ones on the subdiagonal.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 7--9*, Chapter VIII, §11, n°4 and §13, n°1.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieAlgebra.SpecialLinear Matrix
open scoped TensorProduct

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {K : Type*} [Field K] [CharZero K]

/-- **The principal grading in matrix entries**: the bracket with `2ρ^∨` multiplies the entry in
position `(i, j)` by `2 (j - i)`. -/
theorem lie_twoWeylVector_flip_specialLinearPositiveBase_apply (x : sl (Fin (r + 1)) K)
    (i j : Fin (r + 1)) :
    (⁅((twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip
      (specialLinearPositiveBase r K).flip : specialLinearDiagonalCartan r K) :
        sl (Fin (r + 1)) K), x⁆ : sl (Fin (r + 1)) K).val i j =
      ((2 * ((j : ℤ) - i) : ℤ) : K) * x.val i j := by
  have hH := mem_specialLinearDiagonalCartan_iff_mem_specialLinearDiagonal.1
    (twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip
      (specialLinearPositiveBase r K).flip).property
  rw [lie_apply_of_mem_specialLinearDiagonal hH]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have h := root_apply_twoWeylVector_flip_eq_two_mul_height (specialLinearPositiveBase r K)
      (specialLinearRootIndex r K i j hij)
    rw [height_specialLinearRootIndex, coe_specialLinearRootIndex, specialLinearRoot_apply,
      specialLinearEpsilon_apply, specialLinearEpsilon_apply] at h
    rw [h]
    push_cast
    ring

/-- An element of weight `l` for `ad (2ρ^∨)` has the entry `0` in every position `(i, j)` with
`2 (j - i) ≠ l`. -/
theorem apply_eq_zero_of_lie_twoWeylVector_flip_specialLinearPositiveBase_eq_smul {l : ℤ}
    {x : sl (Fin (r + 1)) K}
    (hx : ⁅((twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip
      (specialLinearPositiveBase r K).flip : specialLinearDiagonalCartan r K) :
        sl (Fin (r + 1)) K), x⁆ = (l : K) • x)
    {i j : Fin (r + 1)} (hij : 2 * ((j : ℤ) - i) ≠ l) : x.val i j = 0 := by
  have h := lie_twoWeylVector_flip_specialLinearPositiveBase_apply x i j
  rw [hx, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.1 h).resolve_left (Int.cast_injective.ne hij.symm)

/-- **The principal filtration in matrix entries**: a trace-zero matrix has weight at least `k` for
`ad (2ρ^∨)` exactly when its entries in the positions `(i, j)` with `2 (j - i) < k` vanish. -/
theorem mem_ofEigenspaceAd_twoWeylVector_flip_specialLinearPositiveBase_layer_iff {k : ℤ}
    {x : sl (Fin (r + 1)) K} :
    x ∈ (LieFiltration.ofEigenspaceAd K ((twoWeylVector
      (rootSystem (specialLinearDiagonalCartan r K)).flip (specialLinearPositiveBase r K).flip :
        specialLinearDiagonalCartan r K) : sl (Fin (r + 1)) K)).layer k ↔
      ∀ i j : Fin (r + 1), 2 * ((j : ℤ) - i) < k → x.val i j = 0 := by
  refine ⟨fun hx i j hij ↦ ?_, fun hx ↦ ?_⟩
  · let φ : sl (Fin (r + 1)) K →ₗ[K] K := entryLinearMap K K i j ∘ₗ (sl (Fin (r + 1)) K).incl
    have hφ (z) : z ∈ LinearMap.ker φ ↔ z.val i j = 0 := by simp [φ]
    suffices h : _ ≤ LinearMap.ker φ from (hφ x).1 (h hx)
    exact LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun l hl y hy ↦ (hφ y).2 <|
      apply_eq_zero_of_lie_twoWeylVector_flip_specialLinearPositiveBase_eq_smul
        (by simpa using Module.End.mem_eigenspace_iff.1 hy) (by omega)
  · -- `x` is the sum of its diagonals, which are homogeneous.
    let y (d : ℤ) : sl (Fin (r + 1)) K :=
      ⟨of fun i j ↦ if (j : ℤ) - i = d then x.val i j else 0, by
        have := mem_sl_iff.1 x.property
        rcases eq_or_ne 0 d with rfl | hd
        · simpa [mem_sl_iff, trace] using this
        · simp [mem_sl_iff, trace, hd]⟩
    have hxy : x = ∑ d ∈ Finset.Icc (-r : ℤ) r, y d := by
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
      simp only [y, of_apply, Finset.sum_ite_eq, Finset.mem_Icc]
      rw [ite_eq_left (by omega)]
    rw [hxy]
    refine sum_mem fun d _ ↦ ?_
    by_cases hd : k ≤ 2 * d
    · refine LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer _ hd
        (Module.End.mem_eigenspace_iff.2 (Subtype.ext (Matrix.ext fun i j ↦ ?_)))
      rw [ad_apply, lie_twoWeylVector_flip_specialLinearPositiveBase_apply]
      by_cases hij : (j : ℤ) - i = d <;> simp [y, hij]
    · have hy : y d = 0 := Subtype.ext <| Matrix.ext fun i j ↦ by
        by_cases hij : (j : ℤ) - i = d
        · simp [y, hij, hx i j (by omega)]
        · simp [y, hij]
      exact hy ▸ zero_mem _

/-- **The principal filtration after extension of scalars**: for a commutative `K`-algebra `B`, an
element of `B ⊗ sl (Fin (r + 1)) K` has weight at least `k` for `ad (2ρ^∨)` exactly when the entries
of its matrix over `B` in the positions `(i, j)` with `2 (j - i) < k` vanish. -/
theorem mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_specialLinearPositiveBase_layer_iff
    {B : Type*} [CommRing B] [Algebra K B] {k : ℤ} {u : B ⊗[K] sl (Fin (r + 1)) K} :
    u ∈ ((LieFiltration.ofEigenspaceAd K ((twoWeylVector
      (rootSystem (specialLinearDiagonalCartan r K)).flip (specialLinearPositiveBase r K).flip :
        specialLinearDiagonalCartan r K) : sl (Fin (r + 1)) K)).layer k).baseChange B ↔
      ∀ i j : Fin (r + 1), 2 * ((j : ℤ) - i) < k →
        (baseChangeEquiv K B (Fin (r + 1)) u).val i j = 0 := by
  let φ (p : {p : Fin (r + 1) × Fin (r + 1) // 2 * ((p.2 : ℤ) - p.1) < k}) :
      sl (Fin (r + 1)) K →ₗ[K] K :=
    entryLinearMap K K p.val.1 p.val.2 ∘ₗ (sl (Fin (r + 1)) K).incl
  have hφ : (LieFiltration.ofEigenspaceAd K ((twoWeylVector
      (rootSystem (specialLinearDiagonalCartan r K)).flip (specialLinearPositiveBase r K).flip :
        specialLinearDiagonalCartan r K) : sl (Fin (r + 1)) K)).layer k =
      ⨅ p, LinearMap.ker (φ p) := by
    ext x
    rw [mem_ofEigenspaceAd_twoWeylVector_flip_specialLinearPositiveBase_layer_iff]
    simp [φ]
  have hE (p) (u : B ⊗[K] sl (Fin (r + 1)) K) :
      Algebra.TensorProduct.rid K B B ((φ p).baseChange B u) =
        (baseChangeEquiv K B (Fin (r + 1)) u).val p.val.1 p.val.2 := by
    induction u with
    | add u v hu hv => simp only [map_add, hu, hv, AddMemClass.coe_add, Matrix.add_apply]
    | tmul b x => simp [φ, Algebra.smul_def, mul_comm]
  have hker (p) : (φ p).baseChange B u = 0 ↔
      (baseChangeEquiv K B (Fin (r + 1)) u).val p.val.1 p.val.2 = 0 := by
    rw [← hE, map_eq_zero_iff _ (Algebra.TensorProduct.rid K B B).injective]
  simp only [hφ, Submodule.baseChange_iInf_of_flat, Submodule.mem_iInf,
    ← LinearMap.ker_baseChange_of_flat, LinearMap.mem_ker, hker, Subtype.forall, Prod.forall]

/-- For a commutative `K`-algebra `B`, the elements of `B ⊗ sl (Fin (r + 1)) K` of weight at least
`0` for `ad (2ρ^∨)` are those with an upper triangular matrix over `B`. -/
theorem mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_layer_zero_iff_isUpperTriangular
    {B : Type*} [CommRing B] [Algebra K B] {u : B ⊗[K] sl (Fin (r + 1)) K} :
    u ∈ ((LieFiltration.ofEigenspaceAd K ((twoWeylVector
      (rootSystem (specialLinearDiagonalCartan r K)).flip (specialLinearPositiveBase r K).flip :
        specialLinearDiagonalCartan r K) : sl (Fin (r + 1)) K)).layer 0).baseChange B ↔
      (baseChangeEquiv K B (Fin (r + 1)) u).val.IsUpperTriangular := by
  rw [mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_specialLinearPositiveBase_layer_iff]
  exact forall₂_congr fun i j ↦ imp_congr_left (by rw [id, id, Fin.lt_def]; omega)

/-- Let `f` be a unit upper Hessenberg matrix over `K`. The matrix over `B` of `a` is unit upper
Hessenberg exactly when `a - f` has nonnegative weight for `ad (2ρ^∨)`. -/
theorem isUnitUpperHessenberg_iff_sub_mem_layer_zero {f : sl (Fin (r + 1)) K}
    (hf : f.val.IsUnitUpperHessenberg) {B : Type*} [CommRing B] [Algebra K B]
    {a : B ⊗[K] sl (Fin (r + 1)) K} :
    (baseChangeEquiv K B (Fin (r + 1)) a).val.IsUnitUpperHessenberg ↔
      a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K ((twoWeylVector
        (rootSystem (specialLinearDiagonalCartan r K)).flip (specialLinearPositiveBase r K).flip :
          specialLinearDiagonalCartan r K) : sl (Fin (r + 1)) K)).layer 0).baseChange B := by
  have hf' : (baseChangeEquiv K B (Fin (r + 1)) (1 ⊗ₜ f)).val.IsUnitUpperHessenberg := by
    rw [coe_baseChangeEquiv_tmul, one_smul]
    exact hf.map (map_zero _) (map_one _)
  rw [mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_layer_zero_iff_isUpperTriangular]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [map_sub, AddSubgroupClass.coe_sub]
    exact h.isUpperTriangular_sub hf'
  · rw [← add_sub_cancel (1 ⊗ₜ f) a, map_add, AddMemClass.coe_add]
    exact hf'.add_isUpperTriangular h

/-- For a commutative `K`-algebra `B`, the elements of `B ⊗ sl (Fin (r + 1)) K` of weight at least
`2` for `ad (2ρ^∨)` are those with a strictly upper triangular matrix over `B`. -/
theorem mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_layer_two_iff_strictBlockTriangular
    {B : Type*} [CommRing B] [Algebra K B] {u : B ⊗[K] sl (Fin (r + 1)) K} :
    u ∈ ((LieFiltration.ofEigenspaceAd K ((twoWeylVector
      (rootSystem (specialLinearDiagonalCartan r K)).flip (specialLinearPositiveBase r K).flip :
        specialLinearDiagonalCartan r K) : sl (Fin (r + 1)) K)).layer 2).baseChange B ↔
      (baseChangeEquiv K B (Fin (r + 1)) u).val.StrictBlockTriangular id := by
  rw [mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_specialLinearPositiveBase_layer_iff]
  exact forall₂_congr fun i j ↦ imp_congr_left (by rw [id, id, Fin.le_def]; omega)

/-- The element `f` of an `sl₂` triple with neutral element `2ρ^∨` in `sl (Fin (r + 1)) K` has its
nonzero entries on the subdiagonal. -/
theorem _root_.IsSl2Triple.coe_f_apply_of_ne_succ {e f : sl (Fin (r + 1)) K}
    (t : IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip
      (specialLinearPositiveBase r K).flip : specialLinearDiagonalCartan r K) :
        sl (Fin (r + 1)) K) e f) {i j : Fin (r + 1)} (hij : (i : ℕ) ≠ j + 1) : f.val i j = 0 :=
  apply_eq_zero_of_lie_twoWeylVector_flip_specialLinearPositiveBase_eq_smul (l := -2)
    (by simpa using t.lie_lie_smul_f K) (by omega)

/-- The element `f` of an `sl₂` triple with neutral element `2ρ^∨` in `sl (Fin (r + 1)) K` has no
zero on the subdiagonal. -/
theorem _root_.IsSl2Triple.coe_f_apply_succ_ne_zero {e f : sl (Fin (r + 1)) K}
    (t : IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip
      (specialLinearPositiveBase r K).flip : specialLinearDiagonalCartan r K) :
        sl (Fin (r + 1)) K) e f) (k : Fin r) : f.val k.succ k.castSucc ≠ 0 := by
  intro h0
  -- Otherwise the matrix unit `x = Eₖ,ₖ₊₁`, which has weight `2`, commutes with `f`. This is
  -- impossible, because a vector killed by `f` has weight at most `0`.
  let x : sl (Fin (r + 1)) K := single k.castSucc k.succ Fin.castSucc_lt_succ.ne 1
  have hx (i j) : x.val i j = if k.castSucc = i ∧ k.succ = j then 1 else 0 := by
    simp [x, Matrix.single_apply]
  have hprim : t.symm.HasPrimitiveVectorWith x (-2 : K) := {
    ne_zero h := by simpa [hx] using congrArg (fun z ↦ z.val k.castSucc k.succ) h
    lie_h := Subtype.ext <| Matrix.ext fun i j ↦ by
      rw [neg_lie, NegMemClass.coe_neg, Matrix.neg_apply,
        lie_twoWeylVector_flip_specialLinearPositiveBase_apply, SetLike.val_smul,
        Matrix.smul_apply, hx]
      split_ifs with h
      · simp [← h.1, ← h.2]
      · simp
    lie_e := Subtype.ext <| Matrix.ext fun i j ↦ by
      have h1 : f.val i k.castSucc = 0 := by
        by_cases hi : (i : ℕ) = k + 1
        · exact (Fin.ext hi : i = k.succ) ▸ h0
        · exact t.coe_f_apply_of_ne_succ hi
      have h2 : f.val k.succ j = 0 := by
        by_cases hj : (j : ℕ) = k
        · exact (Fin.ext hj : j = k.castSucc) ▸ h0
        · exact t.coe_f_apply_of_ne_succ (by simpa [eq_comm] using hj)
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.mul_apply]
      simp [hx, ite_and, h1, h2] }
  obtain ⟨n, hn⟩ := hprim.exists_nat
  have : (-2 : ℤ) = n := by exact_mod_cast hn
  omega

/-- **Normalization of the principal triple by the torus.** For every `sl₂` triple `(2ρ^∨, e, f)` in
`sl (Fin (r + 1)) K` there is an automorphism of `sl (Fin (r + 1)) K`, the conjugation by a diagonal
matrix, which fixes the diagonal Cartan subalgebra and carries `f` to a unit upper Hessenberg
matrix. -/
theorem _root_.IsSl2Triple.exists_lieEquiv_isUnitUpperHessenberg {e f : sl (Fin (r + 1)) K}
    (t : IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip
      (specialLinearPositiveBase r K).flip : specialLinearDiagonalCartan r K) :
        sl (Fin (r + 1)) K) e f) :
    ∃ φ : sl (Fin (r + 1)) K ≃ₗ⁅K⁆ sl (Fin (r + 1)) K,
      (∀ x : specialLinearDiagonalCartan r K, φ x = x) ∧ (φ f).val.IsUnitUpperHessenberg := by
  let d : Fin (r + 1) → Kˣ :=
    Fin.partialProd fun k ↦ (Units.mk0 _ (t.coe_f_apply_succ_ne_zero k))⁻¹
  have hφ (x : sl (Fin (r + 1)) K) (i j) :
      (AlgEquiv.restrictSl (GeneralLinearGroup.innerAut (.diagonal d)) x).val i j =
        d i * x.val i j * ↑(d j)⁻¹ := by
    rw [AlgEquiv.coe_restrictSl_apply, GeneralLinearGroup.innerAut_apply, ← map_inv,
      GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply, mul_diagonal,
      diagonal_mul, Pi.inv_apply]
  refine ⟨AlgEquiv.restrictSl (GeneralLinearGroup.innerAut (.diagonal d)), fun x ↦ ?_, ?_⟩
  · refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [hφ]
    rcases eq_or_ne i j with rfl | hij
    · rw [mul_right_comm, Units.mul_inv, one_mul]
    · rw [(mem_specialLinearDiagonalCartan_iff r K _).1 x.property hij, mul_zero, zero_mul]
  · refine isUnitUpperHessenberg_fin_succ_iff.2 ⟨isUpperHessenberg_fin_iff.2 fun i j hij ↦ ?_,
      fun k ↦ ?_⟩
    · rw [hφ, t.coe_f_apply_of_ne_succ hij.ne', mul_zero, zero_mul]
    · have h0 := t.coe_f_apply_succ_ne_zero k
      rw [hφ, show d k.succ = d k.castSucc * _ from Fin.partialProd_succ _ _]
      simp [h0]

/-- **The principal triple with ones on the subdiagonal.** For `r ≥ 1` there is an `sl₂` triple
`(2ρ^∨, e, f)` in `sl (Fin (r + 1)) K` for which `f` is a unit upper Hessenberg matrix. By
`IsSl2Triple.coe_f_apply_of_ne_succ`, `f` is then the matrix with ones on the subdiagonal and zeros
elsewhere. -/
theorem exists_isSl2Triple_twoWeylVector_flip_isUnitUpperHessenberg [NeZero r] :
    ∃ e f : sl (Fin (r + 1)) K,
      IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip
        (specialLinearPositiveBase r K).flip : specialLinearDiagonalCartan r K) :
          sl (Fin (r + 1)) K) e f ∧ f.val.IsUnitUpperHessenberg := by
  let b := specialLinearPositiveBase r K
  let σ : Fin r ≃ b.support := .ofBijective
    (fun k ↦ ⟨specialLinearSimpleRootIndex r K k, specialLinearSimpleRootIndex_mem_support k⟩)
    ⟨fun _ _ h ↦ specialLinearSimpleRootIndex_injective (Subtype.ext_iff.1 h), fun ⟨_, hα⟩ ↦
      (mem_specialLinearPositiveBase_support_iff.1 hα).imp fun _ h ↦ Subtype.ext h⟩
  have : Nonempty (specialLinearDiagonalCartan r K).root := ⟨(σ 0).val⟩
  -- The root vectors `Eₖ₊₁,ₖ` of the negative simple roots.
  let y (k : Fin r) : sl (Fin (r + 1)) K := single k.succ k.castSucc Fin.castSucc_lt_succ.ne' 1
  obtain ⟨e, -, t⟩ := exists_mem_positiveNilradical_isSl2Triple_twoWeylVector_flip b
    (f := fun i ↦ y (σ.symm i)) (fun i ↦ by
      obtain ⟨k, rfl⟩ := σ.surjective i
      rw [Equiv.symm_apply_apply, ← LieModule.Weight.coe_neg]
      simpa [σ] using single_mem_rootSpace_specialLinearRoot
        (Fin.castSucc_lt_succ (i := k)).ne' (1 : K))
    fun i h ↦ by simpa [y] using congrArg (fun z : sl (Fin (r + 1)) K ↦
      z.val (σ.symm i).succ (σ.symm i).castSucc) h
  refine ⟨e, _, t, isUnitUpperHessenberg_fin_succ_iff.2 ⟨isUpperHessenberg_fin_iff.2
    fun i j hij ↦ t.coe_f_apply_of_ne_succ hij.ne', fun j ↦ ?_⟩⟩
  rw [σ.symm.sum_comp y, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  simp [y, Matrix.single_apply]

end TauCeti
