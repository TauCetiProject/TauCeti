/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
public import TauCeti.RingTheory.StableRange
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.StableRange.Relative

/-!
# Relative elementary stability in stable range one

Over a commutative ring `R` of Bass stable range at most `1` (`TauCeti.HasStableRangeLE R 1`),
every invertible matrix `g` in the principal congruence subgroup `GLₙ(R, J)` factors as a product
of a relative elementary matrix in `Eₙ(R, J)` and a single-entry diagonal matrix placing `det g`
at any chosen coordinate `i`:

`g = e * diagGL (Pi.mulSingle i (det g))` and `g = diagGL (Pi.mulSingle i (det g)) * e'`.

This is the relative surjective stability theorem at stable range `1` (Bass Theorem 4.2(b),
Proposition 5.1(a)); in particular every matrix of `SLₙ(R, J)` lies in `Eₙ(R, J)`. Passing along
a quotient `R → R ⧸ K` whose target has stable range at most `1` (such as `R ⧸ qR` for a nonzero
element `q` of a Dedekind domain) yields Bass's principal-level lifting lemma (Bass Corollary 5.2):
every `g ∈ SLₙ(R, I)` becomes congruent modulo `K` to an element of `Eₙ(R, I)`.

## Main results

* `TauCeti.exists_mem_relativeElementarySubgroup_mul_diagGL_mulSingle`,
  `TauCeti.exists_mem_relativeElementarySubgroup_diagGL_mulSingle_mul`: relative elementary
  factorization in any finite rank `n` and at any chosen coordinate `i : n`.
* `TauCeti.exists_mem_relativeElementarySubgroup_mul_diagGL`,
  `TauCeti.exists_mem_relativeElementarySubgroup_diagGL_mul`: the rank-two specializations
  `g = e * diag(1, det g)` and `g = diag(det g, 1) * e`.
* `TauCeti.exists_mem_relativeElementarySubgroup_map_quotientMk_eq`: modifying `g ∈ SLₙ(R, I)` by
  an element of `Eₙ(R, I)` makes it congruent to `1` modulo any ideal `K` with
  `HasStableRangeLE (R ⧸ K) 1`.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS 22 (1964), Theorem 4.2(b),
  Proposition 5.1(a), and Corollary 5.2.
-/

public section

open Matrix

namespace TauCeti

section Factorization

variable {R : Type*} [CommRing R]

private theorem vecMul_reindexGL_lowerBlockGL {k : ℕ} (v : Fin (k + 2) → R)
    (c : Fin (k + 1) → R) (i : Fin (k + 1)) :
    (v ᵥ* ((finSumFinEquiv (m := k + 1) (n := 1)).reindexGL R
        (lowerBlockGL (Matrix.of fun (_ : Fin 1) (j : Fin (k + 1)) ↦ c j)) :
        Matrix (Fin (k + 2)) (Fin (k + 2)) R)) (Fin.castSucc i) =
      v (Fin.castSucc i) + v (Fin.last (k + 1)) * c i := by
  let φ := finSumFinEquiv (m := k + 1) (n := 1)
  let L : GL (Fin (k + 1) ⊕ Fin 1) R :=
    lowerBlockGL (Matrix.of fun (_ : Fin 1) (j : Fin (k + 1)) ↦ c j)
  change (v ᵥ* (φ.reindexGL R L : Matrix (Fin (k + 2)) (Fin (k + 2)) R)) (Fin.castSucc i) = _
  have hφ0 : φ.symm (Fin.castSucc i) = Sum.inl i := by rw [Equiv.symm_apply_eq]; rfl
  have hsum : (∑ x : Fin (k + 2), v x *
      (L : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) R) (φ.symm x) (Sum.inl i)) =
      ∑ y : Fin (k + 1) ⊕ Fin 1,
        v (φ y) * (L : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) R) y (Sum.inl i) := by
    simpa only [Equiv.symm_apply_apply] using (φ.sum_comp fun x ↦
      v x * (L : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) R)
        (φ.symm x) (Sum.inl i)).symm
  rw [vecMul, dotProduct, Equiv.coe_reindexGL]
  simp_rw [Matrix.submatrix_apply, hφ0]
  rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_one]
  have hlast : φ (Sum.inr 0) = Fin.last (k + 1) := by ext; simp [φ]
  have hinl : φ (Sum.inl i) = Fin.castSucc i := rfl
  simp [L, hlast, hinl, Matrix.one_apply, eq_comm]

private theorem vecMul_reindexGL_fromBlocksGL_zero {k : ℕ} (v : Fin (k + 2) → R)
    (e' : GL (Fin (k + 1)) R) :
    (v ᵥ* ((finSumFinEquiv (m := k + 1) (n := 1)).reindexGL R
        (fromBlocksGL (e', (1 : GL (Fin 1) R))) :
        Matrix (Fin (k + 2)) (Fin (k + 2)) R)) 0 =
      ((fun i ↦ v (Fin.castSucc i)) ᵥ* (e' : Matrix (Fin (k + 1)) (Fin (k + 1)) R)) 0 := by
  let φ := finSumFinEquiv (m := k + 1) (n := 1)
  let B : GL (Fin (k + 1) ⊕ Fin 1) R := fromBlocksGL (e', (1 : GL (Fin 1) R))
  change (v ᵥ* (φ.reindexGL R B : Matrix (Fin (k + 2)) (Fin (k + 2)) R)) 0 = _
  have h0 : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
  have hφ0 : φ.symm 0 = Sum.inl (0 : Fin (k + 1)) := by rw [Equiv.symm_apply_eq, h0]; rfl
  have hsum : (∑ x : Fin (k + 2),
      v x * (B : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) R)
        (φ.symm x) (Sum.inl 0)) =
      ∑ y : Fin (k + 1) ⊕ Fin 1, v (φ y) *
        (B : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) R) y (Sum.inl 0) := by
    simpa only [Equiv.symm_apply_apply] using (φ.sum_comp fun x ↦
      v x * (B : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) R)
        (φ.symm x) (Sum.inl 0)).symm
  rw [vecMul, dotProduct, Equiv.coe_reindexGL]
  simp_rw [Matrix.submatrix_apply, hφ0]
  rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [B, coe_fromBlocksGL, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply,
    mul_zero, add_zero]
  rfl

/-- Relative stable-range shortening of a vector `v ∈ J.relUnimodular 0` of length `k + 1` down
to a vector whose `0`-th coordinate is a unit, by right-multiplying by `E_{k+1}(R, J)`. -/
private theorem exists_mem_relativeElementarySubgroup_vecMul_isUnit (hR : HasStableRangeLE R 1)
    (J : Ideal R) :
    ∀ (k : ℕ) (v : Fin (k + 1) → R), v ∈ J.relUnimodular 0 →
      ∃ e ∈ relativeElementarySubgroup (Fin (k + 1)) R J,
        IsUnit ((v ᵥ* (e : Matrix (Fin (k + 1)) (Fin (k + 1)) R)) 0)
  | 0, v, hv => by
    obtain ⟨b, hb⟩ := TauCeti.Module.isUnimodular_pi_iff.mp (Ideal.mem_relUnimodular_iff.1 hv).1
    have hb' : v 0 * b 0 = 1 := by simpa [Fin.sum_univ_one] using hb
    exact ⟨1, one_mem _, by simpa using IsUnit.of_mul_eq_one (b 0) hb'⟩
  | k + 1, v, hv => by
    obtain ⟨c, hcJ, hv'⟩ :=
      hR.exists_add_mul_mem_relUnimodular (m := k + 1) (Nat.le_add_left 1 k) hv
    obtain ⟨e', he', hu⟩ := exists_mem_relativeElementarySubgroup_vecMul_isUnit hR J k _ hv'
    let φ := finSumFinEquiv (m := k + 1) (n := 1)
    let L : GL (Fin (k + 1) ⊕ Fin 1) R :=
      lowerBlockGL (Matrix.of fun (_ : Fin 1) (j : Fin (k + 1)) ↦ c j)
    let B : GL (Fin (k + 1) ⊕ Fin 1) R := fromBlocksGL (e', (1 : GL (Fin 1) R))
    have hmem : φ.reindexGL R (L * B) ∈ relativeElementarySubgroup (Fin (k + 2)) R J :=
      (φ.reindexGL_mem_relativeElementarySubgroup_iff J).2 <|
        mul_mem (lowerBlockGL_mem_relativeElementarySubgroup fun _ j ↦ hcJ j)
          (J.map_relativeElementarySubgroup_le_relativeElementarySubgroup ⟨e', he', rfl⟩)
    refine ⟨φ.reindexGL R (L * B), hmem, ?_⟩
    rw [map_mul, Units.val_mul, ← vecMul_vecMul, vecMul_reindexGL_fromBlocksGL_zero]
    dsimp only [φ, L]
    change IsUnit (((fun i ↦ (v ᵥ* (((finSumFinEquiv (m := k + 1) (n := 1)).reindexGL R _ :
      GL (Fin (k + 2)) R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R)) (Fin.castSucc i)) ᵥ* _) 0)
    simp_rw [vecMul_reindexGL_lowerBlockGL]
    exact hu

private theorem fromBlocksGL_diagGL_eq_extendGL_mul_diagGL {m : ℕ} (u dv : Rˣ) :
    let emb : Fin 2 ↪ Fin 1 ⊕ Fin (m + 1) :=
      ⟨![Sum.inl 0, Sum.inr 0], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    fromBlocksGL ((⟨Matrix.diagonal fun _ ↦ (u : R), Matrix.diagonal fun _ ↦ (↑u⁻¹ : R),
      by simp, by simp⟩ : GL (Fin 1) R), diagGL (Pi.mulSingle 0 dv)) =
      emb.extendGL R (diagGL ![dv⁻¹, dv]) * diagGL (Pi.mulSingle (Sum.inl 0) (u * dv)) := by
  intro emb
  have hnot : ∀ x : Fin (m + 1), x ≠ 0 → Sum.inr x ∉ Set.range emb := by
    rintro x hx ⟨t, ht⟩
    fin_cases t
    · exact Sum.inl_ne_inr ht
    · exact hx (Sum.inr.inj ht).symm
  have he0 : emb 0 = Sum.inl 0 := rfl
  have he1 : emb 1 = Sum.inr 0 := rfl
  refine Units.ext ?_
  ext (a | a) (b | b)
  · rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp only [coe_fromBlocksGL, fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, Units.val_mul,
      diagGL_coe, Matrix.mul_diagonal]
    rw [← he0, Function.Embedding.coe_extendGL_apply_apply]
    simp [← Units.val_mul]
  · simp only [coe_fromBlocksGL, fromBlocks_apply₁₂, Matrix.zero_apply, Units.val_mul,
      diagGL_coe, Matrix.mul_diagonal]
    by_cases hb : b = 0
    · subst hb; rw [Fin.fin_one_eq_zero a, ← he0, ← he1,
        Function.Embedding.coe_extendGL_apply_apply]; simp
    · rw [Function.Embedding.coe_extendGL_apply_of_notMem_right _ _ (hnot b hb),
        Matrix.one_apply_ne Sum.inl_ne_inr, zero_mul]
  · simp only [coe_fromBlocksGL, fromBlocks_apply₂₁, Matrix.zero_apply, Units.val_mul,
      diagGL_coe, Matrix.mul_diagonal]
    by_cases ha : a = 0
    · subst ha; rw [Fin.fin_one_eq_zero b, ← he1, ← he0,
        Function.Embedding.coe_extendGL_apply_apply]; simp
    · rw [Function.Embedding.coe_extendGL_apply_of_notMem_left _ (hnot a ha),
        Matrix.one_apply_ne Sum.inr_ne_inl, zero_mul]
  · simp only [coe_fromBlocksGL, fromBlocks_apply₂₂, diagGL_coe, Matrix.diagonal_apply,
      Units.val_mul, Matrix.mul_diagonal]
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rw [← he1, Function.Embedding.coe_extendGL_apply_apply]; simp [he1]
    · rw [Function.Embedding.coe_extendGL_apply_of_notMem_right _ _ (hnot b hb),
        Matrix.one_apply_ne (fun h ↦ hb (Sum.inr.inj h).symm), zero_mul]; simp [hb.symm]
    · rw [Function.Embedding.coe_extendGL_apply_of_notMem_left _ (hnot a ha),
        Matrix.one_apply_ne (fun h ↦ ha (Sum.inr.inj h)), zero_mul]; simp [ha]
    · rw [Function.Embedding.coe_extendGL_apply_of_notMem_left _ (hnot a ha)]
      by_cases hab : a = b
      · subst hab; simp [ha]
      · simp [Matrix.one_apply_ne (fun h ↦ hab (Sum.inr.inj h)), hab]

private theorem reindexGL_diagGL_inl_zero {m : ℕ} (d₂ : Rˣ) :
    let φ : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 2) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (m + 1)))
    φ.reindexGL R (diagGL (Pi.mulSingle (Sum.inl 0) d₂)) = diagGL (Pi.mulSingle 0 d₂) := by
  intro φ
  ext a b
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, diagGL_apply, diagGL_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha
      have hφ0 : φ.symm 0 = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; ext; simp [φ]
      simp [hφ0]
    · have hne : φ.symm a ≠ Sum.inl 0 := fun h ↦ ha (by
        rw [Equiv.symm_apply_eq] at h; rw [h]; ext; simp [φ])
      simp [ha, hne]
  · simp [hab, φ.symm.injective.ne hab]

private theorem exists_block_reduction_ker (J : Ideal R) {m : ℕ}
    (g₁ : (GeneralLinearGroup.map (n := Fin (m + 2)) (Ideal.Quotient.mk J)).ker)
    (hu : IsUnit (((g₁ : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R) 0 0)) :
    let φ : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 2) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (m + 1)))
    let u₁ : GL (Fin 1) R := ⟨Matrix.diagonal fun _ ↦ (hu.unit : R),
      Matrix.diagonal fun _ ↦ (↑hu.unit⁻¹ : R), by simp, by simp⟩
    ∃ L ∈ relativeElementarySubgroup (Fin 1 ⊕ Fin (m + 1)) R J,
      ∃ U ∈ relativeElementarySubgroup (Fin 1 ⊕ Fin (m + 1)) R J,
      ∃ v₁ : (GeneralLinearGroup.map (n := Fin (m + 1)) (Ideal.Quotient.mk J)).ker,
        φ.symm.reindexGL R (g₁ : GL (Fin (m + 2)) R) = L * fromBlocksGL (u₁, (v₁ : _)) * U ∧
        GeneralLinearGroup.det (g₁ : GL (Fin (m + 2)) R) =
          hu.unit * GeneralLinearGroup.det (v₁ : GL (Fin (m + 1)) R) := by
  intro φ u₁
  let g₂ : GL (Fin 1 ⊕ Fin (m + 1)) R := φ.symm.reindexGL R (g₁ : GL (Fin (m + 2)) R)
  have hg₂J : g₂ ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker :=
    (GeneralLinearGroup.mem_ker_map_quotientMk_iff J).2 fun a b ↦ by
      simpa [g₂, Equiv.coe_reindexGL, Matrix.one_apply, Equiv.apply_eq_iff_eq] using
        (GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 g₁.property (φ a) (φ b)
  have hg₂m := (GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 hg₂J
  let M : Matrix (Fin 1 ⊕ Fin (m + 1)) (Fin 1 ⊕ Fin (m + 1)) R := g₂
  have hg₂_blk : M = fromBlocks u₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    have h11 : M.toBlocks₁₁ = u₁ := by
      ext a b
      have hφ0 : φ (Sum.inl 0) = (0 : Fin (m + 2)) := by ext; simp [φ]
      simp [M, g₂, u₁, toBlocks₁₁, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b, hφ0]
    exact h11 ▸ (fromBlocks_toBlocks M).symm
  let v₁ : GL (Fin (m + 1)) R :=
    (GeneralLinearGroup.isUnit_sub_mul_mul_of_coe_eq_fromBlocks hg₂_blk).unit
  have hv₁_coe : (v₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      M.toBlocks₂₂ - M.toBlocks₂₁ * (↑u₁⁻¹ : Matrix (Fin 1) (Fin 1) R) * M.toBlocks₁₂ := rfl
  have hg₂_fac := GeneralLinearGroup.eq_lowerBlockGL_mul_fromBlocksGL_mul_upperBlockGL
    hg₂_blk hv₁_coe
  let L := lowerBlockGL (M.toBlocks₂₁ * (↑u₁⁻¹ : Matrix (Fin 1) (Fin 1) R))
  let U := upperBlockGL ((↑u₁⁻¹ : Matrix (Fin 1) (Fin 1) R) * M.toBlocks₁₂)
  have hL : L ∈ relativeElementarySubgroup (Fin 1 ⊕ Fin (m + 1)) R J :=
    lowerBlockGL_mem_relativeElementarySubgroup fun i j ↦ by
      simpa [Matrix.mul_apply, toBlocks₂₁] using J.mul_mem_right _ (hg₂m (Sum.inr i) (Sum.inl 0))
  have hU : U ∈ relativeElementarySubgroup (Fin 1 ⊕ Fin (m + 1)) R J :=
    upperBlockGL_mem_relativeElementarySubgroup fun i j ↦ by
      simpa [Matrix.mul_apply, toBlocks₁₂] using J.mul_mem_left _ (hg₂m (Sum.inl 0) (Sum.inr j))
  have hv₁J : v₁ ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker := by
    have hblk : fromBlocksGL (u₁, v₁) = L⁻¹ * g₂ * U⁻¹ := by dsimp only [L, U]; rw [hg₂_fac]; group
    exact (fromBlocksGL_mem_ker_iff.1 <| hblk ▸
      mul_mem (mul_mem (inv_mem (relativeElementarySubgroup_le_ker_map_quotientMk hL)) hg₂J)
        (inv_mem (relativeElementarySubgroup_le_ker_map_quotientMk hU))).2
  refine ⟨L, hL, U, hU, ⟨v₁, hv₁J⟩, hg₂_fac, ?_⟩
  have hdetg₂ : GeneralLinearGroup.det g₂ = hu.unit * GeneralLinearGroup.det v₁ := by
    rw [hg₂_fac, map_mul, map_mul, MonoidHom.mem_ker.1 (relativeElementarySubgroup_le_ker_det hL),
      MonoidHom.mem_ker.1 (relativeElementarySubgroup_le_ker_det hU), one_mul, mul_one]
    apply Units.ext; simp [GeneralLinearGroup.val_det_apply, u₁]
  simpa [g₂] using hdetg₂

private theorem det_inv_sub_one_mem {n : Type*} [DecidableEq n] [Fintype n] (J : Ideal R)
    (v : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk J)).ker) :
    (((GeneralLinearGroup.det (v : GL n R))⁻¹ : Rˣ) : R) - 1 ∈ J := by
  have h := congrArg (fun x : (R ⧸ J)ˣ ↦ (x : R ⧸ J))
    (GeneralLinearGroup.map_det (Ideal.Quotient.mk J) (v : GL n R))
  rw [MonoidHom.mem_ker.1 v.property, map_one, Units.val_one, Units.coe_map,
    MonoidHom.coe_ofClass] at h
  have h1 := J.neg_mem (J.mul_mem_left
    (((GeneralLinearGroup.det (v : GL n R))⁻¹ : Rˣ) : R) (Ideal.Quotient.eq.1 h.symm))
  rwa [mul_sub, mul_one, neg_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one] at h1

private theorem row_zero_mem_relUnimodular {m : ℕ} (J : Ideal R)
    (g : (GeneralLinearGroup.map (n := Fin (m + 2)) (Ideal.Quotient.mk J)).ker) :
    ((g : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R) 0 ∈ J.relUnimodular 0 :=
  Ideal.mem_relUnimodular_iff.2 ⟨GeneralLinearGroup.isUnimodular_apply _ 0, fun j ↦ by
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using
      (GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 g.property 0 j⟩

private theorem exists_block_mul_diagGL_eq {m : ℕ} (J : Ideal R) (u : Rˣ)
    (v₁ : (GeneralLinearGroup.map (n := Fin (m + 1)) (Ideal.Quotient.mk J)).ker)
    (d₂ : Rˣ) (hd₂ : d₂ = u * GeneralLinearGroup.det (v₁ : GL (Fin (m + 1)) R))
    (L U g₂ : GL (Fin 1 ⊕ Fin (m + 1)) R) (e' : GL (Fin (m + 1)) R)
    (hv₁ : (v₁ : GL (Fin (m + 1)) R) =
      e' * diagGL (Pi.mulSingle 0 (GeneralLinearGroup.det (v₁ : GL (Fin (m + 1)) R))))
    (hg₂ : g₂ = L * fromBlocksGL ((⟨Matrix.diagonal fun _ ↦ (u : R),
      Matrix.diagonal fun _ ↦ (↑u⁻¹ : R), by simp, by simp⟩ : GL (Fin 1) R),
      (v₁ : GL (Fin (m + 1)) R)) * U) :
    ∃ w ∈ relativeElementarySubgroup (Fin 1 ⊕ Fin (m + 1)) R J,
      let d₀ : GL (Fin 1 ⊕ Fin (m + 1)) R := diagGL (Pi.mulSingle (Sum.inl 0) d₂)
      g₂ = (L * fromBlocksGL (1, e') * w * (d₀ * U * d₀⁻¹)) * d₀ := by
  let dv₁ := GeneralLinearGroup.det (v₁ : GL (Fin (m + 1)) R)
  let emb : Fin 2 ↪ Fin 1 ⊕ Fin (m + 1) :=
    ⟨![Sum.inl 0, Sum.inr 0], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  let w := emb.extendGL R (diagGL ![dv₁⁻¹, dv₁])
  refine ⟨w, Function.Embedding.map_extendGL_relativeElementarySubgroup_le emb J
    ⟨_, diagGL_fin_two_mem_relativeElementarySubgroup (det_inv_sub_one_mem J v₁), rfl⟩, ?_⟩
  intro d₀
  have hblk := fromBlocksGL_diagGL_eq_extendGL_mul_diagGL (m := m) u dv₁
  have hfrom : fromBlocksGL ((⟨Matrix.diagonal fun _ ↦ (u : R),
      Matrix.diagonal fun _ ↦ (↑u⁻¹ : R), by simp, by simp⟩ : GL (Fin 1) R),
      (v₁ : GL (Fin (m + 1)) R)) = fromBlocksGL (1, e') * (w * d₀) := by
    rw [hv₁, ← one_mul (⟨_, _, _, _⟩ : GL (Fin 1) R), ← Prod.mk_mul_mk, map_mul]
    dsimp only [w, d₀, dv₁] at hblk ⊢; rw [hd₂, hblk]
  calc g₂ = L * fromBlocksGL _ * U := hg₂
    _ = (L * fromBlocksGL (1, e') * w * (d₀ * U * d₀⁻¹)) * d₀ := by rw [hfrom]; group

/-- Induction on `m` for `Fin (m + 1)` at index `0`: every `g ∈ GL_{m+1}(R, J)` factors as
`e * diag(det g, 1, …, 1)` with `e ∈ E_{m+1}(R, J)`. -/
private theorem exists_mem_relativeElementarySubgroup_mul_diagGL_zero (hR : HasStableRangeLE R 1)
    (J : Ideal R) :
    ∀ (m : ℕ) (g : (GeneralLinearGroup.map (n := Fin (m + 1)) (Ideal.Quotient.mk J)).ker),
      ∃ e ∈ relativeElementarySubgroup (Fin (m + 1)) R J,
        (g : GL (Fin (m + 1)) R) =
          e * diagGL (Pi.mulSingle 0 (GeneralLinearGroup.det (g : GL (Fin (m + 1)) R)))
  | 0, g => by
    refine ⟨1, one_mem _, Units.ext ?_⟩
    ext i j; simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, GeneralLinearGroup.val_det_apply]
  | m + 1, g => by
    obtain ⟨eR, heR, huR⟩ := exists_mem_relativeElementarySubgroup_vecMul_isUnit hR J (m + 1) _
      (row_zero_mem_relUnimodular J g)
    let g₁ : (GeneralLinearGroup.map (n := Fin (m + 2)) (Ideal.Quotient.mk J)).ker :=
      ⟨(g : GL (Fin (m + 2)) R) * eR,
        mul_mem g.property (relativeElementarySubgroup_le_ker_map_quotientMk heR)⟩
    have hu₁ : IsUnit (((g₁ : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R) 0 0) := by
      simpa [g₁, Units.val_mul, Matrix.mul_apply, vecMul, dotProduct] using huR
    obtain ⟨L, hL, U, hU, v₁, hg₂_fac, hdet_eq⟩ := exists_block_reduction_ker J g₁ hu₁
    obtain ⟨e', he', hv₁_fac⟩ := exists_mem_relativeElementarySubgroup_mul_diagGL_zero hR J m v₁
    let d₂ := GeneralLinearGroup.det (g : GL (Fin (m + 2)) R)
    have hd₂_eq : d₂ = hu₁.unit * GeneralLinearGroup.det (v₁ : GL (Fin (m + 1)) R) := by
      have hdet_eR := MonoidHom.mem_ker.1 (relativeElementarySubgroup_le_ker_det heR)
      exact (show GeneralLinearGroup.det (g₁ : GL (Fin (m + 2)) R) = d₂ by
        simp [d₂, g₁, hdet_eR]).symm.trans hdet_eq
    let φ : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 2) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (m + 1)))
    obtain ⟨w, hw, hg₂_eq⟩ := exists_block_mul_diagGL_eq J hu₁.unit v₁ d₂ hd₂_eq L U
      (φ.symm.reindexGL R (g₁ : GL (Fin (m + 2)) R)) e' hv₁_fac hg₂_fac
    let d₀ : GL (Fin 1 ⊕ Fin (m + 1)) R := diagGL (Pi.mulSingle (Sum.inl 0) d₂)
    let d := diagGL (Pi.mulSingle (0 : Fin (m + 2)) d₂)
    let e₂ := φ.reindexGL R (L * fromBlocksGL (1, e') * w * (d₀ * U * d₀⁻¹))
    have he₂ : e₂ ∈ relativeElementarySubgroup (Fin (m + 2)) R J :=
      (φ.reindexGL_mem_relativeElementarySubgroup_iff J).2 <| mul_mem (mul_mem (mul_mem hL
        (J.map_relativeElementarySubgroup_le_relativeElementarySubgroup_inr ⟨e', he', rfl⟩)) hw)
        (diagGL_conj_mem_relativeElementarySubgroup _ hU)
    refine ⟨e₂ * (d * eR⁻¹ * d⁻¹),
      mul_mem he₂ (diagGL_conj_mem_relativeElementarySubgroup _ (inv_mem heR)), ?_⟩
    have hg₁_eq : (g₁ : GL (Fin (m + 2)) R) = e₂ * d :=
      calc (g₁ : GL (Fin (m + 2)) R) = φ.reindexGL R (φ.symm.reindexGL R (g₁ : _)) :=
          (φ.reindexGL_apply_symm_reindexGL R _).symm
        _ = e₂ * φ.reindexGL R d₀ := by rw [hg₂_eq, map_mul]
        _ = e₂ * d := by rw [reindexGL_diagGL_inl_zero]
    calc (g : GL (Fin (m + 2)) R) = (g₁ : GL (Fin (m + 2)) R) * eR⁻¹ := by simp [g₁]
      _ = (e₂ * (d * eR⁻¹ * d⁻¹)) * d := by rw [hg₁_eq]; group

/-- **Relative elementary factorization in stable range one**: over a commutative ring `R` with
`HasStableRangeLE R 1`, every matrix `g ∈ GLₙ(R, J)` factors as
`e * diagGL (Pi.mulSingle i (det g))` with `e ∈ Eₙ(R, J)`, for any chosen coordinate `i : n`
(Bass Theorem 4.2(b), Proposition 5.1(a)). -/
theorem exists_mem_relativeElementarySubgroup_mul_diagGL_mulSingle
    {R : Type*} [CommRing R] (hR : HasStableRangeLE R 1)
    {n : Type*} [DecidableEq n] [Fintype n] (J : Ideal R) (i : n)
    (g : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk J)).ker) :
    ∃ e ∈ relativeElementarySubgroup n R J,
      (g : GL n R) = e * diagGL (Pi.mulSingle i (GeneralLinearGroup.det (g : GL n R))) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  let e₀ : Fin (m + 1) ≃ n := (Fintype.equivFinOfCardEq hm).symm
  let ψ : Fin (m + 1) ≃ n := e₀.trans (Equiv.swap (e₀ 0) i)
  have hψ0 : ψ 0 = i := by simp [ψ]
  let g' : GL (Fin (m + 1)) R := ψ.symm.reindexGL R (g : GL n R)
  have hg'J : g' ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker := by
    rw [GeneralLinearGroup.mem_ker_map_quotientMk_iff]
    intro a b
    simpa [g', Equiv.coe_reindexGL, Matrix.one_apply, Equiv.apply_eq_iff_eq] using
      (GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 g.property (ψ a) (ψ b)
  obtain ⟨e', he', hg'_fac⟩ :=
    exists_mem_relativeElementarySubgroup_mul_diagGL_zero hR J m ⟨g', hg'J⟩
  refine ⟨ψ.reindexGL R e', (ψ.reindexGL_mem_relativeElementarySubgroup_iff J).2 he', ?_⟩
  have hdiag : ψ.reindexGL R (diagGL (Pi.mulSingle 0 (GeneralLinearGroup.det g'))) =
      diagGL (Pi.mulSingle i (GeneralLinearGroup.det (g : GL n R))) := by
    ext a b
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, diagGL_apply, diagGL_apply,
      show GeneralLinearGroup.det g' = GeneralLinearGroup.det (g : GL n R) by simp [g']]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i
      · subst ha; simp [← hψ0]
      · have hne : ψ.symm a ≠ 0 := fun h ↦ ha (by rw [Equiv.symm_apply_eq] at h; rw [h, hψ0])
        simp [ha, hne]
    · simp [hab, ψ.symm.injective.ne hab]
  calc (g : GL n R) = ψ.reindexGL R g' := (ψ.reindexGL_apply_symm_reindexGL R g).symm
    _ = ψ.reindexGL R e' * diagGL (Pi.mulSingle i (GeneralLinearGroup.det (g : GL n R))) := by
      dsimp only at hg'_fac
      rw [hg'_fac, map_mul, hdiag]

/-- **Relative elementary factorization in stable range one (diagonal on the left)**: over a
commutative ring `R` with `HasStableRangeLE R 1`, every matrix `g ∈ GLₙ(R, J)` factors as
`diagGL (Pi.mulSingle i (det g)) * e` with `e ∈ Eₙ(R, J)` (Bass Theorem 4.2(b),
Proposition 5.1(a)). -/
theorem exists_mem_relativeElementarySubgroup_diagGL_mulSingle_mul
    {R : Type*} [CommRing R] (hR : HasStableRangeLE R 1)
    {n : Type*} [DecidableEq n] [Fintype n] (J : Ideal R) (i : n)
    (g : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk J)).ker) :
    ∃ e ∈ relativeElementarySubgroup n R J,
      (g : GL n R) = diagGL (Pi.mulSingle i (GeneralLinearGroup.det (g : GL n R))) * e := by
  obtain ⟨e, he, hfac⟩ := exists_mem_relativeElementarySubgroup_mul_diagGL_mulSingle hR J i g⁻¹
  refine ⟨e⁻¹, inv_mem he, ?_⟩
  have h := congrArg Inv.inv hfac
  rw [_root_.mul_inv_rev, ← _root_.map_inv diagGL] at h
  have hpi : (Pi.mulSingle (M := fun _ ↦ Rˣ) i (GeneralLinearGroup.det ((g⁻¹ :
      (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk J)).ker) : GL n R)))⁻¹ =
      Pi.mulSingle (M := fun _ ↦ Rˣ) i (GeneralLinearGroup.det (g : GL n R)) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [hpi] at h
  simpa using h

end Factorization

section FinTwo

variable {R : Type*} [CommRing R]

/-- Over a commutative ring of stable range at most `1`, every matrix `g ∈ GL₂(R, J)` factors as
`e * diag(1, det g)` with `e ∈ E₂(R, J)` (Bass Theorem 4.2(b), Proposition 5.1(a)). -/
theorem exists_mem_relativeElementarySubgroup_mul_diagGL
    (hR : HasStableRangeLE R 1) (J : Ideal R)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)).ker) :
    ∃ e ∈ relativeElementarySubgroup (Fin 2) R J,
      (g : GL (Fin 2) R) = e * diagGL ![1, GeneralLinearGroup.det (g : GL (Fin 2) R)] := by
  obtain ⟨e, he, hfac⟩ :=
    exists_mem_relativeElementarySubgroup_mul_diagGL_mulSingle hR J (1 : Fin 2) g
  refine ⟨e, he, ?_⟩
  convert hfac using 2
  ext k
  fin_cases k <;> simp

/-- Over a commutative ring of stable range at most `1`, every matrix `g ∈ GL₂(R, J)` factors as
`diag(det g, 1) * e` with `e ∈ E₂(R, J)` (Bass Theorem 4.2(b), Proposition 5.1(a)). -/
theorem exists_mem_relativeElementarySubgroup_diagGL_mul
    (hR : HasStableRangeLE R 1) (J : Ideal R)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)).ker) :
    ∃ e ∈ relativeElementarySubgroup (Fin 2) R J,
      (g : GL (Fin 2) R) = diagGL ![GeneralLinearGroup.det (g : GL (Fin 2) R), 1] * e := by
  obtain ⟨e, he, hfac⟩ :=
    exists_mem_relativeElementarySubgroup_diagGL_mulSingle_mul hR J (0 : Fin 2) g
  refine ⟨e, he, ?_⟩
  convert hfac using 2
  ext k
  fin_cases k <;> simp

end FinTwo

section Quotient

/-- **Bass's principal-level lifting lemma** (Bass Corollary 5.2). Modifying a matrix
`g ∈ SLₙ(R, I)` by an element of `Eₙ(R, I)` makes it congruent to `1` modulo any ideal `K` whose
quotient `R ⧸ K` has Bass stable range at most `1`. -/
theorem exists_mem_relativeElementarySubgroup_map_quotientMk_eq
    {R : Type*} [CommRing R] {n : Type*} [DecidableEq n] [Fintype n]
    (I K : Ideal R) (hRK : HasStableRangeLE (R ⧸ K) 1)
    (g : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker)
    (hdet : GeneralLinearGroup.det (g : GL n R) = 1) :
    ∃ e ∈ relativeElementarySubgroup n R I,
      GeneralLinearGroup.map (Ideal.Quotient.mk K) e =
        GeneralLinearGroup.map (Ideal.Quotient.mk K) (g : GL n R) := by
  rcases isEmpty_or_nonempty n with hne | ⟨⟨i⟩⟩
  · exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
  let π := Ideal.Quotient.mk K
  have hg_bar : GeneralLinearGroup.map π (g : GL n R) ∈
      (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (I.map π))).ker :=
    GeneralLinearGroup.map_ker_map_quotientMk_le π Ideal.le_comap_map ⟨g, g.property, rfl⟩
  obtain ⟨e_bar, he_bar, hfac⟩ :=
    exists_mem_relativeElementarySubgroup_mul_diagGL_mulSingle hRK (I.map π) i ⟨_, hg_bar⟩
  have hdiag : diagGL (Pi.mulSingle i
      (GeneralLinearGroup.det (GeneralLinearGroup.map π (g : GL n R)))) = 1 := by
    rw [GeneralLinearGroup.map_det, hdet, map_one, Pi.mulSingle_one, map_one]
  rw [hdiag, mul_one] at hfac
  obtain ⟨e, he, he_map⟩ := π.exists_mem_relativeElementarySubgroup_unitsMap_mapMatrix_eq
    Ideal.Quotient.mk_surjective he_bar
  exact ⟨e, he, he_map.trans hfac.symm⟩

end Quotient

end TauCeti
