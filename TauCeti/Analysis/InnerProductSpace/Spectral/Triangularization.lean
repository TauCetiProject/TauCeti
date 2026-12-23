/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.Lie.Engel
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting

/-!
# Orthonormal triangularization of nilpotent operators normalized by symmetric ones

Let `V` be a finite-dimensional inner product space over `ℝ` or `ℂ`, let `𝔫` be a Lie algebra of
nilpotent operators on `V`, and let `T i` be commuting symmetric operators with `[T i, 𝔫] ⊆ 𝔫`.
Then some orthonormal basis of `V` consists of joint eigenvectors of the `T i` and makes all
operators of `𝔫` strictly upper triangular
(`LieSubalgebra.exists_orthonormalBasis_apply_eq_smul_and_inner_apply_eq_zero`).

Let `F₀ = 0` and `F_{k+1} = {v | x v ∈ F_k for all x ∈ 𝔫}` be the upper
central series of the `𝔫`-module `V`, which reaches `V` by Engel's theorem. The `T i` preserve each
`F_k`, so they commute with the orthogonal projections onto the `F_k`, which commute with each
other. An orthonormal basis of joint eigenvectors of all these operators consists of vectors each
lying in `F_k` or orthogonal to it, for every `k`; ordering them by the first `k` with `v ∈ F_k`
gives the basis.

This is the linear algebra behind the triangular form of `𝔞 + 𝔫` in the Iwasawa decomposition.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open Module Module.End
open scoped InnerProductSpace

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] {ι : Type*}

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Engel's filtration.** For a Lie algebra `𝔫` of nilpotent operators on `V`, the submodules
`F 0 = 0` and `F (k + 1) = {v | ∀ x ∈ 𝔫, x v ∈ F k}` increase to `V`. -/
private theorem exists_filtration_of_forall_isNilpotent (𝔫 : LieSubalgebra 𝕜 (End 𝕜 V))
    (hnil : ∀ x ∈ 𝔫, IsNilpotent x) :
    ∃ F : ℕ → Submodule 𝕜 V, F 0 = ⊥ ∧ (∀ {k v}, v ∈ F (k + 1) ↔ ∀ x ∈ 𝔫, x v ∈ F k) ∧
      Monotone F ∧ ∃ m, F m = ⊤ := by
  have hbr (x : 𝔫) (v : V) : ⁅x, v⁆ = (x : End 𝕜 V) v := by
    rw [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply]
  -- the upper central series of the `𝔫`-module `V`
  let F : ℕ → Submodule 𝕜 V := fun k ↦ ((⊥ : LieSubmodule 𝕜 𝔫 V).ucs k).toSubmodule
  have hFs {k : ℕ} {v : V} : v ∈ F (k + 1) ↔ ∀ x ∈ 𝔫, x v ∈ F k := by
    simp only [F, LieSubmodule.mem_toSubmodule, LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer,
      hbr, Subtype.forall]
  have hFmono : Monotone F := monotone_nat_of_le_succ fun k ↦ by
    intro v hv
    refine hFs.2 fun x hx ↦ ?_
    have h := ((⊥ : LieSubmodule 𝕜 𝔫 V).ucs k).lie_mem (x := ⟨x, hx⟩) hv
    rwa [hbr] at h
  have : LieModule.IsNilpotent 𝔫 V :=
    (LieModule.isNilpotent_iff_forall' (R := 𝕜)).2 fun x ↦ by
      rw [LieSubalgebra.toEnd_eq, LieModule.toEnd_module_end, LieHom.id_apply]
      exact hnil x x.property
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top 𝕜).1 this
  exact ⟨F, rfl, hFs, hFmono, m, congrArg LieSubmodule.toSubmodule hm⟩

/-- **Orthonormal triangularization.** Let `𝔫` be a Lie algebra of nilpotent operators on `V` and
`T i` commuting symmetric operators with `[T i, 𝔫] ⊆ 𝔫`. Then `V` has an orthonormal basis of joint
eigenvectors of the `T i` in which every operator of `𝔫` is strictly upper triangular. -/
theorem exists_orthonormalBasis_apply_eq_smul_and_inner_apply_eq_zero
    (𝔫 : LieSubalgebra 𝕜 (End 𝕜 V)) (hnil : ∀ x ∈ 𝔫, IsNilpotent x) {T : ι → End 𝕜 V}
    (hT : ∀ i, (T i).IsSymmetric) (hcomm : Pairwise (Function.onFun Commute T))
    (h𝔫 : ∀ i, ∀ x ∈ 𝔫, ⁅T i, x⁆ ∈ 𝔫) :
    ∃ (b : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) (χ : ι → Fin (finrank 𝕜 V) → 𝕜),
      (∀ i j, T i (b j) = χ i j • b j) ∧ ∀ x ∈ 𝔫, ∀ i j, j ≤ i → ⟪b i, x (b j)⟫_𝕜 = 0 := by
  obtain ⟨F, hF0, hFs, hFmono, m, hm⟩ := 𝔫.exists_filtration_of_forall_isNilpotent hnil
  have hTF (i : ι) (k : ℕ) : ∀ v ∈ F k, T i v ∈ F k := by
    induction k with
    | zero => simp [hF0]
    | succ k ih =>
      refine fun v hv ↦ hFs.2 fun x hx ↦ ?_
      have h : x (T i v) = T i (x v) - ⁅T i, x⁆ v := by
        simp [LieRing.of_associative_ring_bracket]
      rw [h]
      exact sub_mem (ih _ (hFs.1 hv x hx)) (hFs.1 hv _ (h𝔫 i x hx))
  -- joint eigenvectors of the `T i` and of the orthogonal projections onto the `F k`
  let P : ℕ → End 𝕜 V := fun k ↦ (F k).starProjection
  have hP (k : ℕ) : (P k).IsSymmetric := (F k).starProjection_isSymmetric
  have hcommP {S : End 𝕜 V} (hS : S.IsSymmetric) {k : ℕ} (h : ∀ v ∈ F k, S v ∈ F k) :
      Commute S (P k) :=
    LinearMap.ext fun v ↦ (hS.starProjection_apply_comm h v).symm
  have hPP {k l : ℕ} (hkl : k ≤ l) : Commute (P l) (P k) := hcommP (hP l) fun v hv ↦ by
    have h : P l v = v := Submodule.starProjection_eq_self_iff.2 (hFmono hkl hv)
    rwa [h]
  obtain ⟨b, χ, hb⟩ :=
    LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      (T := Sum.elim T P) (by rintro (i | k); exacts [hT i, hP k]) (by
        rintro (i | k) (j | l) hij
        · exact hcomm (by simpa using hij)
        · exact hcommP (hT i) (hTF i l)
        · exact (hcommP (hT j) (hTF j k)).symm
        · exact (le_total k l).elim (fun h ↦ (hPP h).symm) hPP) (Fintype.card_fin _)
  -- each basis vector lies in `F k` or is orthogonal to it
  have hdich (j : Fin (finrank 𝕜 V)) (k : ℕ) : b j ∈ F k ∨ b j ∈ (F k)ᗮ := by
    have h : (F k).starProjection (b j) = χ (.inr k) j • b j := hb (.inr k) j
    by_cases h0 : χ (.inr k) j = 0
    · exact .inr ((F k).starProjection_apply_eq_zero_iff.1 (by rw [h, h0, zero_smul]))
    · refine .inl ?_
      rw [← inv_smul_smul₀ h0 (b j), ← h]
      exact (F k).smul_mem _ (Submodule.starProjection_apply_mem _ _)
  have hex (j : Fin (finrank 𝕜 V)) : ∃ k, b j ∈ F k := ⟨m, hm ▸ Submodule.mem_top⟩
  classical
  let ℓ : Fin (finrank 𝕜 V) → ℕ := fun j ↦ Nat.find (hex j)
  -- operators of `𝔫` strictly lower the level
  have hℓ {x : End 𝕜 V} (hx : x ∈ 𝔫) {i j : Fin (finrank 𝕜 V)} (hij : ℓ j ≤ ℓ i) :
      ⟪b i, x (b j)⟫_𝕜 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, ℓ j = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦
      b.orthonormal.ne_zero j ((Submodule.mem_bot 𝕜).1 (hF0 ▸ h0 ▸ Nat.find_spec (hex j)))
    have hxk : x (b j) ∈ F k := hFs.1 (hk ▸ Nat.find_spec (hex j)) x hx
    have hik : b i ∉ F k := Nat.find_min (hex i) (show k < ℓ i by omega)
    exact Submodule.inner_left_of_mem_orthogonal hxk ((hdich i k).resolve_left hik)
  let σ := Tuple.sort ℓ
  refine ⟨b.reindex σ.symm, fun i j ↦ χ (.inl i) (σ j), fun i j ↦ ?_, fun x hx i j hij ↦ ?_⟩
  · simpa using hb (.inl i) (σ j)
  · simpa using hℓ hx (Tuple.monotone_sort ℓ hij)

end LieSubalgebra
