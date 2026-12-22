/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.DirectSum.Module
import TauCeti.LinearAlgebra.Basis.Filtration
import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic
import TauCeti.Order.Directed

/-!
# Eigenbases adapted to invariant filtrations

A diagonalizable endomorphism of a finite-dimensional vector space has an eigenbasis adapted
to any exhaustive separated descending integer filtration it preserves. We first adapt bases
inside each eigenspace and then collect them into one basis of the whole space. The resulting
weight of a basis vector is its largest filtration index, and membership of an arbitrary
vector in any filtration term is read off from its coordinates.

This is the linear-algebra step for choosing a basis of local solutions with diagonal
monodromy and prescribed valuation filtration, including repeated eigenvalues.

## References

* A. A. Bolibrukh, *The Riemann–Hilbert problem*, Russian Math. Surveys 45 (1990),
  1–58, §§2.1–2.2 (associated bases and the valuation filtration).
-/

public section

open Module Submodule

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An eigenbasis adapted to a finite descending invariant filtration. The natural-number weights
are positive. The basis vectors of weight strictly greater than k span the kth filtration term.
The eigenspace spanning assumption allows diagonalization over the given field. -/
theorem exists_basis_weight_apply_eq_smul_of_antitone {f : End K V}
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤)
    (F : ℕ → Submodule K V) (hF : Antitone F) (hzero : F 0 = ⊤) (N : ℕ)
    (hN : F N = ⊥) (hinv : ∀ k x, x ∈ F k → f x ∈ F k) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℕ)
      (d : Fin (finrank K V) → K),
      (∀ i, 0 < w i ∧ w i ≤ N) ∧ (∀ i, f (b i) = d i • b i) ∧
      ∀ k x, x ∈ F k ↔ ∀ i, w i ≤ k → b.repr x i = 0 := by
  classical
  let E := f.eigenspace
  let G (μ : K) (k : ℕ) := (F k).comap (E μ).subtype
  have hex (μ : K) := TauCeti.exists_basis_weight_of_antitone (G μ)
    (fun _ _ h ↦ Submodule.comap_mono (hF h)) (by simp [G, hzero]) N
    (by simp [G, hN, Submodule.ker_subtype])
  choose a w hw hmem using hex
  have hint : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep hf
  let b₀ := hint.collectedBasis a
  let e := b₀.indexEquiv (Module.finBasis K V)
  let b := b₀.reindex e
  refine ⟨b, fun i ↦ w (e.symm i).1 (e.symm i).2, fun i ↦ (e.symm i).1,
    fun i ↦ hw _ _, fun i ↦ ?_, fun k x ↦ ?_⟩
  · dsimp only [b]
    rw [Basis.reindex_apply]
    exact mem_eigenspace_iff.mp (hint.collectedBasis_mem a (e.symm i))
  have hspan : F k = span K (b₀ '' {i | k < w i.1 i.2}) := by
    refine le_antisymm (f.le_of_forall_mem_eigenspace (by rw [hf]; exact le_top)
      (hinv k) fun μ y hy he ↦ ?_) (span_le.mpr ?_)
    · apply b₀.mem_span_image_iff_repr_eq_zero.mpr
      intro i hi
      have hi' : w i.1 i.2 ≤ k := le_of_not_gt hi
      rcases i with ⟨ν, j⟩
      by_cases hμν : μ = ν
      · subst ν
        rw [hint.collectedBasis_repr_of_mem a he]
        exact (hmem μ k ⟨y, he⟩).mp hy j hi'
      · exact hint.collectedBasis_repr_of_mem_ne a hμν he
    · rintro _ ⟨⟨μ, j⟩, hj, rfl⟩
      have hj' : k < w μ j := hj
      have h := (hmem μ k (a μ j)).mpr fun l hl ↦ by
        have hne : j ≠ l := fun h ↦ by subst l; omega
        simp [Basis.repr_self, hne]
      simpa [b₀, G] using h
  rw [hspan, b₀.mem_span_image_iff_repr_eq_zero]
  simpa [b, not_lt] using e.symm.forall_congr_right.symm

/-- An exhaustive separated descending integer filtration preserved by a diagonalizable
endomorphism admits an eigenbasis with integral valuation weights. A vector belongs to a
filtration term exactly when every coordinate of strictly smaller weight is zero. -/
theorem exists_basis_intWeight_apply_eq_smul_of_antitone {f : End K V}
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤)
    (F : ℤ → Submodule K V) (hF : Antitone F)
    (hexhaustive : ⨆ k, F k = ⊤) (hseparated : ⨅ k, F k = ⊥)
    (hinv : ∀ k x, x ∈ F k → f x ∈ F k) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℤ)
      (d : Fin (finrank K V) → K),
      (∀ i, f (b i) = d i • b i) ∧
      ∀ k x, x ∈ F k ↔ ∀ i, w i < k → b.repr x i = 0 := by
  -- Finite-dimensional subspaces satisfy both chain conditions, so the extreme terms occur.
  have hdir₁ : Directed (· ≥ ·) (fun k ↦ OrderDual.toDual (F k)) :=
    fun i j ↦ ⟨min i j, hF (min_le_left _ _), hF (min_le_right _ _)⟩
  obtain ⟨a, ha⟩ := hdir₁.exists_eq_iInf
  have ha' : F a = ⊤ := ha.trans hexhaustive
  have hdir₂ : Directed (· ≥ ·) F :=
    fun i j ↦ ⟨max i j, hF (le_max_left _ _), hF (le_max_right _ _)⟩
  obtain ⟨c, hc⟩ := hdir₂.exists_eq_iInf
  have hc' : F c = ⊥ := hc.trans hseparated
  let N := (c - a).toNat
  have hN : F (a + N) = ⊥ := by
    apply bot_unique
    rw [← hc']
    exact hF (by dsimp [N]; omega)
  obtain ⟨b, v, d, hv, hd, hmem⟩ :=
    exists_basis_weight_apply_eq_smul_of_antitone hf (fun k : ℕ ↦ F (a + k))
      (fun i j hij ↦ hF (by omega)) (by simpa using ha') N hN
      (fun k x hx ↦ hinv _ x hx)
  refine ⟨b, fun i ↦ a + v i - 1, d, hd, fun k x ↦ ?_⟩
  by_cases hk : a ≤ k
  · have he : a + ((k - a).toNat : ℤ) = k := by omega
    rw [← he, hmem]
    dsimp only
    constructor
    · intro H i hi
      exact H i (by omega)
    · intro H i hi
      exact H i (by omega)
  · have htop : F k = ⊤ := top_unique (ha' ▸ hF (by omega : k ≤ a))
    simp only [htop, Submodule.mem_top, true_iff]
    intro i hi
    have := (hv i).1
    omega

end Module.End
