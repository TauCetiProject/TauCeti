/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Basic
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# The filtration of a Lie algebra by the eigenvalues of `ad h`

An element `h` of a Lie algebra `L` over a commutative ring `R` defines a descending filtration of
`L` indexed by `ℤ`, whose layer `i` is the sum of the eigenspaces of `ad h` at the integers `j ≥ i`.
The bracket adds eigenvalues, so this is a `TauCeti.LieFiltration`. When `h` is the neutral element
of an `sl₂` triple in a finite-dimensional Lie algebra over a field of characteristic zero, `ad h`
is diagonalizable with integer eigenvalues, so a layer of sufficiently negative index is all of `L`
and a layer of sufficiently positive index vanishes. For the neutral element of a principal triple
the layers `0` and `2` are the Borel subalgebra and its nilradical.

This is the descending counterpart, for the adjoint module, of the increasing weight filtration
`TauCeti.weightFiltration` of a Lie module: layer `i` is the step `-i` for the element `-h`
(`TauCeti.LieFiltration.ofEigenspaceAd_layer_eq_weightFiltration`).

## Main definitions

* `TauCeti.LieFiltration.ofEigenspaceAd`: the filtration by the integer eigenvalues of `ad h`.

## Main results

* `TauCeti.eigenspace_ad_eq_eigenspace_toEnd_neg`: the eigenspaces of `ad h` in terms of `-h`.
* `TauCeti.LieFiltration.ofEigenspaceAd_layer_le_iff`: a submodule contains layer `i` exactly when
  it contains the eigenspaces of `ad h` at the integers `j ≥ i`.
* `IsSl2Triple.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot`: the filtration of the neutral element
  of an `sl₂` triple is exhaustive and separated.
-/

public section

open LieAlgebra

namespace TauCeti

/-- The eigenspace of `ad h` at `μ` is the eigenspace of the action of `-h` at `-μ`. -/
theorem eigenspace_ad_eq_eigenspace_toEnd_neg {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h : L) (μ : R) :
    (ad R L h).eigenspace μ = (LieModule.toEnd R L L (-h)).eigenspace (-μ) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply,
    neg_lie, neg_smul, neg_inj, ad_apply]

namespace LieFiltration

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R) in
/-- **The filtration by the integer eigenvalues of `ad h`.** Layer `i` is the sum of the eigenspaces
of `ad h` at the integers `j ≥ i`. -/
def ofEigenspaceAd (h : L) : LieFiltration ℤ R L where
  layer i := ⨆ (j : ℤ) (_ : i ≤ j), (ad R L h).eigenspace (j : R)
  antitone _ _ hij := iSup₂_mono' fun j hj ↦ ⟨j, hij.trans hj, le_rfl⟩
  lie_mem hx hy := lie_mem_of_mem_iSup _ _ _ (fun i j _ hx _ hy ↦
    lie_mem_of_mem_iSup _ _ _ (fun hi hj x hx y hy ↦ Submodule.mem_iSup_of_mem (i + j)
      (Submodule.mem_iSup_of_mem (add_le_add hi hj)
        (by simpa using lie_mem_eigenspace_toEnd_add hx hy))) hx hy) hx hy

/-- Layer `i` is the sum of the eigenspaces of `ad h` at the integers `j ≥ i`. -/
theorem ofEigenspaceAd_layer (h : L) (i : ℤ) :
    (ofEigenspaceAd R h).layer i = ⨆ (j : ℤ) (_ : i ≤ j), (ad R L h).eigenspace (j : R) :=
  (rfl)

/-- The eigenspace of `ad h` at an integer `j ≥ i` lies in layer `i`. -/
theorem eigenspace_ad_le_ofEigenspaceAd_layer (h : L) {i j : ℤ} (hij : i ≤ j) :
    (ad R L h).eigenspace (j : R) ≤ (ofEigenspaceAd R h).layer i :=
  le_iSup₂_of_le j hij le_rfl

/-- A submodule contains layer `i` exactly when it contains the eigenspaces of `ad h` at the
integers `j ≥ i`. -/
theorem ofEigenspaceAd_layer_le_iff {h : L} {i : ℤ} {p : Submodule R L} :
    (ofEigenspaceAd R h).layer i ≤ p ↔ ∀ j : ℤ, i ≤ j → (ad R L h).eigenspace (j : R) ≤ p :=
  iSup₂_le_iff

/-- Layer `i` of the descending filtration of `h` is the step `-i` of the increasing weight
filtration of `-h` on the adjoint module. -/
theorem ofEigenspaceAd_layer_eq_weightFiltration (h : L) (i : ℤ) :
    (ofEigenspaceAd R h).layer i = weightFiltration R (-h) L (-i) := by
  simp only [ofEigenspaceAd_layer, weightFiltration_def, eigenspace_ad_eq_eigenspace_toEnd_neg h,
    ← Int.cast_neg]
  exact (Equiv.neg ℤ).iSup_congr fun j ↦ by simp

end LieFiltration

end TauCeti

open TauCeti in
/-- For the neutral element `h` of an `sl₂` triple in a finite-dimensional Lie algebra over a field
of characteristic zero, the filtration by the eigenvalues of `ad h` has a full layer and a vanishing
layer. -/
theorem IsSl2Triple.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot {K L : Type*} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {h e f : L}
    (t : IsSl2Triple h e f) :
    ∃ M N : ℤ, (LieFiltration.ofEigenspaceAd K h).layer M = ⊤ ∧
      (LieFiltration.ofEigenspaceAd K h).layer N = ⊥ := by
  obtain ⟨n, hn⟩ := t.symm.isSl2TripleOrZero.exists_weightFiltration_eq_bot_and_eq_top
    (K := K) (M := L)
  refine ⟨-n, n + 1, ?_, ?_⟩
  · rw [LieFiltration.ofEigenspaceAd_layer_eq_weightFiltration, (hn _).2 (by simp)]
  · rw [LieFiltration.ofEigenspaceAd_layer_eq_weightFiltration, (hn _).1 (by omega)]
