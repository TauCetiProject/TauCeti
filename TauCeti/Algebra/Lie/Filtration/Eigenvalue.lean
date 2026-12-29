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
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.Order.SupIndep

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

* `TauCeti.LieFiltration.ofEigenspaceAd_layer_le_iff`: a submodule contains layer `i` exactly when
  it contains the eigenspaces of `ad h` at the integers `j ≥ i`.
* `TauCeti.LieFiltration.ofEigenspaceAd_layer_inf_layer_neg`: the layer `i` of `h` and the layer
  `-i` of `-h` meet in the eigenspace of `ad h` at `i`.
* `TauCeti.LieFiltration.isCompl_ofEigenspaceAd_layer_layer_neg`: the layer `i + 1` of `h` and the
  layer `-i` of `-h` are complementary if some layer of `h` is everything.
* `IsSl2Triple.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot`: the filtration of the neutral element
  of an `sl₂` triple is exhaustive and separated.
* `IsSl2Triple.isCompl_ofEigenspaceAd_layer_two_layer_neg_zero`: the decomposition `𝔤 = 𝔫 ⊕ 𝔟₋` for
  a principal triple.
-/

public section

open LieAlgebra

namespace TauCeti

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
        (by
          rw [ad_eq_toEnd] at hy ⊢
          simpa using lie_mem_eigenspace_toEnd_add hx hy))) hx hy) hx hy

/-- Layer `i` is the sum of the eigenspaces of `ad h` at the integers `j ≥ i`. -/
theorem ofEigenspaceAd_layer (h : L) (i : ℤ) :
    (ofEigenspaceAd R h).layer i = ⨆ (j : ℤ) (_ : i ≤ j), (ad R L h).eigenspace (j : R) :=
  (rfl)

/-- The eigenspace of `ad h` at an integer `j ≥ i` lies in layer `i`. -/
theorem eigenspace_ad_le_ofEigenspaceAd_layer (h : L) {i j : ℤ} (hij : i ≤ j) :
    (ad R L h).eigenspace (j : R) ≤ (ofEigenspaceAd R h).layer i :=
  le_iSup₂_of_le j hij le_rfl

/-- The centralizer of `h` lies in layer `0`. -/
theorem eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero (h : L) :
    (ad R L h).eigenspace 0 ≤ (ofEigenspaceAd R h).layer 0 := by
  simpa using eigenspace_ad_le_ofEigenspaceAd_layer (R := R) h (le_refl 0)

/-- A submodule contains layer `i` exactly when it contains the eigenspaces of `ad h` at the
integers `j ≥ i`. -/
theorem ofEigenspaceAd_layer_le_iff {h : L} {i : ℤ} {p : Submodule R L} :
    (ofEigenspaceAd R h).layer i ≤ p ↔ ∀ j : ℤ, i ≤ j → (ad R L h).eigenspace (j : R) ≤ p :=
  iSup₂_le_iff

/-- Layer `i` of the descending filtration of `h` is the step `-i` of the increasing weight
filtration of `-h` on the adjoint module. -/
theorem ofEigenspaceAd_layer_eq_weightFiltration (h : L) (i : ℤ) :
    (ofEigenspaceAd R h).layer i = weightFiltration R (-h) L (-i) := by
  simp only [ofEigenspaceAd_layer, weightFiltration_def, ← ad_eq_toEnd, map_neg,
    Module.End.eigenspace_neg, ← Int.cast_neg]
  exact (Equiv.neg ℤ).iSup_congr fun j ↦ by simp

/-- Layer `i` is spanned by the eigenspace of `ad h` at `i` and layer `i + 1`. -/
theorem ofEigenspaceAd_layer_eq_eigenspace_sup (h : L) (i : ℤ) :
    (ofEigenspaceAd R h).layer i =
      (ad R L h).eigenspace (i : R) ⊔ (ofEigenspaceAd R h).layer (i + 1) := by
  simp only [ofEigenspaceAd_layer, Int.add_one_le_iff, le_iff_eq_or_lt (a := i), iSup_or,
    iSup_sup_eq, iSup_iSup_eq_right]

/-- Layer `-i` of the filtration of `-h` is the sum of the eigenspaces of `ad h` at the integers
`j ≤ i`. -/
theorem ofEigenspaceAd_neg_layer_neg (h : L) (i : ℤ) :
    (ofEigenspaceAd R (-h)).layer (-i) =
      ⨆ (j : ℤ) (_ : j ≤ i), (ad R L h).eigenspace (j : R) := by
  rw [ofEigenspaceAd_layer]
  exact (Equiv.neg ℤ).iSup_congr fun j ↦ by simp [Module.End.eigenspace_neg, neg_le]

/-- **Opposite filtrations meet in the eigenspaces.** Layer `i` of the filtration of `h` is the sum
of the eigenspaces of `ad h` at the integers `j ≥ i`, and layer `-i` of the filtration of `-h` is
the sum of those at the integers `j ≤ i`. Their intersection is the eigenspace at `i`. For `i = 0`
and the neutral element of a principal `sl₂` triple this says that two opposite Borel subalgebras
meet in a Cartan subalgebra. -/
theorem ofEigenspaceAd_layer_inf_layer_neg [IsDomain R] [CharZero R] [Module.IsTorsionFree R L]
    (h : L) (i : ℤ) :
    (ofEigenspaceAd R h).layer i ⊓ (ofEigenspaceAd R (-h)).layer (-i) =
      (ad R L h).eigenspace (i : R) := by
  have hind := (ad R L h).eigenspaces_iSupIndep.comp (f := fun j : ℤ ↦ (j : R)) Int.cast_injective
  rw [ofEigenspaceAd_neg_layer_neg, ofEigenspaceAd_layer]
  refine (hind.biSup_inf_biSup {j | i ≤ j} {j | j ≤ i}).trans ?_
  have hI : {j : ℤ | i ≤ j} ∩ {j | j ≤ i} = {i} := by
    ext j
    simp [le_antisymm_iff, and_comm]
  rw [hI, iSup_singleton, Function.comp_apply]

/-- **Opposite filtrations are transverse.** If some layer of the filtration of `h` is everything,
then the sum of the eigenspaces of `ad h` at the integers `j ≥ i + 1` is a complement of the sum of
those at the integers `j ≤ i`. -/
theorem isCompl_ofEigenspaceAd_layer_layer_neg [IsDomain R] [CharZero R] [Module.IsTorsionFree R L]
    {h : L} {M : ℤ} (hM : (ofEigenspaceAd R h).layer M = ⊤) (i : ℤ) :
    IsCompl ((ofEigenspaceAd R h).layer (i + 1)) ((ofEigenspaceAd R (-h)).layer (-i)) := by
  have hind := (ad R L h).eigenspaces_iSupIndep.comp (f := fun j : ℤ ↦ (j : R)) Int.cast_injective
  rw [ofEigenspaceAd_neg_layer_neg, ofEigenspaceAd_layer]
  refine ⟨hind.disjoint_biSup_biSup (s := {j | i + 1 ≤ j}) (t := {j | j ≤ i})
    (Set.disjoint_left.2 fun j hj hj' ↦ ?_), codisjoint_iff_le_sup.2 ?_⟩
  · simp only [Set.mem_ofPred_eq] at hj hj'
    omega
  · rw [← hM, ofEigenspaceAd_layer_le_iff]
    intro j _
    obtain hj | hj := le_or_gt j i
    · exact le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)
    · exact le_sup_of_le_left (le_iSup₂_of_le j (Int.add_one_le_iff.2 hj) le_rfl)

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

open TauCeti LieAlgebra in
/-- For an `sl₂` triple `(h, e, f)` such that `1` is not an eigenvalue of `ad h`, for example a
principal triple, the elements of weight at least `2` are a complement of those of nonpositive
weight. For a principal triple this is the decomposition `𝔤 = 𝔫 ⊕ 𝔟₋`. -/
theorem IsSl2Triple.isCompl_ofEigenspaceAd_layer_two_layer_neg_zero {K L : Type*} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {h e f : L}
    (t : IsSl2Triple h e f) (h1 : (ad K L h).eigenspace 1 = ⊥) :
    IsCompl ((LieFiltration.ofEigenspaceAd K h).layer 2)
      ((LieFiltration.ofEigenspaceAd K (-h)).layer 0) := by
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  have h := LieFiltration.isCompl_ofEigenspaceAd_layer_layer_neg hM 0
  rwa [LieFiltration.ofEigenspaceAd_layer_eq_eigenspace_sup, zero_add, Int.cast_one, h1,
    bot_sup_eq, neg_zero] at h
