/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.Basic
public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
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
  layer `-i` of `-h` are complementary if the eigenspaces of `ad h` at the integers span `L`, for a
  torsion-free `L` over a domain of characteristic zero.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_ofEigenspaceAd_layer`: an invariant form
  pairs the layers `i` and `j` to zero if `0 < i + j`, and
  `LinearMap.BilinForm.lieInvariant.baseChange_apply_eq_zero_of_mem_ofEigenspaceAd_layer` is the
  same statement after extension of scalars.
* `IsSl2Triple.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot`: the filtration of the neutral element
  of an `sl₂` triple is exhaustive and separated.
* `IsSl2Triple.isCompl_ofEigenspaceAd_layer_layer_neg`: these layers are complementary for the
  neutral element of an `sl₂` triple. For `i = 0` and a principal triple this is the decomposition
  `𝔤 = 𝔫 ⊕ 𝔟₋`.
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
  simpa only [ofEigenspaceAd_layer, Int.add_one_le_iff] using
    biSup_ge_eq_sup (fun j : ℤ ↦ (ad R L h).eigenspace (j : R)) i

/-- Layer `-i` of the filtration of `-h` is the sum of the eigenspaces of `ad h` at the integers
`j ≤ i`. -/
theorem ofEigenspaceAd_neg_layer_neg (h : L) (i : ℤ) :
    (ofEigenspaceAd R (-h)).layer (-i) =
      ⨆ (j : ℤ) (_ : j ≤ i), (ad R L h).eigenspace (j : R) := by
  simpa only [neg_neg, weightFiltration_def, ← ad_eq_toEnd] using
    ofEigenspaceAd_layer_eq_weightFiltration (R := R) (-h) (-i)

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

/-- **Opposite filtrations are transverse.** Let `L` be torsion-free over a domain `R` of
characteristic zero. If the eigenspaces of `ad h` at the integers span `L`, then the sum of those at
the integers `j ≥ i + 1` is a complement of the sum of those at the integers `j ≤ i`. -/
theorem isCompl_ofEigenspaceAd_layer_layer_neg [IsDomain R] [CharZero R] [Module.IsTorsionFree R L]
    {h : L} (htop : ⨆ j : ℤ, (ad R L h).eigenspace (j : R) = ⊤) (i : ℤ) :
    IsCompl ((ofEigenspaceAd R h).layer (i + 1)) ((ofEigenspaceAd R (-h)).layer (-i)) := by
  have hind := (ad R L h).eigenspaces_iSupIndep.comp (f := fun j : ℤ ↦ (j : R)) Int.cast_injective
  rw [ofEigenspaceAd_neg_layer_neg, ofEigenspaceAd_layer]
  simpa [Int.lt_add_one_iff] using hind.isCompl_biSup_biSup_compl htop {j | i + 1 ≤ j}

end LieFiltration

end TauCeti

open TauCeti LinearMap.BilinForm in
/-- **An invariant form pairs weights with positive sum to zero**: `Φ x y = 0` if `x` has weight at
least `i` and `y` has weight at least `j` for `ad h`, where `0 < i + j`. -/
theorem LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_ofEigenspaceAd_layer {R L : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [LieRing L] [LieAlgebra R L]
    {Φ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L) {h x y : L} {i j : ℤ} (hij : 0 < i + j)
    (hx : x ∈ (LieFiltration.ofEigenspaceAd R h).layer i)
    (hy : y ∈ (LieFiltration.ofEigenspaceAd R h).layer j) : Φ x y = 0 := by
  suffices hle : (LieFiltration.ofEigenspaceAd R h).layer i ≤
      Φ.flip.orthogonal ((LieFiltration.ofEigenspaceAd R h).layer j) by
    simpa only [LinearMap.BilinForm.flip_apply] using mem_orthogonal_iff.1 (hle hx) y hy
  refine LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun m hm u hu ↦
    mem_orthogonal_iff.2 fun w hw ↦ ?_
  rw [LinearMap.BilinForm.flip_apply]
  suffices hle : (LieFiltration.ofEigenspaceAd R h).layer j ≤ LinearMap.ker (Φ u) from
    LinearMap.mem_ker.1 (hle hw)
  refine LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun n hn v hv ↦ LinearMap.mem_ker.2 ?_
  rw [LieAlgebra.ad_eq_toEnd] at hu hv
  exact (hΦ.isSkewAdjoint_toEnd h).apply_eq_zero_of_mem_genEigenspace
    (.of_ne_zero (by exact_mod_cast (by omega : m + n ≠ 0))) hu hv

open TauCeti TensorProduct in
/-- **An invariant form pairs weights with positive sum to zero, after extension of scalars**: the
extension of `Φ` to `A ⊗[R] L` vanishes on the extensions of the layers `i` and `j` if
`0 < i + j`. -/
theorem LinearMap.BilinForm.lieInvariant.baseChange_apply_eq_zero_of_mem_ofEigenspaceAd_layer
    {R L A : Type*} [CommRing R] [IsDomain R] [CharZero R] [LieRing L] [LieAlgebra R L]
    [CommRing A] [Algebra R A] {Φ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L) {h : L}
    {i j : ℤ} (hij : 0 < i + j) {x y : A ⊗[R] L}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd R h).layer i).baseChange A)
    (hy : y ∈ ((LieFiltration.ofEigenspaceAd R h).layer j).baseChange A) :
    Φ.baseChange A x y = 0 := by
  suffices hle : ((LieFiltration.ofEigenspaceAd R h).layer i).baseChange A ≤
      LinearMap.ker (LinearMap.flip (Φ.baseChange A) y) from LinearMap.mem_ker.1 (hle hx)
  refine Submodule.baseChange_le_iff_le_comap.2 fun u hu ↦ ?_
  suffices hle : ((LieFiltration.ofEigenspaceAd R h).layer j).baseChange A ≤
      LinearMap.ker (Φ.baseChange A (1 ⊗ₜ u)) from LinearMap.mem_ker.1 (hle hy)
  refine Submodule.baseChange_le_iff_le_comap.2 fun v hv ↦ ?_
  simp [LinearMap.BilinForm.baseChange_tmul,
    hΦ.apply_eq_zero_of_mem_ofEigenspaceAd_layer hij hu hv]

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
/-- For the neutral element `h` of an `sl₂` triple, the elements of weight at least `i + 1` are a
complement of those of weight at most `i`. For `i = 0` and a principal triple this is the
decomposition `𝔤 = 𝔫 ⊕ 𝔟₋`. -/
theorem IsSl2Triple.isCompl_ofEigenspaceAd_layer_layer_neg {K L : Type*} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {h e f : L}
    (t : IsSl2Triple h e f) (i : ℤ) :
    IsCompl ((LieFiltration.ofEigenspaceAd K h).layer (i + 1))
      ((LieFiltration.ofEigenspaceAd K (-h)).layer (-i)) := by
  refine LieFiltration.isCompl_ofEigenspaceAd_layer_layer_neg ?_ i
  rw [ad_eq_toEnd]
  exact iSup_eigenspace_toEnd_intCast_eq_top t
