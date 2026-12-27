/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# The increasing weight filtration of a zero-inclusive triple

Let `h` be an element of a Lie algebra `L` over `K` and `M` an `L`-module, and write
`M_j = ker(h - j)` for the eigenspace of the action of `h` at the integer `j`. The weight
filtration `TauCeti.weightFiltration K h M` is the increasing family of submodules

`W_i(M) = ∑_(j ≤ i) M_j`,  `i ∈ ℤ`.

When `h` is the neutral element of a zero-inclusive `sl₂` triple `(h, e, f)`
(`TauCeti.IsSl2TripleOrZero`) and `M` is finite-dimensional over a field of characteristic zero,
`h` acts diagonalisably with integer eigenvalues, so `W_i(M)` is zero for `i` sufficiently negative
and all of `M` for `i` sufficiently positive; `e` raises the index by two, `f` lowers it by two,
`W_i` is the direct sum of `W_(i-1)` and `M_i`, and `h` acts on `W_i` by `i` modulo `W_(i-1)`.
These are the defining properties
of an `SL(2)`-type filtration in the sense of Ciubotaru–Harris. Each step is a subspace, generally
not an `L`-submodule: in the adjoint module of `sl₂`, `W_(-2)` is the line through `f`, which `e`
does not preserve.

The filtration is the data through which a module remembers a triple: the dimensions of the steps
are the cumulative weight multiplicities of `M` restricted to `sl₂` along the triple, and the
recognition of triples up to inner automorphism compares these dimensions over all modules. The
transport lemmas `TauCeti.map_weightFiltration_eq_of_intertwine` and
`TauCeti.finrank_weightFiltration_eq_of_intertwine` say that a linear isomorphism intertwining the
two neutral elements preserves the filtration, and so its dimensions; Lie module maps preserve it
(`LieModuleHom.map_weightFiltration_le`).

The ordering is the increasing one of Ciubotaru–Harris: for the adjoint module of `sl₂` along its
standard triple the dimensions of `W_(-2), …, W_2` are `1, 1, 2, 2, 3`, whereas the decreasing
convention `∑_(j ≥ i) M_j` would give `3, 2, 2, 1, 1`.

## Main definitions

* `TauCeti.weightFiltration K h M i`: the sum of the eigenspaces of `h` on `M` at the integers
  `j ≤ i`.
* `LieModuleHom.weightFiltrationMap`: the linear map induced on each filtration step.

## Main results

* `TauCeti.mem_weightFiltration_iff`: the elements of the `i`-th step are the finite sums of
  eigenvectors of `h` at integers `j ≤ i`.
* `TauCeti.weightFiltration_mono`: the filtration is increasing.
* `TauCeti.weightFiltration_eq_sup`, `TauCeti.disjoint_weightFiltration_eigenspace` and
  `TauCeti.finrank_weightFiltration_sub_one_add_finrank_eigenspace`: the `i`-th step is the direct
  sum of the `(i - 1)`-th step and `M_i`, so its dimension exceeds that of the `(i - 1)`-th by
  `dim M_i`.
* `TauCeti.finrank_weightFiltration_eq_iff_finrank_eigenspace_eq`: two filtrations have the same
  dimension in every degree exactly when the eigenspaces at every integer have the same dimension.
* `TauCeti.weightFiltration_eq_span_image_of_apply_basis`,
  `TauCeti.weightFiltration_eq_top_iff_of_apply_basis` and
  `TauCeti.finrank_weightFiltration_eq_natCard_of_apply_basis`: if `h` acts diagonally in a basis
  with integer eigenvalues, the `i`-th step is spanned by the basis vectors of eigenvalue at most
  `i`, and its dimension counts them.
* `TauCeti.weightFiltration_eq_bot_iff` and `TauCeti.IsSl2TripleOrZero.weightFiltration_eq_top_iff`:
  the `i`-th step vanishes exactly when `h` has no eigenvalue `j ≤ i`, and is everything exactly
  when it has no eigenvalue `j > i`;
  `TauCeti.exists_weightFiltration_eq_bot` bounds the filtration of any element below and
  `TauCeti.IsSl2TripleOrZero.exists_weightFiltration_eq_bot_and_eq_top` bounds the filtration on
  both sides.
* `TauCeti.IsSl2TripleOrZero.lie_mem_weightFiltration_add_two`,
  `TauCeti.IsSl2TripleOrZero.lie_mem_weightFiltration_sub_two`, `TauCeti.lie_mem_weightFiltration`
  and `TauCeti.lie_sub_smul_mem_weightFiltration_sub_one`: `e`, `f` and `h` move the `i`-th step
  into the `(i + 2)`-th, the `(i - 2)`-th and itself, and `h - i` moves it into the `(i - 1)`-th.
* `TauCeti.weightFiltration_zero_eq_top_of_nonneg` and
  `TauCeti.weightFiltration_zero_eq_bot_of_neg`: the filtration of the zero triple has its only
  jump at `0`.
* `TauCeti.map_weightFiltration_le_of_eigenspace_shift`: a linear map moving each eigenspace at `j`
  into the eigenspace at `j + k` moves the `i`-th step into the `(i + k)`-th.
* `TauCeti.map_weightFiltration_le_of_intertwine`, `TauCeti.map_weightFiltration_eq_of_intertwine`,
  `TauCeti.finrank_weightFiltration_eq_of_intertwine` and `LieModuleHom.map_weightFiltration_le`:
  functoriality, with identity and composition laws `LieModuleHom.weightFiltrationMap_id` and
  `LieModuleHom.weightFiltrationMap_comp`, and preservation of injectivity
  `LieModuleHom.injective_weightFiltrationMap`.
* `LieSubmodule.map_weightFiltration_incl`: the filtration on a submodule is the intersection
  with the ambient filtration.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2, Definition 2.2.
-/

public section

open LieModule Module

namespace TauCeti

section Definition

variable (K : Type*) {L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (h : L)
  (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- **The increasing weight filtration of `h` on `M`.** Its `i`-th step is the sum of the
eigenspaces of the action of `h` on `M` at the integers `j ≤ i` (Ciubotaru–Harris, Definition 2.2).
For the neutral element of a zero-inclusive triple on a finite-dimensional module over a field of
characteristic zero these steps exhaust `M`
(`TauCeti.IsSl2TripleOrZero.exists_weightFiltration_eq_bot_and_eq_top`). -/
noncomputable def weightFiltration (i : ℤ) : Submodule K M :=
  ⨆ (j : ℤ) (_ : j ≤ i), (toEnd K L M h).eigenspace (j : K)

end Definition

/-! ### The filtration of an arbitrary element -/

section CommRing

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {h : L} {i j k : ℤ} {v : M}

/-- The defining formula of the `i`-th step: the sum of the eigenspaces of `h` at the integers
`j ≤ i`. -/
theorem weightFiltration_def (i : ℤ) :
    weightFiltration K h M i = ⨆ (j : ℤ) (_ : j ≤ i), (toEnd K L M h).eigenspace (j : K) :=
  (rfl)

/-- **Membership in a step.** A vector lies in the `i`-th step exactly when it is a finite sum of
eigenvectors of `h` at integers `j ≤ i`. -/
theorem mem_weightFiltration_iff :
    v ∈ weightFiltration K h M i ↔ ∃ g : ℤ →₀ M,
      (∀ j : ℤ, g j ∈ (toEnd K L M h).eigenspace (j : K)) ∧ (∀ j, i < j → g j = 0) ∧
        (g.sum fun _ w ↦ w) = v := by
  rw [weightFiltration_def, Submodule.mem_iSup_iff_exists_finsupp]
  refine exists_congr fun g ↦ ?_
  have key (j : ℤ) : g j ∈ ⨆ (_ : j ≤ i), (toEnd K L M h).eigenspace (j : K) ↔
      g j ∈ (toEnd K L M h).eigenspace (j : K) ∧ (i < j → g j = 0) := by
    rcases le_or_gt j i with hj | hj
    · simp [hj, hj.not_gt]
    · simp only [iSup_neg hj.not_ge, Submodule.mem_bot, hj, true_imp_iff]
      exact ⟨fun h0 ↦ ⟨h0 ▸ zero_mem _, h0⟩, And.right⟩
  simp only [key, forall_and, and_assoc]

/-- The eigenspace at an integer `j ≤ i` lies in the `i`-th step. -/
theorem eigenspace_le_weightFiltration (hj : j ≤ i) :
    (toEnd K L M h).eigenspace (j : K) ≤ weightFiltration K h M i :=
  le_iSup₂_of_le (f := fun (j : ℤ) (_ : j ≤ i) ↦ (toEnd K L M h).eigenspace (j : K)) j hj le_rfl

/-- The `i`-th step lies in a submodule exactly when every eigenspace at an integer `j ≤ i`
does. -/
theorem weightFiltration_le_iff {N : Submodule K M} :
    weightFiltration K h M i ≤ N ↔ ∀ j ≤ i, (toEnd K L M h).eigenspace (j : K) ≤ N :=
  iSup₂_le_iff

/-- **The weight filtration is increasing.** -/
theorem weightFiltration_mono : Monotone (weightFiltration K h M) := fun _ _ hik ↦
  weightFiltration_le_iff.2 fun _ hj ↦ eigenspace_le_weightFiltration (hj.trans hik)

/-- The `i`-th step lies in the `k`-th step for `i ≤ k`; the form of `TauCeti.weightFiltration_mono`
used by `gcongr`. -/
@[gcongr]
theorem weightFiltration_le_weightFiltration (hik : i ≤ k) :
    weightFiltration K h M i ≤ weightFiltration K h M k :=
  weightFiltration_mono hik

/-- The `i`-th step vanishes exactly when the eigenspaces at all integers `j ≤ i` do. -/
theorem weightFiltration_eq_bot_iff :
    weightFiltration K h M i = ⊥ ↔ ∀ j ≤ i, (toEnd K L M h).eigenspace (j : K) = ⊥ := by
  simp only [← le_bot_iff, weightFiltration_le_iff]

/-- **The `i`-th step is the `(i - 1)`-th step plus the eigenspace at `i`.** -/
theorem weightFiltration_eq_sup (i : ℤ) :
    weightFiltration K h M i =
      weightFiltration K h M (i - 1) ⊔ (toEnd K L M h).eigenspace (i : K) := by
  refine le_antisymm (weightFiltration_le_iff.2 fun j hj ↦ ?_)
    (sup_le (weightFiltration_mono (by omega)) (eigenspace_le_weightFiltration le_rfl))
  rcases hj.lt_or_eq with hj | rfl
  · exact le_sup_of_le_left (eigenspace_le_weightFiltration (by omega))
  · exact le_sup_right

/-- **A bound below.** If `h` has trivial eigenspaces at the integers `j` with `N < |j|`, then the
`i`-th step vanishes for `i < -N`. -/
theorem weightFiltration_eq_bot_of_lt_neg {N : ℕ}
    (hN : ∀ j : ℤ, (N : ℤ) < |j| → (toEnd K L M h).eigenspace (j : K) = ⊥) (hi : i < -N) :
    weightFiltration K h M i = ⊥ :=
  weightFiltration_eq_bot_iff.2 fun j hj ↦ hN j (lt_abs.2 (Or.inr (by omega)))

/-- **The filtration of `0`.** For `i ≥ 0` the `i`-th step of the filtration of `0` is
everything: the eigenspace of the zero endomorphism at `0` is the whole module. -/
@[simp]
theorem weightFiltration_zero_eq_top_of_nonneg (hi : 0 ≤ i) : weightFiltration K (0 : L) M i = ⊤ :=
  eq_top_iff.2 <| (by simp : ⊤ ≤ (toEnd K L M 0).eigenspace ((0 : ℤ) : K)).trans
    (eigenspace_le_weightFiltration hi)

/-- **The filtration of `0`.** For `i < 0` the `i`-th step of the filtration of `0` vanishes: the
zero endomorphism has no eigenvalue other than `0`. -/
@[simp]
theorem weightFiltration_zero_eq_bot_of_neg [IsDomain K] [CharZero K] [IsTorsionFree K M]
    (hi : i < 0) : weightFiltration K (0 : L) M i = ⊥ :=
  weightFiltration_eq_bot_iff.2 fun j hj ↦ by
    rw [map_zero]
    exact End.zero_eigenspace_eq_bot (by exact_mod_cast (by omega : j ≠ 0))

end CommRing

/-! ### Functoriality -/

section Intertwine

variable {K L L' M M' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LieRing L']
  [LieAlgebra K L'] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup M'] [Module K M'] [LieRingModule L' M'] [LieModule K L' M'] {h : L} {h' : L'}

/-- **Eigenspace shifts give filtration shifts.** A linear map `φ : M → M'` that moves the
eigenspace of `h` at each integer `j` into the eigenspace of `h'` at `j + k` moves the `i`-th step
for `h` into the `(i + k)`-th step for `h'`. -/
theorem map_weightFiltration_le_of_eigenspace_shift {φ : M →ₗ[K] M'} {k : ℤ}
    (hφ : ∀ j : ℤ, ∀ w ∈ (toEnd K L M h).eigenspace (j : K),
      φ w ∈ (toEnd K L' M' h').eigenspace ((j + k : ℤ) : K)) (i : ℤ) :
    (weightFiltration K h M i).map φ ≤ weightFiltration K h' M' (i + k) := by
  rw [Submodule.map_le_iff_le_comap, weightFiltration_le_iff]
  exact fun j hj w hw ↦ eigenspace_le_weightFiltration (by omega) (hφ j w hw)

/-- **Intertwining maps respect the filtration.** A linear map `φ : M → M'` with
`φ ⁅h, m⁆ = ⁅h', φ m⁆` sends the `i`-th step for `h` into the `i`-th step for `h'`. -/
theorem map_weightFiltration_le_of_intertwine {φ : M →ₗ[K] M'}
    (hφ : ∀ m, φ ⁅h, m⁆ = ⁅h', φ m⁆) (i : ℤ) :
    (weightFiltration K h M i).map φ ≤ weightFiltration K h' M' i := by
  have hcomm : toEnd K L' M' h' ∘ₗ φ = φ ∘ₗ toEnd K L M h := LinearMap.ext fun m ↦ by simp [hφ]
  simpa using map_weightFiltration_le_of_eigenspace_shift (k := 0)
    (fun j w hw ↦ by simpa using End.map_genEigenspace_le φ hcomm (j : K) 1 ⟨w, hw, rfl⟩) i

/-- **Intertwining isomorphisms identify the filtrations.** A linear isomorphism `φ : M ≃ M'` with
`φ ⁅h, m⁆ = ⁅h', φ m⁆` carries the `i`-th step for `h` onto the `i`-th step for `h'`. -/
theorem map_weightFiltration_eq_of_intertwine {φ : M ≃ₗ[K] M'}
    (hφ : ∀ m, φ ⁅h, m⁆ = ⁅h', φ m⁆) (i : ℤ) :
    (weightFiltration K h M i).map (φ : M →ₗ[K] M') = weightFiltration K h' M' i := by
  have hψ (m' : M') : φ.symm ⁅h', m'⁆ = ⁅h, φ.symm m'⁆ := by
    rw [φ.symm_apply_eq, hφ, φ.apply_symm_apply]
  refine le_antisymm (map_weightFiltration_le_of_intertwine hφ i) ?_
  rw [Submodule.map_equiv_eq_comap_symm, ← Submodule.map_le_iff_le_comap]
  exact map_weightFiltration_le_of_intertwine hψ i

/-- **Intertwining isomorphisms preserve the dimensions of the filtration.** -/
theorem finrank_weightFiltration_eq_of_intertwine {φ : M ≃ₗ[K] M'}
    (hφ : ∀ m, φ ⁅h, m⁆ = ⁅h', φ m⁆) (i : ℤ) :
    finrank K (weightFiltration K h M i) = finrank K (weightFiltration K h' M' i) := by
  rw [← map_weightFiltration_eq_of_intertwine hφ i, LinearEquiv.finrank_map_eq]

end Intertwine

/-- **Lie module maps respect the filtration.** A map of `L`-modules sends the `i`-th step of the
filtration of `h` on `M` into the `i`-th step of the filtration of `h` on `M'`. -/
theorem _root_.LieModuleHom.map_weightFiltration_le {K L M M' : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [AddCommGroup M'] [Module K M'] [LieRingModule L M'] [LieModule K L M']
    (g : M →ₗ⁅K,L⁆ M') (h : L) (i : ℤ) :
    (weightFiltration K h M i).map (g : M →ₗ[K] M') ≤ weightFiltration K h M' i :=
  map_weightFiltration_le_of_intertwine (fun m ↦ g.map_lie h m) i

/-! ### The action of the element itself -/

section Action

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {h : L} {i : ℤ} {v : M}

/-- **The action of `h` preserves every step.** -/
theorem lie_mem_weightFiltration (hv : v ∈ weightFiltration K h M i) :
    ⁅h, v⁆ ∈ weightFiltration K h M i := by
  simpa using map_weightFiltration_le_of_eigenspace_shift (φ := toEnd K L M h) (h' := h) (k := 0)
    (fun _ _ hw ↦ by simpa using lie_mem_eigenspace hw) i ⟨v, hv, rfl⟩

/-- **`h` acts by `i` on the `i`-th successive quotient.** For `v` in the `i`-th step,
`⁅h, v⁆ - i • v` lies in the `(i - 1)`-th step. -/
theorem lie_sub_smul_mem_weightFiltration_sub_one (hv : v ∈ weightFiltration K h M i) :
    ⁅h, v⁆ - (i : K) • v ∈ weightFiltration K h M (i - 1) := by
  rw [weightFiltration_eq_sup] at hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hb
  rw [lie_add, hb, smul_add, add_sub_add_comm, sub_self, add_zero]
  exact sub_mem (lie_mem_weightFiltration ha) (Submodule.smul_mem _ _ ha)

end Action

/-! ### Exactness of the successive quotients -/

section Domain

variable {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [IsTorsionFree K M] {h : L}

/-- **The `i`-th step meets the higher eigenspaces trivially.** For `i < j` the `i`-th step and the
eigenspace at `j` are disjoint, eigenspaces at distinct eigenvalues being independent. -/
theorem disjoint_weightFiltration_eigenspace {i j : ℤ} (hij : i < j) :
    Disjoint (weightFiltration K h M i) ((toEnd K L M h).eigenspace (j : K)) :=
  (((toEnd K L M h).eigenspaces_iSupIndep.comp (f := fun z : ℤ ↦ (z : K))
    Int.cast_injective).disjoint_biSup (y := Set.Iic i) (x := j) (by simpa using hij)).symm

end Domain

/-! ### An element diagonal in a basis -/

section Basis

variable {K L M ι : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] {h : L}
  (v : Basis ι K M) {n : ι → ℤ}

/-- **The filtration of an element diagonal in a basis.** If `h` acts on each vector of the basis
`v` by an integer `n k`, the `i`-th step is spanned by the basis vectors with `n k ≤ i`. -/
theorem weightFiltration_eq_span_image_of_apply_basis
    (hv : ∀ k, toEnd K L M h (v k) = (n k : K) • v k) (i : ℤ) :
    weightFiltration K h M i = Submodule.span K (v '' {k | n k ≤ i}) := by
  refine le_antisymm (weightFiltration_le_iff.2 fun j hj ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [v.eigenspace_eq_span_image hv]
    refine Submodule.span_mono (Set.image_mono fun k hk ↦ ?_)
    have hk : n k = j := by exact_mod_cast (hk : ((n k : ℤ) : K) = (j : K))
    exact (hk.trans_le hj : n k ≤ i)
  · rintro _ ⟨k, hk, rfl⟩
    exact eigenspace_le_weightFiltration hk (Module.End.mem_eigenspace_iff.2 (hv k))

/-- **When the filtration of a diagonal element is everything.** If `h` acts on each vector of
the basis `v` by an integer `n k`, the `i`-th step is the whole module exactly when `n k ≤ i` for
every `k`. -/
theorem weightFiltration_eq_top_iff_of_apply_basis
    (hv : ∀ k, toEnd K L M h (v k) = (n k : K) • v k) (i : ℤ) :
    weightFiltration K h M i = ⊤ ↔ ∀ k, n k ≤ i := by
  rw [weightFiltration_eq_span_image_of_apply_basis v hv]
  refine ⟨fun htop k ↦ ?_, fun hle ↦ ?_⟩
  · have hk : v k ∈ Submodule.span K (v '' {k | n k ≤ i}) := htop ▸ Submodule.mem_top
    simpa using v.mem_span_image.1 hk
  · rw [show {k | n k ≤ i} = Set.univ from Set.eq_univ_of_forall hle, Set.image_univ, v.span_eq]

/-- **The dimensions of the filtration of a diagonal element count basis vectors.** If `h` acts
on each vector of the basis `v` by an integer `n k`, the `i`-th step has dimension the number of
`k` with `n k ≤ i`. When there are infinitely many such `k` both sides are `0`. -/
theorem finrank_weightFiltration_eq_natCard_of_apply_basis
    (hv : ∀ k, toEnd K L M h (v k) = (n k : K) • v k) (i : ℤ) :
    finrank K (weightFiltration K h M i) = Nat.card {k // n k ≤ i} := by
  have hli : LinearIndependent K (v ∘ ((↑) : {k // n k ≤ i} → ι)) :=
    v.linearIndependent.comp _ Subtype.val_injective
  rw [weightFiltration_eq_span_image_of_apply_basis v hv, ← Subtype.range_coe_subtype,
    ← Set.range_comp, finrank, rank_span hli]
  exact Nat.card_range_of_injective hli.injective

end Basis

section Field

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
  [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]

/-- **The dimension jumps by the weight multiplicity.** For a finite-dimensional module the
dimension of the `i`-th step is that of the `(i - 1)`-th step plus that of the eigenspace at `i`. -/
theorem finrank_weightFiltration_sub_one_add_finrank_eigenspace (h : L) (i : ℤ) :
    finrank K (weightFiltration K h M (i - 1)) + finrank K ((toEnd K L M h).eigenspace (i : K)) =
      finrank K (weightFiltration K h M i) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq (weightFiltration K h M (i - 1))
    ((toEnd K L M h).eigenspace (i : K))
  rwa [← weightFiltration_eq_sup, (disjoint_weightFiltration_eigenspace (by omega)).eq_bot,
    finrank_bot, add_zero, eq_comm] at this

/-- **The filtration starts at zero.** On a finite-dimensional module, the steps of the filtration
of any element vanish below some index: only finitely many integers are eigenvalues. -/
theorem exists_weightFiltration_eq_bot (h : L) :
    ∃ N : ℤ, ∀ i ≤ N, weightFiltration K h M i = ⊥ := by
  obtain ⟨B, hB⟩ := (Submodule.finite_ne_bot_of_iSupIndep
    ((toEnd K L M h).eigenspaces_iSupIndep.comp (f := fun z : ℤ ↦ (z : K))
      Int.cast_injective)).bddBelow
  refine ⟨B - 1, fun i hi ↦ weightFiltration_eq_bot_iff.2 fun j hj ↦ ?_⟩
  by_contra hne
  have : B ≤ j := hB hne
  omega

variable {L' M' : Type*} [LieRing L'] [LieAlgebra K L'] [AddCommGroup M'] [Module K M']
  [LieRingModule L' M'] [LieModule K L' M'] [FiniteDimensional K M']

/-- **The dimensions of the filtration are the cumulative weight multiplicities.** For
finite-dimensional modules `M` over `L` and `M'` over `L'`, the filtrations of `h : L` and
`h' : L'` have the same dimension in every degree exactly when their eigenspaces at every integer
have the same dimension. -/
theorem finrank_weightFiltration_eq_iff_finrank_eigenspace_eq {h : L} {h' : L'} :
    (∀ i : ℤ, finrank K (weightFiltration K h M i) = finrank K (weightFiltration K h' M' i)) ↔
      ∀ i : ℤ, finrank K ((toEnd K L M h).eigenspace (i : K)) =
        finrank K ((toEnd K L' M' h').eigenspace (i : K)) := by
  have step (i : ℤ) :=
    finrank_weightFiltration_sub_one_add_finrank_eigenspace (K := K) (M := M) h i
  have step' (i : ℤ) :=
    finrank_weightFiltration_sub_one_add_finrank_eigenspace (K := K) (M := M') h' i
  refine ⟨fun H i ↦ by have := H i; have := H (i - 1); have := step i; have := step' i; omega,
    fun H ↦ ?_⟩
  -- Below the index `N` both filtrations vanish; above it, induct on the distance from `N`.
  obtain ⟨N, hN⟩ := exists_weightFiltration_eq_bot (K := K) (M := M) h
  obtain ⟨N', hN'⟩ := exists_weightFiltration_eq_bot (K := K) (M := M') h'
  have base (i : ℤ) (hi : i ≤ min N N') :
      finrank K (weightFiltration K h M i) = finrank K (weightFiltration K h' M' i) := by
    rw [hN i (by omega), hN' i (by omega), finrank_bot, finrank_bot]
  have above (n : ℕ) : finrank K (weightFiltration K h M (min N N' + n)) =
      finrank K (weightFiltration K h' M' (min N N' + n)) := by
    induction n with
    | zero => exact base _ (by simp)
    | succ n ih =>
      have h₁ := step (min N N' + (n + 1 : ℕ))
      have h₂ := step' (min N N' + (n + 1 : ℕ))
      have h₃ := H (min N N' + (n + 1 : ℕ))
      rw [show min N N' + ((n + 1 : ℕ) : ℤ) - 1 = min N N' + n by push_cast; ring] at h₁ h₂
      omega
  intro i
  rcases le_or_gt i (min N N') with hi | hi
  · exact base i hi
  obtain ⟨n, rfl⟩ := Int.le.dest hi.le
  exact above n

end Field

/-! ### The filtration of a zero-inclusive triple -/

namespace IsSl2TripleOrZero

section CommRing

variable (K : Type*) {L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
  [Module K M] [LieRingModule L M] [LieModule K L M] {h e f : L} {i : ℤ} {v : M}

/-- **The raising operator raises the index by two.** For `v` in the `i`-th step, `⁅e, v⁆` lies in
the `(i + 2)`-th step. -/
theorem lie_mem_weightFiltration_add_two (t : IsSl2TripleOrZero h e f)
    (hv : v ∈ weightFiltration K h M i) : ⁅e, v⁆ ∈ weightFiltration K h M (i + 2) :=
  map_weightFiltration_le_of_eigenspace_shift (φ := toEnd K L M e) (h' := h)
    (fun _ _ hw ↦ by simpa using t.lie_mem_eigenspace_add_two hw) i ⟨v, hv, rfl⟩

/-- **The lowering operator lowers the index by two.** For `v` in the `i`-th step, `⁅f, v⁆` lies in
the `(i - 2)`-th step. -/
theorem lie_mem_weightFiltration_sub_two (t : IsSl2TripleOrZero h e f)
    (hv : v ∈ weightFiltration K h M i) : ⁅f, v⁆ ∈ weightFiltration K h M (i - 2) := by
  rw [sub_eq_add_neg]
  exact map_weightFiltration_le_of_eigenspace_shift (φ := toEnd K L M f) (h' := h)
    (fun _ _ hw ↦ by simpa [← sub_eq_add_neg] using t.lie_mem_eigenspace_sub_two hw) i
    ⟨v, hv, rfl⟩

end CommRing

section Field

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
  [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] {h e f : L} {i : ℤ}

/-- **The filtration exhausts the module.** For the neutral element of a zero-inclusive triple on a
finite-dimensional module over a field of characteristic zero, the `i`-th step is everything
exactly when `h` has trivial eigenspaces at all integers `j > i`. -/
theorem weightFiltration_eq_top_iff (t : IsSl2TripleOrZero h e f) :
    weightFiltration K h M i = ⊤ ↔ ∀ j : ℤ, i < j → (toEnd K L M h).eigenspace (j : K) = ⊥ := by
  refine ⟨fun H j hij ↦ ?_, fun H ↦ top_unique ?_⟩
  · simpa [H] using disjoint_weightFiltration_eigenspace (K := K) (h := h) (M := M) hij
  · rw [← t.iSup_eigenspace_toEnd_intCast_eq_top]
    refine iSup_le fun j ↦ ?_
    rcases le_or_gt j i with hj | hj
    · exact eigenspace_le_weightFiltration hj
    · simp [H j hj]

/-- **A bound above.** If `h` has trivial eigenspaces at the integers `j` with `N < |j|`, then the
`i`-th step is everything for `i ≥ N`. -/
theorem weightFiltration_eq_top_of_le (t : IsSl2TripleOrZero h e f) {N : ℕ}
    (hN : ∀ j : ℤ, (N : ℤ) < |j| → (toEnd K L M h).eigenspace (j : K) = ⊥) (hi : N ≤ i) :
    weightFiltration K h M i = ⊤ :=
  t.weightFiltration_eq_top_iff.2 fun j hj ↦ hN j (lt_abs.2 (Or.inl (by omega)))

/-- **The filtration is bounded.** For the neutral element of a zero-inclusive triple on a
finite-dimensional module over a field of characteristic zero, there is `N : ℕ` such that the
`i`-th step vanishes for `i < -N` and is everything for `i ≥ N`. -/
theorem exists_weightFiltration_eq_bot_and_eq_top (t : IsSl2TripleOrZero h e f) :
    ∃ N : ℕ, ∀ i : ℤ, (i < -N → weightFiltration K h M i = ⊥) ∧
      (N ≤ i → weightFiltration K h M i = ⊤) := by
  -- Only finitely many integers are eigenvalues of `h`, so their absolute values are bounded.
  obtain ⟨B, hB⟩ := ((Submodule.finite_ne_bot_of_iSupIndep
    ((toEnd K L M h).eigenspaces_iSupIndep.comp (f := fun z : ℤ ↦ (z : K))
      Int.cast_injective)).image fun j : ℤ ↦ |j|).bddAbove
  have hN (j : ℤ) (hj : (B.toNat : ℤ) < |j|) : (toEnd K L M h).eigenspace (j : K) = ⊥ := by
    by_contra hne
    have : |j| ≤ B := hB ⟨j, hne, rfl⟩
    have := Int.self_le_toNat B
    omega
  exact ⟨B.toNat, fun i ↦
    ⟨weightFiltration_eq_bot_of_lt_neg hN, t.weightFiltration_eq_top_of_le hN⟩⟩

end Field

end IsSl2TripleOrZero

end TauCeti

namespace LieSubmodule

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The filtration on a Lie submodule is the intersection with the ambient filtration.
This holds for every element, without a triple or a dimension hypothesis. -/
theorem map_weightFiltration_incl (N : LieSubmodule K L M) (h : L) (i : ℤ) :
    (TauCeti.weightFiltration K h N i).map N.toSubmodule.subtype =
      N.toSubmodule ⊓ TauCeti.weightFiltration K h M i := by
  have hinf := N.toSubmodule.inf_iSup_iInf_eigenspace
    (f := fun _ : Unit ↦ toEnd K L M h)
    (fun _ _ hx ↦ N.lie_mem hx)
    (fun j : {j : ℤ // j ≤ i} ↦ fun _ : Unit ↦ (j.val : K))
  simp only [iInf_const] at hinf
  rw [TauCeti.weightFiltration_def, Submodule.map_iSup]
  simp_rw [Submodule.map_iSup]
  simp only [iSup_subtype] at hinf
  rw [TauCeti.weightFiltration_def, hinf]
  refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
  simpa only [Submodule.range_subtype] using
    TauCeti.map_genEigenspace_eq_of_intertwine N.toSubmodule.injective_subtype
      (f := toEnd K L N h) (g := toEnd K L M h) (fun _ ↦ rfl) (j : K) 1

end LieSubmodule

namespace LieModuleHom

variable {K L M M' M'' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup M'] [Module K M'] [LieRingModule L M'] [LieModule K L M']
  [AddCommGroup M''] [Module K M''] [LieRingModule L M''] [LieModule K L M'']

/-- The linear map induced by a Lie module map on a step of the weight filtration. -/
noncomputable def weightFiltrationMap (g : M →ₗ⁅K,L⁆ M') (h : L) (i : ℤ) :
    TauCeti.weightFiltration K h M i →ₗ[K] TauCeti.weightFiltration K h M' i :=
  g.toLinearMap.restrict fun m hm ↦ g.map_weightFiltration_le h i ⟨m, hm, rfl⟩

/-- The induced map agrees with the original module map on underlying vectors. -/
@[simp]
theorem coe_weightFiltrationMap_apply (g : M →ₗ⁅K,L⁆ M') (h : L) (i : ℤ)
    (m : TauCeti.weightFiltration K h M i) : (g.weightFiltrationMap h i m : M') = g m :=
  (rfl)

/-- A vector is in the range of the induced map exactly when its underlying vector is in
the image of the source filtration step. -/
theorem mem_range_weightFiltrationMap_iff (g : M →ₗ⁅K,L⁆ M') (h : L) (i : ℤ)
    (y : TauCeti.weightFiltration K h M' i) :
    y ∈ LinearMap.range (g.weightFiltrationMap h i) ↔
      (y : M') ∈ (TauCeti.weightFiltration K h M i).map (g : M →ₗ[K] M') := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, g.coe_weightFiltrationMap_apply h i x⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using hxy)⟩

/-- The identity module map induces the identity on every filtration step. -/
@[simp]
theorem weightFiltrationMap_id (h : L) (i : ℤ) :
    (LieModuleHom.id : M →ₗ⁅K,L⁆ M).weightFiltrationMap h i = LinearMap.id := by
  ext m
  rfl

/-- Passing to a filtration step preserves composition of module maps. -/
@[simp]
theorem weightFiltrationMap_comp (g' : M' →ₗ⁅K,L⁆ M'') (g : M →ₗ⁅K,L⁆ M') (h : L) (i : ℤ) :
    (g'.comp g).weightFiltrationMap h i =
      (g'.weightFiltrationMap h i).comp (g.weightFiltrationMap h i) := by
  ext m
  rfl

/-- Injective module maps stay injective on every filtration step. -/
theorem injective_weightFiltrationMap (g : M →ₗ⁅K,L⁆ M') (hg : Function.Injective g)
    (h : L) (i : ℤ) : Function.Injective (g.weightFiltrationMap h i) := by
  intro x y hxy
  exact Subtype.ext (hg (by simpa using congrArg Subtype.val hxy))

end LieModuleHom
