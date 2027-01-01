/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MaximalAbelian
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Matrix
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Restricted roots of a subgroup of `GL m ℝ`

Let `G` be a subgroup of `GL m ℝ` with Lie algebra `𝔤`, and `𝔞` a subspace of the real matrices. For
a linear functional `μ` on `𝔞`, the restricted root space `𝔤_μ` consists of the `Z ∈ 𝔤` with
`H * Z - Z * H = μ H • Z` for every `H ∈ 𝔞`, and the restricted roots are the nonzero `μ` with
`𝔤_μ ≠ 0`. These are the matrix forms of `Submodule.restrictedRootSpace` and
`Submodule.restrictedRoots`; here `𝔞` and `𝔤_μ` are subspaces of the matrix algebra, not of `𝔤`.

When `𝔞` consists of commuting symmetric matrices in `𝔤`, `𝔤` is the sum of the `𝔤_μ`, by
`Submodule.iSup_inf_restrictedRootSpace`. If moreover `𝔤` is stable under transposition, as it is
when `G` is, `Z ↦ Zᵀ` maps `𝔤_μ` onto `𝔤_{-μ}`, so the negative of a restricted root is one.

For `G = GL₂(ℝ)` and diagonal `𝔞`, the restricted roots are `±(H₁₁ - H₂₂)`, with the matrix units
`E₁₂` and `E₂₁` as root vectors.

## Main definitions

* `Subgroup.restrictedRootSpace G 𝔞 μ`, `Subgroup.restrictedRoots G 𝔞`.

## Main results

* `Subgroup.transpose_mem_restrictedRootSpace_neg_iff`: `Zᵀ ∈ 𝔤_{-μ}` if and only if `Z ∈ 𝔤_μ`.
* `Subgroup.neg_mem_restrictedRoots_iff`, `Subgroup.finite_restrictedRoots`.
* `Subgroup.iSup_restrictedRootSpace`: the decomposition into restricted root spaces;
  `Subgroup.iSupIndep_restrictedRootSpace`: these are independent.
* `Subgroup.eq_iSup_restrictedRootSpace_of_forall_mem_iff`: a subspace of `𝔤` stable under the
  commutators with `𝔞` is the sum of the `𝔤_μ` over the `μ` with root vectors in it, if membership
  of a root vector depends only on `μ`.
* `Subgroup.commutator_mem_restrictedRootSpace_add`: `[𝔤_μ, 𝔤_ν] ⊆ 𝔤_{μ + ν}`;
  `Subgroup.mem_restrictedRootSpace_zero`: `𝔤_0` is the centralizer of `𝔞` in `𝔤`.
* `Subgroup.apply_eq_zero_iff_commute_of_mem_restrictedRootSpace`,
  `Subgroup.eq_zero_of_forall_commute_of_mem_restrictedRootSpace`: for a nonzero `Z ∈ 𝔤_μ`,
  `μ H = 0` if and only if `H` commutes with `Z`; and `μ = 0` if `Z` commutes with `𝔞`.
* `Subgroup.IsMaximalAbelianSymmetric.mul_transpose_sub_mem`: `X * Xᵀ - Xᵀ * X ∈ 𝔞` for a root
  vector `X`.
* `Subgroup.commutator_sub_transpose_eq_smul_add_transpose`,
  `Subgroup.add_transpose_ne_zero_of_mem_restrictedRootSpace`: for `X ∈ 𝔤_μ` and symmetric
  `H ∈ 𝔞`, `[H, X - Xᵀ] = μ H • (X + Xᵀ)`; and `X + Xᵀ ≠ 0` if `X ≠ 0` and `μ ≠ 0`.
* `Subgroup.isRegularElement_iff_forall_restrictedRoots_apply_ne_zero`: an element of `𝔞` is
  regular if and only if no restricted root vanishes at it.
* `Subgroup.IsMaximalAbelianSymmetric.exists_isRegularElement`: regular elements exist, as there are
  finitely many restricted roots.

The decomposition and the regularity criterion are for a space `𝔞` of commuting symmetric matrices
in `𝔤`, which need not be maximal.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §4 and Ch. VII §2.
-/

public section

noncomputable section

open Matrix Module

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : Type*} [Fintype m] [DecidableEq m]

namespace Subgroup

/-- The **restricted root space** `𝔤_μ` of a subgroup `G` of `GL m ℝ` for a functional `μ` on a
subspace `𝔞` of the matrices: the `Z` in the Lie algebra of `G` with `H * Z - Z * H = μ H • Z` for
every `H ∈ 𝔞` (`Subgroup.mem_restrictedRootSpace`). -/
def restrictedRootSpace (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) (μ : Dual ℝ 𝔞) :
    Submodule ℝ (Matrix m m ℝ) :=
  G.linearLieSubalgebra.toSubmodule ⊓ 𝔞.restrictedRootSpace μ

/-- The **restricted roots** of a subgroup `G` of `GL m ℝ` with respect to a subspace `𝔞` of the
matrices: the nonzero functionals on `𝔞` with nonzero restricted root space. -/
def restrictedRoots (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) : Set (Dual ℝ 𝔞) :=
  {μ | μ ≠ 0 ∧ G.restrictedRootSpace 𝔞 μ ≠ ⊥}

variable {G : Subgroup (GL m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)} {μ : Dual ℝ 𝔞}
  {Z : Matrix m m ℝ}

theorem restrictedRootSpace_def (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ))
    (μ : Dual ℝ 𝔞) : G.restrictedRootSpace 𝔞 μ =
      G.linearLieSubalgebra.toSubmodule ⊓ 𝔞.restrictedRootSpace μ :=
  (rfl)

@[simp]
theorem mem_restrictedRootSpace : Z ∈ G.restrictedRootSpace 𝔞 μ ↔
    Z ∈ G.linearLieAlgebra ∧ ∀ H : 𝔞, (H : Matrix m m ℝ) * Z - Z * H = μ H • Z := by
  rw [restrictedRootSpace_def, Submodule.mem_inf, Submodule.mem_restrictedRootSpace,
    LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff]
  simp only [Ring.lie_def]

@[simp]
theorem mem_restrictedRoots :
    μ ∈ G.restrictedRoots 𝔞 ↔ μ ≠ 0 ∧ G.restrictedRootSpace 𝔞 μ ≠ ⊥ :=
  Iff.rfl

/-- A functional is a restricted root if and only if it is nonzero and has a root vector. -/
theorem mem_restrictedRoots_iff_exists :
    μ ∈ G.restrictedRoots 𝔞 ↔ μ ≠ 0 ∧ ∃ Z ∈ G.restrictedRootSpace 𝔞 μ, Z ≠ 0 := by
  rw [mem_restrictedRoots, Submodule.ne_bot_iff]

/-- The restricted root space of `0` is the centralizer of `𝔞` in the Lie algebra of `G`. -/
theorem mem_restrictedRootSpace_zero :
    Z ∈ G.restrictedRootSpace 𝔞 0 ↔ Z ∈ G.linearLieAlgebra ∧ ∀ H ∈ 𝔞, Commute H Z := by
  simp [commute_iff_eq, sub_eq_zero]

/-- For a nonzero `Z ∈ 𝔤_μ`, the functional `μ` vanishes at `H ∈ 𝔞` if and only if `H` commutes
with `Z`. -/
theorem apply_eq_zero_iff_commute_of_mem_restrictedRootSpace (hZ : Z ∈ G.restrictedRootSpace 𝔞 μ)
    (hZ0 : Z ≠ 0) (H : 𝔞) : μ H = 0 ↔ Commute (H : Matrix m m ℝ) Z := by
  rw [commute_iff_eq, ← sub_eq_zero (a := _ * _), (mem_restrictedRootSpace.1 hZ).2 H, smul_eq_zero,
    or_iff_left hZ0]

/-- If a nonzero `Z ∈ 𝔤_μ` commutes with `𝔞`, then `μ = 0`. -/
theorem eq_zero_of_forall_commute_of_mem_restrictedRootSpace
    (hZ : Z ∈ G.restrictedRootSpace 𝔞 μ) (hZ0 : Z ≠ 0)
    (hc : ∀ H ∈ 𝔞, Commute H Z) : μ = 0 :=
  LinearMap.ext fun H ↦
    (apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hZ hZ0 H).2 (hc H H.property)

/-- **The bracket of restricted root spaces**: `[𝔤_μ, 𝔤_ν] ⊆ 𝔤_{μ + ν}`. -/
theorem commutator_mem_restrictedRootSpace_add {ν : Dual ℝ 𝔞} {X Y : Matrix m m ℝ}
    (hX : X ∈ G.restrictedRootSpace 𝔞 μ) (hY : Y ∈ G.restrictedRootSpace 𝔞 ν) :
    X * Y - Y * X ∈ G.restrictedRootSpace 𝔞 (μ + ν) := by
  rw [restrictedRootSpace_def, Submodule.mem_inf, LieSubalgebra.mem_toSubmodule] at hX hY ⊢
  rw [← Ring.lie_def]
  exact ⟨G.linearLieSubalgebra.lie_mem hX.1 hY.1, Submodule.lie_mem_restrictedRootSpace hX.2 hY.2⟩

/-- The restricted roots of `G` are among those of the Lie algebra of all matrices. -/
theorem restrictedRoots_subset (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    G.restrictedRoots 𝔞 ⊆ 𝔞.restrictedRoots := fun _ hμ ↦
  Submodule.mem_restrictedRoots.2 ⟨hμ.1, ne_bot_of_le_ne_bot hμ.2 inf_le_right⟩

/-- A subgroup of `GL m ℝ` has finitely many restricted roots. -/
theorem finite_restrictedRoots (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    (G.restrictedRoots 𝔞).Finite :=
  (Submodule.finite_restrictedRoots (𝔞 := 𝔞)).subset (restrictedRoots_subset G 𝔞)

/-- If the Lie algebra of `G` is stable under transposition and `𝔞` consists of symmetric matrices,
`Zᵀ` lies in `𝔤_{-μ}` if and only if `Z` lies in `𝔤_μ`: transposition maps `𝔤_μ` onto `𝔤_{-μ}`. -/
theorem transpose_mem_restrictedRootSpace_neg_iff
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) (h𝔞 : ∀ H ∈ 𝔞, H.IsSymm) :
    Zᵀ ∈ G.restrictedRootSpace 𝔞 (-μ) ↔ Z ∈ G.restrictedRootSpace 𝔞 μ := by
  have key {ν : Dual ℝ 𝔞} {Y : Matrix m m ℝ} (hY : Y ∈ G.restrictedRootSpace 𝔞 ν) :
      Yᵀ ∈ G.restrictedRootSpace 𝔞 (-ν) := by
    rw [mem_restrictedRootSpace] at hY ⊢
    refine ⟨hstar Y hY.1, fun H ↦ ?_⟩
    have h := congrArg transpose (hY.2 H)
    rw [transpose_sub, transpose_mul, transpose_mul, h𝔞 H H.property, transpose_smul] at h
    rw [LinearMap.neg_apply, neg_smul, ← h, neg_sub]
  exact ⟨fun h ↦ by simpa only [neg_neg, transpose_transpose] using key h, key⟩

/-- For a root vector `X` of the Lie algebra of `G` whose transpose lies in this Lie algebra too,
the matrix `X * Xᵀ - Xᵀ * X` lies in `𝔞`. -/
theorem IsMaximalAbelianSymmetric.mul_transpose_sub_mem (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra) (hXT : Xᵀ ∈ G.linearLieAlgebra)
    (hXμ : ∀ H : 𝔞, (H : Matrix m m ℝ) * X - X * H = μ H • X) : X * Xᵀ - Xᵀ * X ∈ 𝔞 := by
  -- `X` and `Xᵀ` are root vectors for `μ` and `-μ`, so their bracket commutes with `𝔞`.
  have h1 : X ∈ 𝔞.restrictedRootSpace μ := Submodule.mem_restrictedRootSpace.2 fun H ↦ by
    rw [LieRing.of_associative_ring_bracket, hXμ]
  have h2 : Xᵀ ∈ 𝔞.restrictedRootSpace (-μ) := Submodule.mem_restrictedRootSpace.2 fun H ↦ by
    rw [LieRing.of_associative_ring_bracket, LinearMap.neg_apply, neg_smul,
      (h𝔞.isSymm H H.property).mul_transpose_sub_transpose_mul_eq_neg_smul (hXμ H)]
  have h3 := Submodule.lie_mem_restrictedRootSpace h1 h2
  rw [add_neg_cancel, Submodule.mem_restrictedRootSpace_zero] at h3
  refine h𝔞.mem_of_forall_commute _ (commutator_mem_linearLieAlgebra hX hXT)
    ((isSymm_mul_transpose_self X).sub (isSymm_transpose_mul_self X)) fun H hH ↦ ?_
  have h := h3 ⟨H, hH⟩
  rw [← commute_iff_lie_eq, LieRing.of_associative_ring_bracket] at h
  exact h.symm

/-- For `X ∈ 𝔤_μ` and a space `𝔞` of symmetric matrices, the commutator of `H ∈ 𝔞` with the skew
matrix `X - Xᵀ` is the multiple `μ H` of the symmetric matrix `X + Xᵀ`. -/
theorem commutator_sub_transpose_eq_smul_add_transpose (h𝔞 : ∀ H ∈ 𝔞, H.IsSymm)
    {X : Matrix m m ℝ} (hX : X ∈ G.restrictedRootSpace 𝔞 μ) (H : 𝔞) :
    (H : Matrix m m ℝ) * (X - Xᵀ) - (X - Xᵀ) * H = μ H • (X + Xᵀ) := by
  have h := (mem_restrictedRootSpace.1 hX).2 H
  have ht := congrArg transpose h
  rw [transpose_sub, transpose_mul, transpose_mul, h𝔞 H H.property, transpose_smul] at ht
  rw [smul_add, ← h, ← ht]
  noncomm_ring

/-- For a space `𝔞` of symmetric matrices, a nonzero `X ∈ 𝔤_μ` with `μ ≠ 0` is not skew. -/
theorem add_transpose_ne_zero_of_mem_restrictedRootSpace (h𝔞 : ∀ H ∈ 𝔞, H.IsSymm) (hμ : μ ≠ 0)
    {X : Matrix m m ℝ} (hX : X ∈ G.restrictedRootSpace 𝔞 μ) (hX0 : X ≠ 0) : X + Xᵀ ≠ 0 := by
  refine fun h ↦ hμ (LinearMap.ext fun H ↦ ?_)
  -- If `Xᵀ = -X`, then `H` commutes with `X - Xᵀ = 2 X`, so `μ H • X = 0`.
  have h1 := commutator_sub_transpose_eq_smul_add_transpose h𝔞 hX H
  rw [h, smul_zero, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, mul_add, add_mul,
    add_sub_add_comm, (mem_restrictedRootSpace.1 hX).2 H, ← add_smul, smul_eq_zero,
    add_self_eq_zero] at h1
  exact h1.resolve_right hX0

/-- If the Lie algebra of `G` is stable under transposition and `𝔞` consists of symmetric matrices,
`-μ` is a restricted root if and only if `μ` is. -/
theorem neg_mem_restrictedRoots_iff
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) (h𝔞 : ∀ H ∈ 𝔞, H.IsSymm) :
    -μ ∈ G.restrictedRoots 𝔞 ↔ μ ∈ G.restrictedRoots 𝔞 := by
  have key {ν : Dual ℝ 𝔞} (hν : ν ∈ G.restrictedRoots 𝔞) : -ν ∈ G.restrictedRoots 𝔞 := by
    obtain ⟨h0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hν
    exact mem_restrictedRoots_iff_exists.2 ⟨neg_ne_zero.2 h0, Zᵀ,
      (transpose_mem_restrictedRootSpace_neg_iff hstar h𝔞).2 hZ,
      (transpose_eq_zero (M := Z)).not.2 hZ0⟩
  exact ⟨fun h ↦ neg_neg μ ▸ key h, key⟩

/-- **The restricted root space decomposition**: for a space `𝔞` of commuting symmetric matrices in
the Lie algebra of `G`, that Lie algebra is the sum of its restricted root spaces. -/
theorem iSup_restrictedRootSpace (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra) :
    ⨆ μ : Dual ℝ 𝔞, G.restrictedRootSpace 𝔞 μ = G.linearLieSubalgebra.toSubmodule := by
  simp only [restrictedRootSpace_def]
  exact Submodule.iSup_inf_restrictedRootSpace hs hc _ fun H hH Z hZ ↦ by
    rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff] at hZ ⊢
    exact commutator_mem_linearLieAlgebra (hle H hH) hZ

/-- **The `ad 𝔞`-stable subspaces of the Lie algebra**: let `𝔞` be a space of commuting symmetric
matrices and `V` a subspace of the Lie algebra of `G` stable under the commutators with `𝔞`. If a
nonzero element of `𝔤_μ` lies in `V` exactly when `μ` satisfies `p`, then `V` is the sum of the
`𝔤_μ` over the `μ` satisfying `p`. -/
theorem eq_iSup_restrictedRootSpace_of_forall_mem_iff (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') {V : Submodule ℝ (Matrix m m ℝ)}
    (hV : V ≤ G.linearLieSubalgebra.toSubmodule) (had : ∀ H ∈ 𝔞, ∀ Z ∈ V, H * Z - Z * H ∈ V)
    {p : Dual ℝ 𝔞 → Prop}
    (hp : ∀ μ, ∀ Z ∈ G.restrictedRootSpace 𝔞 μ, Z ≠ 0 → (Z ∈ V ↔ p μ)) :
    V = ⨆ (μ : Dual ℝ 𝔞) (_ : p μ), G.restrictedRootSpace 𝔞 μ := by
  refine le_antisymm ((Submodule.iSup_inf_restrictedRootSpace hs hc V had).ge.trans
    (iSup_le fun μ Z hZ ↦ ?_)) (iSup₂_le fun μ hμ Z hZ ↦ ?_)
  · obtain ⟨hZV, hZμ⟩ := Submodule.mem_inf.1 hZ
    rcases eq_or_ne Z 0 with rfl | hZ0
    · exact zero_mem _
    have hZ' : Z ∈ G.restrictedRootSpace 𝔞 μ :=
      restrictedRootSpace_def G 𝔞 μ ▸ Submodule.mem_inf.2 ⟨hV hZV, hZμ⟩
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem ((hp μ Z hZ' hZ0).1 hZV) hZ')
  · rcases eq_or_ne Z 0 with rfl | hZ0
    · exact zero_mem _
    · exact (hp μ Z hZ hZ0).2 hμ

/-- **Independence of the restricted root spaces**: with `Subgroup.iSup_restrictedRootSpace`, the
Lie algebra of `G` is their direct sum. This half holds for every subspace `𝔞`. -/
theorem iSupIndep_restrictedRootSpace (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    iSupIndep (G.restrictedRootSpace 𝔞) :=
  Submodule.iSupIndep_restrictedRootSpace.mono fun μ ↦
    (restrictedRootSpace_def G 𝔞 μ).trans_le inf_le_right

/-- An element of `𝔞` on which no restricted root vanishes is regular. -/
private theorem isRegularElement_of_forall_restrictedRoots_apply_ne_zero (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (H₀ : 𝔞) (h : ∀ μ ∈ G.restrictedRoots 𝔞, μ H₀ ≠ 0) : G.IsRegularElement 𝔞 H₀ := by
  refine ⟨H₀.property, fun Z hZ hZc H hH ↦ ?_⟩
  -- The centralizer `C` of `H₀` in the Lie algebra is the sum of the restricted root spaces of the
  -- `μ` vanishing at `H₀`. Only the one for `μ = 0` is nonzero, as no restricted root vanishes at
  -- `H₀`.
  let C : Submodule ℝ (Matrix m m ℝ) := G.linearLieSubalgebra.toSubmodule ⊓
    LinearMap.ker (LinearMap.mulLeft ℝ (H₀ : Matrix m m ℝ) -
      LinearMap.mulRight ℝ (H₀ : Matrix m m ℝ))
  have hC {Y : Matrix m m ℝ} :
      Y ∈ C ↔ Y ∈ G.linearLieAlgebra ∧ Commute (H₀ : Matrix m m ℝ) Y := by
    rw [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      sub_eq_zero, commute_iff_eq]
  have hle0 : C ≤ G.restrictedRootSpace 𝔞 0 := by
    refine (eq_iSup_restrictedRootSpace_of_forall_mem_iff (p := fun μ ↦ μ H₀ = 0) hs hc inf_le_left
      (fun H hH Y hY ↦ ?_) fun μ Y hY hY0 ↦ ?_).le.trans (iSup₂_le fun μ hμ ↦ ?_)
    · obtain ⟨hYG, hYc⟩ := hC.1 hY
      have hHc := hc H₀ H₀.property H hH
      exact hC.2 ⟨commutator_mem_linearLieAlgebra (hle H hH) hYG,
        (hHc.mul_right hYc).sub_right (hYc.mul_right hHc)⟩
    · rw [hC, and_iff_right (mem_restrictedRootSpace.1 hY).1,
        apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hY hY0]
    · rcases eq_or_ne μ 0 with rfl | hμ0
      · exact le_rfl
      · have hbot : G.restrictedRootSpace 𝔞 μ = ⊥ := by
          by_contra hbot
          exact h μ (mem_restrictedRoots.2 ⟨hμ0, hbot⟩) hμ
        exact hbot.le.trans bot_le
  exact ((mem_restrictedRootSpace_zero.1 (hle0 (hC.2 ⟨hZ, hZc.symm⟩))).2 H hH).symm

/-- **Regular elements are those off the kernels of the restricted roots**: for a space `𝔞` of
commuting symmetric matrices in the Lie algebra of `G`, an element `H₀ ∈ 𝔞` is regular if and only
if `μ H₀ ≠ 0` for every restricted root `μ`. -/
theorem isRegularElement_iff_forall_restrictedRoots_apply_ne_zero (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (H₀ : 𝔞) : G.IsRegularElement 𝔞 H₀ ↔ ∀ μ ∈ G.restrictedRoots 𝔞, μ H₀ ≠ 0 := by
  refine ⟨fun h μ hμ h0 ↦ ?_,
    isRegularElement_of_forall_restrictedRoots_apply_ne_zero hs hc hle H₀⟩
  obtain ⟨hμ0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
  have hZc := (apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hZ hZ0 H₀).1 h0
  exact hμ0 (eq_zero_of_forall_commute_of_mem_restrictedRootSpace hZ hZ0 fun H hH ↦
    (h.commute_of_commute Z (mem_restrictedRootSpace.1 hZ).1 hZc.symm H hH).symm)

/-- **Regular elements exist** in every maximal abelian subspace of the symmetric part of the Lie
algebra of `G`. -/
theorem IsMaximalAbelianSymmetric.exists_isRegularElement (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) :
    ∃ H₀, G.IsRegularElement 𝔞 H₀ := by
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  exact ⟨H, (isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra H).2 fun μ hμ ↦ hH μ (restrictedRoots_subset G 𝔞 hμ)⟩

end Subgroup
