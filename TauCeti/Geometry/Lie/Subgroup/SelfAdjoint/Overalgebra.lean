/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RestrictedRoot
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import TauCeti.Algebra.Lie.CartanInvolution.Matrix
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Matrix
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Analysis.InnerProductSpace.Trace.Commutator
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RestrictedReflection
import TauCeti.LinearAlgebra.BilinearForm.Coroot
import TauCeti.LinearAlgebra.Matrix.NonnegEigenspaces
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

/-!
# Subalgebras containing the minimal parabolic subalgebra of a self-adjoint linear group

Let `G` be a subgroup of `GL m ℝ` whose Lie algebra `𝔤` is stable under transposition, and `𝔞` a
maximal abelian subspace of the symmetric part of `𝔤`. For `Y ∈ 𝔞` let `𝔮_Y` be the sum of the
eigenspaces of `ad Y` on `𝔤` with non-negative eigenvalue, written here as the intersection of `𝔤`
with `(ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces`. It is the sum of the restricted root spaces `𝔤_μ`
with `0 ≤ μ Y`. For a regular `H₀ ∈ 𝔞`, `𝔮_{H₀}` is the minimal parabolic subalgebra of the positive
system `{μ | 0 < μ H₀}`.

This file shows that every Lie subalgebra `𝔮` of `𝔤` containing `𝔮_{H₀}` is `𝔮_Y` for some `Y ∈ 𝔞`,
and that, among the symmetric `Y ∈ 𝔤` with `𝔮_{H₀} ⊆ 𝔮_Y`, the subalgebra `𝔮_Y` determines and is
determined by the centralizer of `Y` in `𝔤`. Neither statement needs `H₀` to be regular, or a
condition on the components of `G`.

## The proof

The element `Y ∈ 𝔞` is the one with `tr (Y * H) = tr (ad H | 𝔮)` for all `H ∈ 𝔞`. Let `X ∈ 𝔮` be a
root vector for `μ`. Then `T = X * Xᵀ - Xᵀ * X` lies in `𝔞`, and `tr (Y * T)` is a positive multiple
of `μ Y`. On the other hand `ad T` is the commutator of `ad X`, which preserves `𝔮`, with its
adjoint `ad Xᵀ` for the trace form. So its trace on `𝔮` is positive unless `ad Xᵀ` preserves `𝔮` too
(`LinearMap.BilinForm.trace_restrict_commutator_pos`), in which case the trace is zero and
`Xᵀ ∈ 𝔮`. Hence `0 ≤ μ Y`, with equality only if `Xᵀ ∈ 𝔮`. Since `𝔮` contains `X` or `Xᵀ` for
every root vector `X`, this says that the root vectors in `𝔮` are those with `0 ≤ μ Y`.

No choice of simple roots is involved. For a real semisimple Lie algebra with a Cartan involution,
`LieEquiv.IsCartanInvolution.standardParabolicOrderIso` describes these subalgebras by sets of
simple roots.

## Main results

* `Subgroup.inf_nonnegEigenspaces_ad_eq_iSup`: `𝔮_Y` is the sum of the `𝔤_μ` with `0 ≤ μ Y`.
* `Subgroup.inf_nonnegEigenspaces_ad_le_iff`: `𝔮_X ⊆ 𝔮_Y` if and only if `0 ≤ μ X` implies
  `0 ≤ μ Y` for every restricted root `μ`.
* `Subgroup.IsMaximalAbelianSymmetric.exists_eq_nonnegEigenspaces_of_le`: a Lie subalgebra of `𝔤`
  containing `𝔮_{H₀}` is `𝔮_Y` for some `Y ∈ 𝔞`.
* `Subgroup.inf_nonnegEigenspaces_ad_eq_iff`: if `𝔮_X` and `𝔮_Y` contain `𝔮_{H₀}`, they are equal if
  and only if `X` and `Y` have the same centralizer in `𝔤`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §7, Lemma 7.73 and Proposition 7.76.
-/

public section

noncomputable section

open LieAlgebra Matrix Module

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 : Submodule ℝ (Matrix m m ℝ)}

/-! ### The sums `𝔮_Y` -/

/-- A nonzero `Z ∈ 𝔤_μ` lies in the sum of the eigenspaces of `ad Y` with non-negative eigenvalue if
and only if `0 ≤ μ Y`. -/
theorem mem_nonnegEigenspaces_ad_iff_of_mem_restrictedRootSpace {μ : Dual ℝ 𝔞} {Z : Matrix m m ℝ}
    (hZ : Z ∈ G.restrictedRootSpace 𝔞 μ) (hZ0 : Z ≠ 0) (Y : 𝔞) :
    Z ∈ (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces ↔ 0 ≤ μ Y :=
  End.mem_nonnegEigenspaces_iff_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 <| by
    rw [ad_apply, Ring.lie_def, (mem_restrictedRootSpace.1 hZ).2 Y], hZ0⟩

/-- A subspace `p` of the Lie algebra of `G` that is stable under `ad H` for all `H ∈ 𝔞`, where `𝔞`
consists of commuting symmetric matrices, lies in `q` if all the root vectors in `p`, including
those for the root `0`, lie in `q`. -/
private theorem le_of_forall_mem_restrictedRootSpace (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') {p q : Submodule ℝ (Matrix m m ℝ)}
    (hp : p ≤ G.linearLieSubalgebra.toSubmodule) (hlie : ∀ H ∈ 𝔞, ∀ Z ∈ p, ⁅H, Z⁆ ∈ p)
    (h : ∀ (μ : Dual ℝ 𝔞), ∀ Z ∈ G.restrictedRootSpace 𝔞 μ, Z ∈ p → Z ≠ 0 → Z ∈ q) : p ≤ q := by
  simp only [Ring.lie_def] at hlie
  rw [← Submodule.iSup_inf_restrictedRootSpace hs hc p hlie]
  refine iSup_le fun μ Z ⟨hZ, hZμ⟩ ↦ ?_
  rcases eq_or_ne Z 0 with rfl | hZ0
  · exact zero_mem _
  · exact h μ Z (by rw [restrictedRootSpace_def]; exact ⟨hp hZ, hZμ⟩) hZ hZ0

/-- **`𝔮_Y` is the sum of the restricted root spaces `𝔤_μ` with `0 ≤ μ Y`**, for a space `𝔞` of
commuting symmetric matrices in the Lie algebra of `G` and `Y ∈ 𝔞`. -/
theorem inf_nonnegEigenspaces_ad_eq_iSup (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra) (Y : 𝔞) :
    G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces =
      ⨆ (μ : Dual ℝ 𝔞) (_ : 0 ≤ μ Y), G.restrictedRootSpace 𝔞 μ := by
  set N := (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces
  -- `H ∈ 𝔞` commutes with `Y`, so it lies in `N`, which is closed under the bracket.
  have hN (H : Matrix m m ℝ) (hH : H ∈ 𝔞) : H ∈ N :=
    End.ker_le_nonnegEigenspaces _ <| by
      rw [LinearMap.mem_ker, ad_apply, ← commute_iff_lie_eq]
      exact hc Y Y.property H hH
  refine le_antisymm (le_of_forall_mem_restrictedRootSpace hs hc inf_le_left
    (fun H hH Z hZ ↦ ⟨G.linearLieSubalgebra.lie_mem (mem_linearLieSubalgebra_iff.2 (hle H hH)) hZ.1,
      lie_mem_nonnegEigenspaces_ad (hN H hH) hZ.2⟩) fun μ Z hZ hZY hZ0 ↦ ?_)
    (iSup₂_le fun μ hμ Z hZ ↦ ?_)
  · exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem
      ((mem_nonnegEigenspaces_ad_iff_of_mem_restrictedRootSpace hZ hZ0 Y).1 hZY.2) hZ)
  · rcases eq_or_ne Z 0 with rfl | hZ0
    · exact zero_mem _
    exact ⟨mem_linearLieSubalgebra_iff.2 (mem_restrictedRootSpace.1 hZ).1,
      (mem_nonnegEigenspaces_ad_iff_of_mem_restrictedRootSpace hZ hZ0 Y).2 hμ⟩

/-- **Comparison of `𝔮_X` and `𝔮_Y`**: for a space `𝔞` of commuting symmetric matrices in the Lie
algebra of `G` and `X, Y ∈ 𝔞`, `𝔮_X ⊆ 𝔮_Y` if and only if every restricted root that is non-negative
at `X` is non-negative at `Y`. -/
theorem inf_nonnegEigenspaces_ad_le_iff (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra) (X Y : 𝔞) :
    G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) X).nonnegEigenspaces ≤
        (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 ≤ μ X → 0 ≤ μ Y := by
  rw [inf_nonnegEigenspaces_ad_eq_iSup hs hc hle]
  refine iSup₂_le_iff.trans ⟨fun h μ hμ hX ↦ ?_, fun h μ hX Z hZ ↦ ?_⟩
  · obtain ⟨-, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
    exact (mem_nonnegEigenspaces_ad_iff_of_mem_restrictedRootSpace hZ hZ0 Y).1 (h μ hX hZ)
  · rcases eq_or_ne Z 0 with rfl | hZ0
    · exact zero_mem _
    refine (mem_nonnegEigenspaces_ad_iff_of_mem_restrictedRootSpace hZ hZ0 Y).2 ?_
    rcases eq_or_ne μ 0 with rfl | hμ0
    · exact le_rfl
    · exact h μ (mem_restrictedRoots_iff_exists.2 ⟨hμ0, Z, hZ, hZ0⟩) hX

/-- `Subgroup.inf_nonnegEigenspaces_ad_eq_iff` for elements of a space `𝔞` of commuting matrices. -/
private theorem inf_nonnegEigenspaces_ad_eq_iff_of_commute (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) {H₀ X Y : 𝔞}
    (hX : G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) H₀).nonnegEigenspaces ≤
      (ad ℝ (Matrix m m ℝ) X).nonnegEigenspaces)
    (hY : G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) H₀).nonnegEigenspaces ≤
      (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces) :
    G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) X).nonnegEigenspaces =
        G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces ↔
      ∀ Z ∈ G.linearLieAlgebra, (Commute Z (X : Matrix m m ℝ) ↔ Commute Z (Y : Matrix m m ℝ)) := by
  have hneg {μ : Dual ℝ 𝔞} (hμ : μ ∈ G.restrictedRoots 𝔞) : -μ ∈ G.restrictedRoots 𝔞 :=
    (neg_mem_restrictedRoots_iff hstar hs).2 hμ
  have hker {Z A : Matrix m m ℝ} : Commute Z A ↔ Z ∈ LinearMap.ker (ad ℝ (Matrix m m ℝ) A) := by
    rw [LinearMap.mem_ker, ad_apply, ← commute_iff_lie_eq, Commute.symm_iff]
  rw [inf_nonnegEigenspaces_ad_le_iff hs hc hle] at hX hY
  constructor
  · -- An element commuting with `X` lies in `𝔮_X = 𝔮_Y` and in `𝔮_{-X} = 𝔮_{-Y}`.
    have key {X Y : 𝔞} (h : G.linearLieSubalgebra.toSubmodule ⊓
          (ad ℝ (Matrix m m ℝ) X).nonnegEigenspaces ≤ (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces)
        {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieAlgebra) (hZX : Commute Z (X : Matrix m m ℝ)) :
        Commute Z (Y : Matrix m m ℝ) := by
      have h' := (inf_nonnegEigenspaces_ad_le_iff hs hc hle (-X) (-Y)).2 fun μ hμ h0 ↦ by
        simpa using (inf_nonnegEigenspaces_ad_le_iff hs hc hle X Y).1 h _ (hneg hμ)
          (by simpa using h0)
      rw [Submodule.coe_neg, Submodule.coe_neg, map_neg, map_neg] at h'
      have hZ' := mem_linearLieSubalgebra_iff.2 hZ
      rw [hker, ← End.nonnegEigenspaces_inf_nonnegEigenspaces_neg] at hZX ⊢
      exact ⟨h ⟨hZ', hZX.1⟩, h' ⟨hZ', hZX.2⟩⟩
    exact fun h Z hZ ↦ ⟨key (h.le.trans inf_le_right) hZ, key (h.ge.trans inf_le_right) hZ⟩
  · intro h
    -- A root negative at `H₀` and nonnegative at `X` vanishes at `X`, hence at `Y`.
    have key {X Y : 𝔞} (hX : ∀ μ ∈ G.restrictedRoots 𝔞, 0 ≤ μ H₀ → 0 ≤ μ X)
        (hY : ∀ μ ∈ G.restrictedRoots 𝔞, 0 ≤ μ H₀ → 0 ≤ μ Y)
        (h : ∀ Z ∈ G.linearLieAlgebra, Commute Z (X : Matrix m m ℝ) →
          Commute Z (Y : Matrix m m ℝ)) : ∀ μ ∈ G.restrictedRoots 𝔞, 0 ≤ μ X → 0 ≤ μ Y := by
      intro μ hμ hμX
      rcases le_total 0 (μ H₀) with h0 | h0
      · exact hY μ hμ h0
      · have h1 := hX _ (hneg hμ) (by simpa using h0)
        rw [LinearMap.neg_apply, neg_nonneg] at h1
        obtain ⟨-, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
        have h2 := (apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hZ hZ0 X).1
          (le_antisymm h1 hμX)
        exact ((apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hZ hZ0 Y).2
          (h Z (mem_restrictedRootSpace.1 hZ).1 h2.symm).symm).ge
    exact le_antisymm
      (le_inf inf_le_left ((inf_nonnegEigenspaces_ad_le_iff hs hc hle X Y).2
        (key hX hY fun Z hZ ↦ (h Z hZ).1)))
      (le_inf inf_le_left ((inf_nonnegEigenspaces_ad_le_iff hs hc hle Y X).2
        (key hY hX fun Z hZ ↦ (h Z hZ).2)))

/-- **`𝔮_Y` and the centralizer of `Y` determine each other** above a fixed `𝔮_{H₀}`. Let the Lie
algebra `𝔤` of `G` be stable under transposition and let `H₀, X, Y ∈ 𝔤` be symmetric with
`𝔮_{H₀} ⊆ 𝔮_X` and `𝔮_{H₀} ⊆ 𝔮_Y`. Then `𝔮_X = 𝔮_Y` if and only if `X` and `Y` commute with the same
elements of `𝔤`. -/
theorem inf_nonnegEigenspaces_ad_eq_iff
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) {H₀ X Y : Matrix m m ℝ}
    (hH₀ : H₀ ∈ G.linearLieAlgebra) (hX : X ∈ G.linearLieAlgebra) (hY : Y ∈ G.linearLieAlgebra)
    (hH₀s : H₀.IsSymm) (hXs : X.IsSymm) (hYs : Y.IsSymm)
    (hH₀X : G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) H₀).nonnegEigenspaces ≤
      (ad ℝ (Matrix m m ℝ) X).nonnegEigenspaces)
    (hH₀Y : G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) H₀).nonnegEigenspaces ≤
      (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces) :
    G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) X).nonnegEigenspaces =
        G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces ↔
      ∀ Z ∈ G.linearLieAlgebra, (Commute Z X ↔ Commute Z Y) := by
  have hself {A : Matrix m m ℝ} (hA : A ∈ G.linearLieAlgebra) :
      A ∈ G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) A).nonnegEigenspaces :=
    ⟨mem_linearLieSubalgebra_iff.2 hA, End.eigenspace_le_nonnegEigenspaces _ le_rfl <|
      End.mem_eigenspace_iff.2 <| by simp⟩
  have h1 := hH₀s.commute_of_mem_nonnegEigenspaces_ad hXs (hH₀X (hself hH₀))
  have h2 := hH₀s.commute_of_mem_nonnegEigenspaces_ad hYs (hH₀Y (hself hH₀))
  -- Once `X` and `Y` commute, `H₀`, `X` and `Y` span a space of commuting symmetric matrices.
  have key (h3 : Commute X Y) := by
    let 𝔞 := Submodule.span ℝ {H₀, X, Y}
    have hs : ∀ H ∈ 𝔞, H.IsSymm := fun H hH ↦ by
      induction hH using Submodule.span_induction with
      | mem A hA => rcases hA with rfl | rfl | rfl <;> assumption
      | zero => exact isSymm_zero
      | add A B _ _ hA hB => exact hA.add hB
      | smul c A _ hA => exact hA.smul c
    have hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H' := fun H hH H' hH' ↦ by
      induction hH, hH' using Submodule.span_induction₂ with
      | mem_mem A B hA hB =>
        rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
          first | exact Commute.refl _ | assumption | (symm; assumption)
      | zero_left B _ => exact Commute.zero_left B
      | zero_right A _ => exact Commute.zero_right A
      | add_left A B C _ _ _ hA hB => exact hA.add_left hB
      | add_right A B C _ _ _ hB hC => exact hB.add_right hC
      | smul_left c A B _ _ h => exact h.smul_left c
      | smul_right c A B _ _ h => exact h.smul_right c
    have hle : 𝔞 ≤ G.linearLieSubalgebra.toSubmodule := Submodule.span_le.2 <| by
      rintro A (rfl | rfl | rfl) <;> exact mem_linearLieSubalgebra_iff.2 ‹_›
    exact inf_nonnegEigenspaces_ad_eq_iff_of_commute hs hc
      (fun H hH ↦ mem_linearLieSubalgebra_iff.1 (hle hH)) hstar
      (H₀ := ⟨H₀, Submodule.subset_span (by simp)⟩) (X := ⟨X, Submodule.subset_span (by simp)⟩)
      (Y := ⟨Y, Submodule.subset_span (by simp)⟩) hH₀X hH₀Y
  exact ⟨fun h ↦ (key (hXs.commute_of_mem_nonnegEigenspaces_ad hYs (h ▸ hself hX).2)).1 h,
    fun h ↦ (key ((h X hX).1 (Commute.refl X))).2 h⟩

/-- Let `𝔮` be a Lie subalgebra of the real matrices containing `X` and `T = X * Xᵀ - Xᵀ * X`. The
trace of `ad T` on `𝔮` is nonnegative, and if it is zero then `ad Xᵀ` preserves `𝔮`. -/
private theorem trace_ad_nonneg_and_lie_transpose_mem {𝔮 : LieSubalgebra ℝ (Matrix m m ℝ)}
    {X : Matrix m m ℝ} (hX : X ∈ 𝔮) (hT : X * Xᵀ - Xᵀ * X ∈ 𝔮) :
    0 ≤ LinearMap.trace ℝ 𝔮 (ad ℝ 𝔮 ⟨_, hT⟩) ∧
      (LinearMap.trace ℝ 𝔮 (ad ℝ 𝔮 ⟨_, hT⟩) = 0 → ∀ Z ∈ 𝔮, ⁅Xᵀ, Z⁆ ∈ 𝔮) := by
  set f := ad ℝ (Matrix m m ℝ) X
  set g := ad ℝ (Matrix m m ℝ) Xᵀ
  have hf : ∀ Z ∈ 𝔮.toSubmodule, f Z ∈ 𝔮.toSubmodule := fun Z hZ ↦ by
    rw [ad_apply]
    exact 𝔮.lie_mem hX hZ
  have had : ad ℝ (Matrix m m ℝ) (X * Xᵀ - Xᵀ * X) = f ∘ₗ g - g ∘ₗ f := by
    rw [← Ring.lie_def, LieHom.map_lie, Ring.lie_def, End.mul_eq_comp, End.mul_eq_comp]
  have hfg : ∀ Z ∈ 𝔮.toSubmodule, (f ∘ₗ g - g ∘ₗ f) Z ∈ 𝔮.toSubmodule := fun Z hZ ↦ by
    rw [← had, ad_apply]
    exact 𝔮.lie_mem hT hZ
  have htr : LinearMap.trace ℝ 𝔮 (ad ℝ 𝔮 ⟨_, hT⟩) =
      LinearMap.trace ℝ 𝔮.toSubmodule ((f ∘ₗ g - g ∘ₗ f).restrict hfg) :=
    congrArg (LinearMap.trace ℝ 𝔮) <| LinearMap.ext fun Z ↦ Subtype.ext <| by
      rw [LinearMap.coe_restrict_apply, ← had, ad_apply, ad_apply, LieSubalgebra.coe_bracket]
  rw [htr]
  by_cases hg : ∀ Z ∈ 𝔮.toSubmodule, g Z ∈ 𝔮.toSubmodule
  · -- The trace of the commutator of the restrictions of `f` and `g` to `𝔮` is zero.
    refine ⟨?_, fun _ Z hZ ↦ by
      simpa only [g, ad_apply, LieSubalgebra.mem_toSubmodule] using hg Z hZ⟩
    rw [← LinearMap.restrict_sub (f := f ∘ₗ g) (g := g ∘ₗ f) (fun _ hZ ↦ hf _ (hg _ hZ))
      (fun _ hZ ↦ hg _ (hf _ hZ)), LinearMap.restrict_comp hg hf, LinearMap.restrict_comp hf hg,
      map_sub, LinearMap.trace_comp_comm', sub_self]
  · have h := LinearMap.BilinForm.trace_restrict_commutator_pos (TauCeti.isSymm_reTraceForm ℝ m m)
      (TauCeti.posDef_reTraceForm ℝ m m) (T := f) (S := g) (fun Z W ↦ by
        simpa only [f, g, ad_apply, conjTranspose_eq_transpose_of_trivial] using
          TauCeti.reTraceForm_lie_apply X Z W) hf hfg hg
    exact ⟨h.le, fun h0 ↦ (h.ne' h0).elim⟩

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-- The element `Y ∈ 𝔞` attached to a Lie subalgebra `𝔮 ⊇ 𝔞`, which represents the linear form
`H ↦ tr (ad H | 𝔮)`: every restricted root `μ` with a root vector `X ∈ 𝔮` is nonnegative at `Y`, and
if it vanishes there then `Xᵀ ∈ 𝔮`. -/
private theorem exists_forall_nonneg_and_transpose_mem
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra)
    {𝔮 : LieSubalgebra ℝ (Matrix m m ℝ)} (h𝔞𝔮 : ∀ H ∈ 𝔞, H ∈ 𝔮) :
    ∃ Y : 𝔞, ∀ (μ : Dual ℝ 𝔞) (X : Matrix m m ℝ), X ∈ G.restrictedRootSpace 𝔞 μ → X ∈ 𝔮 → X ≠ 0 →
      0 ≤ μ Y ∧ (μ ≠ 0 → μ Y = 0 → Xᵀ ∈ 𝔮) := by
  -- `Y` represents the linear form `χ`, whose value at `H` is the trace of `ad H` on `𝔮`.
  let χ : Dual ℝ 𝔞 := LinearMap.trace ℝ 𝔮 ∘ₗ (ad ℝ 𝔮 : 𝔮 →ₗ[ℝ] End ℝ 𝔮) ∘ₗ
    Submodule.inclusion (show 𝔞 ≤ 𝔮.toSubmodule from h𝔞𝔮)
  have hχ (H : Matrix m m ℝ) (hH : H ∈ 𝔞) :
      χ ⟨H, hH⟩ = LinearMap.trace ℝ 𝔮 (ad ℝ 𝔮 ⟨H, h𝔞𝔮 H hH⟩) := by
    simp only [χ, LinearMap.comp_apply, LieHom.coe_toLinearMap]
    exact congrArg (fun A : 𝔮 ↦ LinearMap.trace ℝ 𝔮 (ad ℝ 𝔮 A))
      (Subtype.ext (Submodule.coe_inclusion _ _))
  obtain ⟨Y, hY⟩ := LinearMap.BilinForm.exists_forall_apply_eq
    (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic χ
  refine ⟨Y, fun μ X hX hX𝔮 hX0 ↦ ?_⟩
  obtain ⟨hXG, hXμ⟩ := mem_restrictedRootSpace.1 hX
  have hT𝔞 := h𝔞.mul_transpose_sub_mem hXG (hstar X hXG) hXμ
  -- `μ Y * tr (X * Xᵀ) = tr (T * Y) = χ T` for `T = X * Xᵀ - Xᵀ * X`.
  have hT : μ Y * (X * Xᵀ).trace = LinearMap.trace ℝ 𝔮 (ad ℝ 𝔮 ⟨_, h𝔞𝔮 _ hT𝔞⟩) := by
    have h1 := hY ⟨_, hT𝔞⟩
    rw [TauCeti.reTraceForm_apply, conjTranspose_eq_transpose_of_trivial,
      (h𝔞.isSymm _ hT𝔞).eq, RCLike.re_to_real, trace_mul_comm] at h1
    rw [← trace_commutator_mul_of_commutator_eq_smul (hXμ Y), h1, hχ]
  obtain ⟨hnonneg, hzero⟩ := trace_ad_nonneg_and_lie_transpose_mem hX𝔮 (h𝔞𝔮 _ hT𝔞)
  rw [← hT] at hnonneg hzero
  refine ⟨nonneg_of_mul_nonneg_left hnonneg (trace_mul_transpose_pos hX0), fun hμ0 h0 ↦ ?_⟩
  -- `ad Xᵀ` preserves `𝔮`, which contains some `H ∈ 𝔞` with `μ H ≠ 0`.
  obtain ⟨H, hH⟩ := DFunLike.ne_iff.1 hμ0
  have h2 := hzero (by rw [h0, zero_mul]) H (h𝔞𝔮 H H.property)
  rw [Ring.lie_def, ← neg_sub, (h𝔞.isSymm H H.property).mul_transpose_sub_transpose_mul_eq_neg_smul
    (hXμ H), neg_neg] at h2
  exact (𝔮.toSubmodule.smul_mem_iff hH).1 h2

/-- **Subalgebras containing the minimal parabolic subalgebra.** Let the Lie algebra `𝔤` of `G` be
stable under transposition, `𝔞` a maximal abelian subspace of its symmetric part, and `H₀ ∈ 𝔞`.
Every Lie subalgebra `𝔮` of `𝔤` containing the sum of the eigenspaces of `ad H₀` on `𝔤` with
non-negative eigenvalue is the corresponding sum for some `Y ∈ 𝔞`. For regular `H₀`, these are the
subalgebras containing the minimal parabolic subalgebra of `H₀`; the statement holds for every
`H₀ ∈ 𝔞`. -/
theorem exists_eq_nonnegEigenspaces_of_le
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) {H₀ : Matrix m m ℝ} (hH₀ : H₀ ∈ 𝔞)
    {𝔮 : LieSubalgebra ℝ (Matrix m m ℝ)} (h𝔮 : 𝔮 ≤ G.linearLieSubalgebra)
    (hle : G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) H₀).nonnegEigenspaces ≤
      𝔮.toSubmodule) :
    ∃ Y ∈ 𝔞, 𝔮.toSubmodule =
      G.linearLieSubalgebra.toSubmodule ⊓ (ad ℝ (Matrix m m ℝ) Y).nonnegEigenspaces := by
  lift H₀ to 𝔞 using hH₀
  have hroot {μ : Dual ℝ 𝔞} {Z : Matrix m m ℝ} (hZ : Z ∈ G.restrictedRootSpace 𝔞 μ) (hZ0 : Z ≠ 0)
      (h0 : 0 ≤ μ H₀) : Z ∈ 𝔮 :=
    hle ⟨mem_linearLieSubalgebra_iff.2 (mem_restrictedRootSpace.1 hZ).1,
      (mem_nonnegEigenspaces_ad_iff_of_mem_restrictedRootSpace hZ hZ0 H₀).2 h0⟩
  have h𝔞𝔮 (H : Matrix m m ℝ) (hH : H ∈ 𝔞) : H ∈ 𝔮 := by
    rcases eq_or_ne H 0 with rfl | hH0
    · exact zero_mem _
    exact hroot (μ := 0) (mem_restrictedRootSpace_zero.2
      ⟨h𝔞.mem_linearLieAlgebra H hH, fun H' hH' ↦ h𝔞.commute H' hH' H hH⟩) hH0 le_rfl
  obtain ⟨Y, hY⟩ := h𝔞.exists_forall_nonneg_and_transpose_mem hstar h𝔞𝔮
  refine ⟨Y, Y.property, ?_⟩
  rw [inf_nonnegEigenspaces_ad_eq_iSup h𝔞.isSymm h𝔞.commute h𝔞.mem_linearLieAlgebra]
  refine le_antisymm (le_of_forall_mem_restrictedRootSpace h𝔞.isSymm h𝔞.commute h𝔮
    (fun H hH Z hZ ↦ 𝔮.lie_mem (h𝔞𝔮 H hH) hZ) fun μ Z hZ hZ𝔮 hZ0 ↦ ?_)
    (iSup₂_le fun μ hμ Z hZ ↦ ?_)
  · exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (hY μ Z hZ hZ𝔮 hZ0).1 hZ)
  · rcases eq_or_ne Z 0 with rfl | hZ0
    · exact zero_mem _
    rcases le_or_gt 0 (μ H₀) with h0 | h0
    · exact hroot hZ hZ0 h0
    · -- `Zᵀ ∈ 𝔤_{-μ}` lies in `𝔮`, so `0 ≤ -μ Y`. Hence `μ Y = 0`, and `Z = Zᵀᵀ ∈ 𝔮`.
      have hZT := (transpose_mem_restrictedRootSpace_neg_iff hstar h𝔞.isSymm).2 hZ
      have hZT0 : Zᵀ ≠ 0 := (transpose_eq_zero (M := Z)).not.2 hZ0
      obtain ⟨h1, h2⟩ := hY (-μ) Zᵀ hZT (hroot hZT hZT0 (by simpa using h0.le)) hZT0
      rw [LinearMap.neg_apply] at h1 h2
      have hμ0 : -μ ≠ 0 := fun h ↦ h0.ne (by rw [neg_eq_zero.1 h, LinearMap.zero_apply])
      simpa using h2 hμ0 (by linarith)

end IsMaximalAbelianSymmetric

end Subgroup
