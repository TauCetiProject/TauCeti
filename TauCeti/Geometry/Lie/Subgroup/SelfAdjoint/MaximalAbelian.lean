/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.MaximalCommuting
public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Maximal abelian subspaces of the symmetric matrices in a matrix Lie algebra

Let `G` be a subgroup of `GL m ℝ`, with Lie algebra `𝔤 = {X | ∀ t, exp (t X) ∈ G}`
(`Subgroup.linearLieAlgebra`). This file defines the data from which the minimal parabolic
subgroups of a self-adjoint linear group are built:

* `Subgroup.IsMaximalAbelianSymmetric G 𝔞`: `𝔞` is a maximal abelian subspace
  (`Submodule.IsMaximalAbelianIn`) of the symmetric part `𝔭` of `𝔤`
  (`Subgroup.hermitianLieSubmodule`). Equivalently, `𝔞` consists of commuting symmetric elements of
  `𝔤`, and contains every symmetric element of `𝔤` that commutes with all of `𝔞`;
* `Subgroup.IsRegularElement G 𝔞 H₀`: `H₀ ∈ 𝔞`, and every element of `𝔤` commuting with `H₀`
  commutes with all of `𝔞`.

Maximal abelian subspaces of `𝔭` exist, one through each element of `𝔭`. These statements hold
for every subgroup `G`: `𝔤` is always a Lie subalgebra (`Subgroup.mem_linearLieSubalgebra_iff`).
The description of regular elements by restricted roots, and their existence, are in
`TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RestrictedRoot`
(`Subgroup.isRegularElement_iff_forall_restrictedRoots_apply_ne_zero`,
`Subgroup.IsMaximalAbelianSymmetric.exists_isRegularElement`).

In `GL₂(ℝ)` the diagonal matrices form a maximal abelian subspace, in which `diag(1, 0)` is regular
and `1` is not. The line through `diag(1, -1)` is abelian but not maximal, as it misses `1`.

## Main results

* `Subgroup.IsMaximalAbelianSymmetric.mk`,
  `Subgroup.IsMaximalAbelianSymmetric.mem_of_forall_commute`: the description by commuting
  symmetric elements.
* `Subgroup.IsMaximalAbelianSymmetric.eq_of_le`: comparable maximal abelian subspaces are equal.
* `Subgroup.exists_isMaximalAbelianSymmetric_mem`, `Subgroup.exists_isMaximalAbelianSymmetric`.
* `Subgroup.isRegularElement_bot`: `0` is a regular element of `𝔞 = 0`.
* `Subgroup.IsRegularElement.mem_iff_commute`: a regular `H₀` determines `𝔞`, as the symmetric
  elements of `𝔤` commuting with `H₀`; `Subgroup.IsRegularElement.eq_of_commute`: maximal abelian
  subspaces with commuting regular elements are equal.
* `Subgroup.IsMaximalAbelianSymmetric.mem_orthogonalNormalizer_of_commute`: an orthogonal `w ∈ G`
  normalizes `𝔞` as soon as `w⁻¹ * H₀ * w` commutes with a regular `H₀`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §4 and Ch. VII §2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `𝔞` is a **maximal abelian subspace of the symmetric part** of the Lie algebra `𝔤` of a
subgroup `G` of `GL m ℝ`: a maximal abelian subspace of `G.hermitianLieSubmodule`. Its elements are
symmetric, lie in `𝔤` and commute with each other, and every symmetric element of `𝔤` commuting
with all of `𝔞` lies in `𝔞` (`Subgroup.IsMaximalAbelianSymmetric.mk`). -/
def IsMaximalAbelianSymmetric (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) : Prop :=
  𝔞.IsMaximalAbelianIn G.hermitianLieSubmodule

/-- `H₀` is a **regular element** of the subspace `𝔞` for a subgroup `G` of `GL m ℝ`: it lies in
`𝔞`, and every element of the Lie algebra of `G` that commutes with `H₀` commutes with all of
`𝔞`. -/
structure IsRegularElement (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ))
    (H₀ : Matrix m m ℝ) : Prop where
  mem : H₀ ∈ 𝔞
  commute_of_commute : ∀ Z ∈ G.linearLieAlgebra, Commute Z H₀ → ∀ H ∈ 𝔞, Commute Z H

variable {G : Subgroup (GL m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)} {H₀ : Matrix m m ℝ}

/-- `IsMaximalAbelianSymmetric G 𝔞` says that `𝔞` is a maximal abelian subspace of
the symmetric part `𝔭` of the Lie algebra of `G`. -/
theorem isMaximalAbelianSymmetric_iff_isMaximalAbelianIn :
    G.IsMaximalAbelianSymmetric 𝔞 ↔ 𝔞.IsMaximalAbelianIn G.hermitianLieSubmodule :=
  Iff.rfl

namespace IsMaximalAbelianSymmetric

/-- A subspace of commuting symmetric elements of the Lie algebra of `G`, containing every
symmetric element of the Lie algebra that commutes with all of it, is a maximal abelian subspace
of the symmetric part. -/
theorem mk (isSymm : ∀ H ∈ 𝔞, H.IsSymm) (mem_linearLieAlgebra : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (commute : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H')
    (mem_of_forall_commute :
      ∀ Z ∈ G.linearLieAlgebra, Z.IsSymm → (∀ H ∈ 𝔞, Commute Z H) → Z ∈ 𝔞) :
    G.IsMaximalAbelianSymmetric 𝔞 := by
  refine Submodule.IsMaximalAbelianIn.mk (fun H hH ↦ mem_hermitianLieSubmodule_iff_isSymm.2
    ⟨isSymm H hH, mem_linearLieAlgebra H hH⟩)
    (fun x hx y hy ↦ commute_iff_lie_eq.1 (commute x hx y hy)) fun 𝔟 h𝔟 h𝔟ab hle Z hZ ↦ ?_
  obtain ⟨hs, hl⟩ := mem_hermitianLieSubmodule_iff_isSymm.1 (h𝔟 hZ)
  exact mem_of_forall_commute Z hl hs fun H hH ↦ commute_iff_lie_eq.2 (h𝔟ab Z hZ H (hle hH))

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-- The elements of `𝔞` are symmetric. -/
theorem isSymm (H : Matrix m m ℝ) (hH : H ∈ 𝔞) : H.IsSymm :=
  (mem_hermitianLieSubmodule_iff_isSymm.1 (Submodule.IsMaximalAbelianIn.le h𝔞 hH)).1

/-- The elements of `𝔞` lie in the Lie algebra of `G`. -/
theorem mem_linearLieAlgebra (H : Matrix m m ℝ) (hH : H ∈ 𝔞) : H ∈ G.linearLieAlgebra :=
  (mem_hermitianLieSubmodule_iff_isSymm.1 (Submodule.IsMaximalAbelianIn.le h𝔞 hH)).2

/-- The elements of `𝔞` are Hermitian. -/
theorem isHermitian {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : H.IsHermitian :=
  (conjTranspose_eq_transpose_of_trivial H).trans (h𝔞.isSymm H hH)

/-- The elements of `𝔞` are self-adjoint. -/
theorem isSelfAdjoint {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : IsSelfAdjoint H :=
  Matrix.isHermitian_iff_isSelfAdjoint.1 (h𝔞.isHermitian hH)

/-- The exponential of an element of `𝔞` lies in `G`. -/
theorem expUnit_mem {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : TauCeti.expUnit H ∈ G := by
  simpa using mem_linearLieAlgebra_iff.1 (h𝔞.mem_linearLieAlgebra H hH) 1

/-- The elements of `𝔞` commute with each other. -/
theorem commute (H : Matrix m m ℝ) (hH : H ∈ 𝔞) (H' : Matrix m m ℝ) (hH' : H' ∈ 𝔞) :
    Commute H H' :=
  commute_iff_lie_eq.2 (Submodule.IsMaximalAbelianIn.lie_eq_zero h𝔞 hH hH')

/-- **`𝔞` is its own centralizer in the symmetric part**: a symmetric element of the Lie algebra
of `G` commuting with all of `𝔞` lies in `𝔞`. -/
theorem mem_of_forall_commute (Z : Matrix m m ℝ) (hZ : Z ∈ G.linearLieAlgebra) (hs : Z.IsSymm)
    (hc : ∀ H ∈ 𝔞, Commute Z H) : Z ∈ 𝔞 :=
  Submodule.IsMaximalAbelianIn.mem_of_forall_lie_eq_zero h𝔞
    (mem_hermitianLieSubmodule_iff_isSymm.2 ⟨hs, hZ⟩) fun H hH ↦ commute_iff_lie_eq.1 (hc H hH).symm

/-- Comparable maximal abelian subspaces are equal. -/
theorem eq_of_le {𝔞' : Submodule ℝ (Matrix m m ℝ)} (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞')
    (hle : 𝔞 ≤ 𝔞') : 𝔞 = 𝔞' :=
  le_antisymm hle (Submodule.IsMaximalAbelianIn.le_of_ge h𝔞
    (Submodule.IsMaximalAbelianIn.le h𝔞')
    (fun _ hx _ hy ↦ Submodule.IsMaximalAbelianIn.lie_eq_zero h𝔞' hx hy) hle)

end IsMaximalAbelianSymmetric

/-- **Maximal abelian subspaces exist**: every symmetric element of the Lie algebra of
`G` lies in a maximal abelian subspace of its symmetric part. -/
theorem exists_isMaximalAbelianSymmetric_mem {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra)
    (hXs : X.IsSymm) :
    ∃ 𝔞, G.IsMaximalAbelianSymmetric 𝔞 ∧ X ∈ 𝔞 :=
  Submodule.exists_isMaximalAbelianIn_mem (mem_hermitianLieSubmodule_iff_isSymm.2 ⟨hXs, hX⟩)

variable (G) in
/-- The symmetric part of the Lie algebra of `G` has a maximal abelian subspace. -/
theorem exists_isMaximalAbelianSymmetric :
    ∃ 𝔞, G.IsMaximalAbelianSymmetric 𝔞 :=
  (exists_isMaximalAbelianSymmetric_mem zero_mem_linearLieAlgebra transpose_zero).imp
    fun _ h ↦ h.1

section Regular

variable (G) in
/-- For `𝔞 = 0`, `0` is a regular element. -/
theorem isRegularElement_bot : G.IsRegularElement ⊥ 0 :=
  ⟨zero_mem _, fun Z _ _ H hH ↦ by rw [(Submodule.mem_bot ℝ).1 hH]; exact Commute.zero_right Z⟩

/-- A regular element `H₀` determines the maximal abelian subspace `𝔞`: it consists of the
symmetric elements of the Lie algebra commuting with `H₀`. -/
theorem IsRegularElement.mem_iff_commute (hH₀ : G.IsRegularElement 𝔞 H₀)
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) {Z : Matrix m m ℝ} :
    Z ∈ 𝔞 ↔ Z ∈ G.linearLieAlgebra ∧ Z.IsSymm ∧ Commute Z H₀ :=
  ⟨fun hZ ↦ ⟨h𝔞.mem_linearLieAlgebra Z hZ, h𝔞.isSymm Z hZ, h𝔞.commute Z hZ H₀ hH₀.mem⟩,
    fun ⟨hZ, hs, hc⟩ ↦ h𝔞.mem_of_forall_commute Z hZ hs (hH₀.commute_of_commute Z hZ hc)⟩

/-- For a regular element `H₀` of `𝔞`, an orthogonal element `w` of `G` normalizes `𝔞` as soon as
`w⁻¹ * H₀ * w` commutes with `H₀`. -/
theorem IsMaximalAbelianSymmetric.mem_orthogonalNormalizer_of_commute
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (hH₀ : G.IsRegularElement 𝔞 H₀) {w : GL m ℝ}
    (hwG : w ∈ G) (hwK : w ∈ unitarySubgroup (GL m ℝ))
    (hw : Commute (((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * H₀ * w) H₀) :
    w ∈ G.orthogonalNormalizer 𝔞 := by
  have hwT := TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hwK
  have hconj {v : GL m ℝ} (hv : v ∈ G) {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieAlgebra) :
      (v : Matrix m m ℝ) * Z * ((v⁻¹ : GL m ℝ) : Matrix m m ℝ) ∈ G.linearLieAlgebra :=
    mem_linearLieSubalgebra_iff.1
      (conj_mem_linearLieSubalgebra hv (mem_linearLieSubalgebra_iff.2 hZ))
  have hW : innerAut w⁻¹ H₀ ∈ 𝔞 := by
    rw [innerAut_apply, inv_inv]
    refine (hH₀.mem_iff_commute h𝔞).2 ⟨?_, ?_, hw⟩
    · simpa only [inv_inv] using hconj (inv_mem hwG) (h𝔞.mem_linearLieAlgebra H₀ hH₀.mem)
    · simpa only [hwT, transpose_transpose] using
        (h𝔞.isSymm H₀ hH₀.mem).mul_mul_transpose (w : Matrix m m ℝ)ᵀ
  refine mem_orthogonalNormalizer.2 ⟨hwG, hwK, fun H hH ↦ (hH₀.mem_iff_commute h𝔞).2 ⟨?_, ?_, ?_⟩⟩
  · rw [← hwT]
    exact hconj hwG (h𝔞.mem_linearLieAlgebra H hH)
  · exact (h𝔞.isSymm H hH).mul_mul_transpose _
  · -- Conjugate by `w` the relation that `H` commutes with `w⁻¹ * H₀ * w`.
    have h := (h𝔞.commute H hH _ hW).map (innerAut w)
    rwa [innerAut_apply_innerAut_inv, innerAut_apply, hwT] at h

/-- A regular element for `G` is regular for every subgroup of `G`. -/
theorem IsRegularElement.mono {G' : Subgroup (GL m ℝ)} (hH₀ : G.IsRegularElement 𝔞 H₀)
    (h : G' ≤ G) : G'.IsRegularElement 𝔞 H₀ :=
  ⟨hH₀.mem, fun Z hZ ↦ hH₀.commute_of_commute Z
    (mem_linearLieAlgebra_iff.2 fun t ↦ h (mem_linearLieAlgebra_iff.1 hZ t))⟩

/-- The negative of a regular element is regular. -/
theorem IsRegularElement.neg (hH₀ : G.IsRegularElement 𝔞 H₀) : G.IsRegularElement 𝔞 (-H₀) :=
  ⟨neg_mem hH₀.mem, fun Z hZ hc ↦ hH₀.commute_of_commute Z hZ (Commute.neg_right_iff.1 hc)⟩

/-- Two maximal abelian subspaces with commuting regular elements are equal. -/
theorem IsRegularElement.eq_of_commute {𝔞' : Submodule ℝ (Matrix m m ℝ)} {H₀' : Matrix m m ℝ}
    (hH₀ : G.IsRegularElement 𝔞 H₀) (hH₀' : G.IsRegularElement 𝔞' H₀')
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞')
    (hc : Commute H₀ H₀') : 𝔞 = 𝔞' := by
  -- Each regular element lies in the other subspace.
  have hmem : H₀ ∈ 𝔞' := (hH₀'.mem_iff_commute h𝔞').2
    ⟨h𝔞.mem_linearLieAlgebra _ hH₀.mem, h𝔞.isSymm _ hH₀.mem, hc⟩
  exact (h𝔞'.eq_of_le h𝔞 fun H hH ↦ (hH₀.mem_iff_commute h𝔞).2
    ⟨h𝔞'.mem_linearLieAlgebra H hH, h𝔞'.isSymm H hH, h𝔞'.commute H hH H₀ hmem⟩).symm

end Regular

end Subgroup
