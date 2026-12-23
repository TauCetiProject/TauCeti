/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.MaximalCommuting
public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Normalizer
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
import TauCeti.Analysis.Matrix.Hermitian.Commutator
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
For symmetric `H`, the operator `X ↦ H X - X H` is symmetric for the trace form, so `𝔤` is the sum
of the joint eigenspaces of these commuting operators, `H ∈ 𝔞`. An element `H₀ ∈ 𝔞` is regular
exactly when no restricted root, that is, no nonzero joint eigenvalue `μ : 𝔞 → ℝ` on `𝔤`, vanishes
at `H₀` (`Subgroup.IsMaximalAbelianSymmetric.isRegularElement_iff_forall_ne_zero`). There are
finitely many restricted roots, so regular elements exist
(`Subgroup.IsMaximalAbelianSymmetric.exists_isRegularElement`).

In `GL₂(ℝ)` the diagonal matrices form a maximal abelian subspace, in which `diag(1, 0)` is regular
and `1` is not. The line through `diag(1, -1)` is abelian but not maximal, as it misses `1`.

## Main results

* `Subgroup.IsMaximalAbelianSymmetric.mk`,
  `Subgroup.IsMaximalAbelianSymmetric.mem_of_forall_commute`: the description by commuting
  symmetric elements.
* `Subgroup.exists_isMaximalAbelianSymmetric_mem`, `Subgroup.exists_isMaximalAbelianSymmetric`.
* `Subgroup.IsMaximalAbelianSymmetric.isRegularElement_iff_forall_ne_zero`,
  `Subgroup.IsMaximalAbelianSymmetric.exists_isRegularElement`.
* `Subgroup.isRegularElement_bot`: `0` is a regular element of `𝔞 = 0`.
* `Subgroup.IsRegularElement.mem_iff_commute`: a regular `H₀` determines `𝔞`, as the symmetric
  elements of `𝔤` commuting with `H₀`.
* `Subgroup.linearLieSubalgebra_le_of_forall_eigenvector`: the eigenvectors of `ad X` in `𝔤` span
  it, for every symmetric `X ∈ 𝔤`, in particular for the elements of `𝔞`.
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

/-- For a symmetric element `X` of the Lie algebra of `G`, this Lie algebra is spanned by
eigenvectors of `ad X`: a subspace of matrices containing all of them contains the Lie algebra. -/
theorem linearLieSubalgebra_le_of_forall_eigenvector {X : Matrix m m ℝ}
    (hX : X ∈ G.linearLieSubalgebra) (hXs : X.IsSymm) {S : Submodule ℝ (Matrix m m ℝ)}
    (hS : ∀ (c : ℝ), ∀ Z ∈ G.linearLieSubalgebra, X * Z - Z * X = c • Z → Z ∈ S) :
    G.linearLieSubalgebra.toSubmodule ≤ S := by
  have hXh : ((⟨X, hX⟩ : G.linearLieSubalgebra) : Matrix m m ℝ).IsHermitian :=
    isHermitian_iff_isSymm.2 hXs
  refine Submodule.comap_subtype_eq_top.1 (eq_top_iff.2 (hXh.iSup_eigenspace_ad_eq_top.ge.trans ?_))
  exact iSup_le fun c Z hZ ↦
    hS c Z Z.property (congrArg Subtype.val (End.mem_eigenspace_iff.1 hZ))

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

/-- `𝔞`, read inside the Lie algebra of `G`. -/
private abbrev inner (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    Submodule ℝ G.linearLieSubalgebra :=
  𝔞.comap G.linearLieSubalgebra.toSubmodule.subtype

/-- An element of `𝔞` on which no restricted root vanishes is regular. -/
private theorem isRegularElement_of_forall_restrictedRoots (hsymm : ∀ H ∈ 𝔞, H.IsSymm)
    (hab : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra) (H : inner G 𝔞)
    (hH : ∀ μ ∈ (inner G 𝔞).restrictedRoots, μ H ≠ 0) :
    G.IsRegularElement 𝔞 ((H : G.linearLieSubalgebra) : Matrix m m ℝ) := by
  set L := G.linearLieSubalgebra
  have hspan : ⨆ μ : Dual ℝ (inner G 𝔞), (inner G 𝔞).restrictedRootSpace μ = ⊤ := by
    refine Submodule.iSup_restrictedRootSpace_eq_top_of_iSup_eigenspace_eq_top
      (fun x hx y hy ↦ Subtype.ext (commute_iff_lie_eq.1 (hab _ hx _ hy))) fun H hH ↦ ?_
    -- `ad H` is the restriction of a symmetric operator on all matrices.
    let D : End ℝ (Matrix m m ℝ) := LinearMap.mulLeft ℝ (H : Matrix m m ℝ) -
      LinearMap.mulRight ℝ (H : Matrix m m ℝ)
    have hD (Z) (hZ : Z ∈ L.toSubmodule) : D Z ∈ L.toSubmodule := L.lie_mem H.property hZ
    have hHh : (H : Matrix m m ℝ).IsHermitian :=
      (conjTranspose_eq_transpose_of_trivial _).trans (hsymm _ hH)
    exact End.genEigenspace_restrict_eq_top (f := D) (k := 1) hD
      hHh.iSup_eigenspace_mulLeft_sub_mulRight_eq_top
  refine ⟨H.property, fun Z hZ hc H' hH' ↦ ?_⟩
  have hker := Submodule.ker_ad_eq_restrictedRootSpace_zero hspan hH
  have hZ' : (⟨Z, mem_linearLieSubalgebra_iff.2 hZ⟩ : L) ∈
      LinearMap.ker (LieAlgebra.ad ℝ L (H : L)) := by
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply]
    exact Subtype.ext (commute_iff_lie_eq.1 hc.symm)
  rw [hker, Submodule.mem_restrictedRootSpace_zero] at hZ'
  exact (commute_iff_lie_eq.2 (congrArg Subtype.val
    (hZ' ⟨⟨H', mem_linearLieSubalgebra_iff.2 (hle H' hH')⟩, hH'⟩))).symm

/-- **Regular elements exist** in every maximal abelian subspace of the symmetric part of the Lie
algebra of `G`. -/
theorem IsMaximalAbelianSymmetric.exists_isRegularElement
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) :
    ∃ H₀, G.IsRegularElement 𝔞 H₀ := by
  obtain ⟨H, hH⟩ := (inner G 𝔞).exists_forall_restrictedRoots_apply_ne_zero
  exact ⟨_, isRegularElement_of_forall_restrictedRoots h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra H hH⟩

/-- **Regular elements lie off the kernels of the restricted roots.** An element `H₀` of a maximal
abelian subspace `𝔞` is regular exactly when `μ H₀ ≠ 0` for every
restricted root `μ`: every nonzero linear functional `μ` on `𝔞` such that some nonzero `Z` in the
Lie algebra of `G` satisfies `H * Z - Z * H = μ H • Z` for all `H ∈ 𝔞`. -/
theorem IsMaximalAbelianSymmetric.isRegularElement_iff_forall_ne_zero
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (H₀ : 𝔞) :
    G.IsRegularElement 𝔞 H₀ ↔ ∀ μ : Dual ℝ 𝔞, μ ≠ 0 →
      (∃ Z ∈ G.linearLieAlgebra, Z ≠ 0 ∧ ∀ H : 𝔞, (H : Matrix m m ℝ) * Z - Z * H = μ H • Z) →
        μ H₀ ≠ 0 := by
  constructor
  · rintro h μ hμ ⟨Z, hZ, hZ0, hZμ⟩ h0
    refine hμ (LinearMap.ext fun H ↦ ?_)
    have hc : Commute Z H₀ := by
      have := hZμ H₀
      rw [h0, zero_smul, sub_eq_zero] at this
      exact this.symm
    have := hZμ H
    rw [(h.commute_of_commute Z hZ hc H H.property).eq, sub_self, eq_comm, smul_eq_zero] at this
    exact this.resolve_right hZ0
  · intro h
    have hmem (H : 𝔞) : (H : Matrix m m ℝ) ∈ G.linearLieSubalgebra :=
      mem_linearLieSubalgebra_iff.2 (h𝔞.mem_linearLieAlgebra H H.property)
    let e : 𝔞 →ₗ[ℝ] inner G 𝔞 :=
      LinearMap.codRestrict (inner G 𝔞)
        (LinearMap.codRestrict G.linearLieSubalgebra.toSubmodule 𝔞.subtype hmem) fun H ↦ H.property
    -- `e` keeps the underlying matrix, and every element of `inner G 𝔞` is in its range.
    have he (H : 𝔞) : ((e H : G.linearLieSubalgebra) : Matrix m m ℝ) = H :=
      (congrArg Subtype.val (LinearMap.codRestrict_apply (inner G 𝔞) _ H)).trans
        (LinearMap.codRestrict_apply _ 𝔞.subtype H)
    have he' (H : inner G 𝔞) : e ⟨_, H.property⟩ = H := Subtype.ext (Subtype.ext (he _))
    refine isRegularElement_of_forall_restrictedRoots h𝔞.isSymm h𝔞.commute
      h𝔞.mem_linearLieAlgebra (e H₀) fun μ hμ ↦ ?_
    obtain ⟨hμ0, hμs⟩ := Submodule.mem_restrictedRoots.1 hμ
    obtain ⟨Z, hZ, hZ0⟩ := (Submodule.ne_bot_iff _).1 hμs
    refine h (μ.comp e) (fun h0 ↦ hμ0 (LinearMap.ext fun H ↦ ?_))
      ⟨Z, mem_linearLieSubalgebra_iff.1 Z.property, by simpa using hZ0,
        fun H ↦ ?_⟩
    · simpa only [LinearMap.comp_apply, LinearMap.zero_apply, he'] using
        DFunLike.congr_fun h0 ⟨_, H.property⟩
    · have := congrArg Subtype.val (Submodule.mem_restrictedRootSpace.1 hZ (e H))
      simpa only [LieSubalgebra.coe_bracket, Ring.lie_def, SetLike.val_smul,
        LinearMap.comp_apply, he] using this

end Regular

end Subgroup
