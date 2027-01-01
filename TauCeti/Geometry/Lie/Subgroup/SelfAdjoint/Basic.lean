/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Matrix
public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
import TauCeti.Algebra.Lie.CartanInvolution.Matrix
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Analysis.Matrix.Hermitian.Commutator
import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.ConnectedComponents

/-!
# Self-adjoint linear groups

A subgroup `G` of `GL m ℝ`, for a finite index type `m`, is a *self-adjoint linear group*
(`Subgroup.IsSelfAdjointLinearGroup`) if it is closed, stable under transposition, and has finitely
many connected components. Examples are `GL(n, ℝ)`, `SL(n, ℝ)`, `O(p, q)`, `Sp(2n, ℝ)`, and
`SU(p, q)` embedded in the real matrices of twice the size.

Transposition is written `star`, which over `ℝ` is the transpose. Let
`𝔤 = {X | ∀ t : ℝ, exp (t X) ∈ G}` be the Lie algebra of `G` (`Subgroup.linearLieAlgebra`), and let
`K = G ⊓ O(m)`, where `O(m)` is written `unitarySubgroup (GL m ℝ)`.

The hypotheses are used as follows.

* `K` is the fixed group of `θ g = (gᵀ)⁻¹` in `G`, for any `G`
  (`TauCeti.mem_unitarySubgroup_GL_iff_inverseTranspose_eq_self`), and is compact when `G` is closed
  (`Subgroup.isCompact_inf_unitarySubgroup_of_isClosed`).
* The Lie algebra of `K` is the skew part of `𝔤`, for any `G`
  (`Subgroup.mem_linearLieAlgebra_inf_unitarySubgroup_iff`). When `G` is transpose-stable, so is
  `𝔤` (`Subgroup.star_mem_linearLieAlgebra`), and `𝔤` is the direct sum of its symmetric and
  skew parts. The trace form `tr (X Y)` is positive definite on the
  first and negative definite on the second (`Matrix.IsSymm.trace_mul_self_pos`,
  `Matrix.trace_mul_self_neg_of_transpose_eq_neg`), and the two are orthogonal
  (`Matrix.IsSymm.trace_transpose_mul_eq_zero`).
* When `G` is transpose-stable, `𝔤` is reductive: it is the direct sum of its centre and
  its derived algebra, which is semisimple.
* Finiteness of the set of components is needed for the polar decomposition: every `g ∈ G` is
  uniquely `k * exp X` with `k ∈ K` and `X ∈ 𝔤` symmetric.

The results that need only some of the three conditions are stated with those conditions as
hypotheses; the main ones on `𝔤` are restated for self-adjoint linear groups. The homeomorphism
`K × 𝔭 ≃ₜ G` behind the polar decomposition is `Subgroup.cartanHomeomorphOfIsClosed`. For a
symmetric `X ∈ 𝔤`, `ad X` is diagonalizable on `𝔤` by
`Matrix.IsHermitian.iSup_eigenspace_ad_eq_top`.

## Main definitions

* `Subgroup.IsSelfAdjointLinearGroup`.
* `Subgroup.IsSelfAdjointLinearGroup.finiteCartanMatrixModel`: a self-adjoint linear group as its
  own global matrix-cover model, after numbering the coordinates.

## Main results

* `Subgroup.IsSelfAdjointLinearGroup.existsUnique_mul_expUnit`: the polar decomposition, and
  `Subgroup.existsUnique_mul_expUnit_of_star_mem`: the same for a transpose-stable subgroup
  containing the exponential lines through its symmetric exponentials.
* `Subgroup.existsUnique_isSymm_add_transpose_eq_neg_of_star_mem`: `𝔤 = 𝔭 ⊕ 𝔨`.
* `Subgroup.transpose_mem_linearLieAlgebra_l2_opNorm`,
  `Subgroup.transpose_mem_linearLieSubalgebra_l2_opNorm`,
  `Subgroup.sub_transpose_mem_linearLieSubalgebra_inf_unitarySubgroup`: for transpose-stable `G` and
  `X ∈ 𝔤`, the transpose `Xᵀ` lies in `𝔤` and `X - Xᵀ` in the Lie algebra of `K`.
* `Subgroup.hasCentralRadical_linearLieSubalgebra_l2_opNorm`: `𝔤` is reductive. For a self-adjoint
  linear group, `Subgroup.IsSelfAdjointLinearGroup.isCompl_center_derivedSeries` and
  `Subgroup.IsSelfAdjointLinearGroup.isSemisimple_derivedSeries` give `𝔤 = Z(𝔤) ⊕ [𝔤, 𝔤]` with
  `[𝔤, 𝔤]` semisimple.
* `Subgroup.linearLieSubalgebra_le_of_forall_eigenvector`: the eigenvectors of `ad X` in `𝔤` span
  it, for any `G` and every symmetric `X ∈ 𝔤`.
* `Subgroup.commute_of_forall_commute_inf_unitarySubgroup`: for transpose-stable `G`, a symmetric
  `Φ ∈ 𝔤` commuting with `K` commutes with `𝔤`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Ch. 2 §2.1.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup TauCeti

open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : Type*} [Fintype m] [DecidableEq m]

namespace Subgroup

variable {G : Subgroup (GL m ℝ)}

/-- A **self-adjoint linear group**: a closed subgroup of `GL m ℝ` that is stable under
transposition and has finitely many connected components. -/
structure IsSelfAdjointLinearGroup (G : Subgroup (GL m ℝ)) : Prop where
  /-- `G` is closed in `GL m ℝ`. -/
  isClosed : IsClosed (G : Set (GL m ℝ))
  /-- `G` is stable under transposition, which over `ℝ` is `star`. -/
  star_mem : ∀ g ∈ G, star g ∈ G
  /-- `G` has finitely many connected components. -/
  finite_connectedComponents : Finite (ConnectedComponents G)

/-! ### Results that do not need all three conditions -/

/-- **The Lie algebra of a transpose-stable subgroup of `GL m ℝ` is the direct sum of its
symmetric and skew parts.** Every `X ∈ 𝔤` is uniquely `P + Z` with `P, Z ∈ 𝔤`, `P` symmetric and
`Z` skew. This is the decomposition `𝔤 = 𝔭 ⊕ 𝔨` for the Cartan involution `X ↦ -Xᵀ`. -/
theorem existsUnique_isSymm_add_transpose_eq_neg_of_star_mem (hG : ∀ g ∈ G, star g ∈ G)
    {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra) :
    ∃! p : Matrix m m ℝ × Matrix m m ℝ, (p.1 ∈ G.linearLieAlgebra ∧ p.1.IsSymm) ∧
      (p.2 ∈ G.linearLieAlgebra ∧ p.2ᵀ = -p.2) ∧ X = p.1 + p.2 := by
  have hL (Y : Matrix m m ℝ) (hY : Y ∈ G.linearLieSubalgebra) : Yᴴ ∈ G.linearLieSubalgebra :=
    star_mem_linearLieSubalgebra hG hY
  set θ := G.linearLieSubalgebra.restrictNegConjTranspose hL
  have hc := (θ.isCompl_fixedSubalgebra_cartanP two_ne_zero.isUnit
    (G.linearLieSubalgebra.restrictNegConjTranspose_involutive hL)).symm
  have hmem {Y : Matrix m m ℝ} : Y ∈ G.linearLieSubalgebra ↔ Y ∈ G.linearLieAlgebra :=
    mem_linearLieSubalgebra_iff
  have hp {Y : G.linearLieSubalgebra} : Y ∈ θ.cartanP ↔ (Y : Matrix m m ℝ).IsSymm := by
    rw [LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff,
      conjTranspose_eq_transpose_of_trivial, IsSymm]
  have hk {Y : G.linearLieSubalgebra} :
      Y ∈ θ.toLieHom.fixedSubalgebra.toSubmodule ↔ (Y : Matrix m m ℝ)ᵀ = -Y := by
    rw [LieSubalgebra.mem_toSubmodule,
      LieSubalgebra.mem_fixedSubalgebra_restrictNegConjTranspose_iff,
      conjTranspose_eq_transpose_of_trivial]
  obtain ⟨⟨P, Z⟩, hPZ, huniq⟩ := Submodule.existsUnique_add_of_isCompl_prod hc ⟨X, hmem.2 hX⟩
  refine ⟨((P : G.linearLieSubalgebra), (Z : G.linearLieSubalgebra)),
    ⟨⟨hmem.1 (P : G.linearLieSubalgebra).property, hp.1 P.property⟩,
      ⟨hmem.1 (Z : G.linearLieSubalgebra).property, hk.1 Z.property⟩, ?_⟩, ?_⟩
  · rw [← AddMemClass.coe_add, hPZ]
  · rintro ⟨P', Z'⟩ ⟨⟨hP', hsP⟩, ⟨hZ', hsZ⟩, rfl⟩
    have h := huniq (⟨⟨P', hmem.2 hP'⟩, hp.2 hsP⟩, ⟨⟨Z', hmem.2 hZ'⟩, hk.2 hsZ⟩)
      (Subtype.ext (AddMemClass.coe_add _ _ _))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (congrArg (fun Y : θ.cartanP ↦ ((Y : G.linearLieSubalgebra) : Matrix m m ℝ)) h1)
      (congrArg (fun Y : θ.toLieHom.fixedSubalgebra.toSubmodule ↦
        ((Y : G.linearLieSubalgebra) : Matrix m m ℝ)) h2)

/-- The linear Lie algebra of a transpose-stable subgroup of `GL m ℝ` is stable under transposition.
For the `ℓ∞` operator norm on matrices this is `Subgroup.transpose_mem_linearLieAlgebra`; here the
norm is the `ℓ²` operator norm. -/
theorem transpose_mem_linearLieAlgebra_l2_opNorm (hG : ∀ g ∈ G, star g ∈ G)
    {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra) : Xᵀ ∈ G.linearLieAlgebra := by
  have h := star_mem_linearLieAlgebra hG hX
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- The Lie algebra of a transpose-stable subgroup of `GL m ℝ`, as a Lie subalgebra, is stable under
transposition. For the `ℓ∞` operator norm on matrices this is
`Subgroup.transpose_mem_linearLieSubalgebra`; here the norm is the `ℓ²` operator norm. -/
theorem transpose_mem_linearLieSubalgebra_l2_opNorm (hG : ∀ g ∈ G, star g ∈ G)
    {X : Matrix m m ℝ} (hX : X ∈ G.linearLieSubalgebra) : Xᵀ ∈ G.linearLieSubalgebra :=
  mem_linearLieSubalgebra_iff.2 <|
    transpose_mem_linearLieAlgebra_l2_opNorm hG (mem_linearLieSubalgebra_iff.1 hX)

/-- For an element `X` of the Lie algebra of a transpose-stable subgroup `G` of `GL m ℝ`, the skew
matrix `X - Xᵀ`, which is twice the skew part of `X`, lies in the Lie algebra of `K = G ∩ O(m)`. -/
theorem sub_transpose_mem_linearLieSubalgebra_inf_unitarySubgroup (hG : ∀ g ∈ G, star g ∈ G)
    {X : Matrix m m ℝ} (hX : X ∈ G.linearLieSubalgebra) :
    X - Xᵀ ∈ (G ⊓ unitarySubgroup (GL m ℝ)).linearLieSubalgebra :=
  mem_linearLieSubalgebra_iff.2 (mem_linearLieAlgebra_inf_unitarySubgroup_iff.2
    ⟨mem_linearLieSubalgebra_iff.1
      (sub_mem hX (transpose_mem_linearLieSubalgebra_l2_opNorm hG hX)), by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_transpose, neg_sub]⟩)

/-- **The polar decomposition of a transpose-stable subgroup of `GL m ℝ`** containing the line
`t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G` (which holds when `G` is closed with
finitely many connected components, `Subgroup.expUnit_smul_mem_of_isClosed`): every `g ∈ G` is
uniquely `k * exp X` with `k ∈ G ∩ O(m)` and `X` a symmetric element of the Lie algebra of `G`. -/
theorem existsUnique_mul_expUnit_of_star_mem (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → expUnit x ∈ G → ∀ t : ℝ, expUnit (t • x) ∈ G)
    {g : GL m ℝ} (hg : g ∈ G) :
    ∃! p : GL m ℝ × Matrix m m ℝ, p.1 ∈ G ⊓ unitarySubgroup (GL m ℝ) ∧
      p.2 ∈ G.linearLieAlgebra ∧ p.2.IsSymm ∧ g = p.1 * expUnit p.2 := by
  have hsymm (X : Matrix m m ℝ) : IsSelfAdjoint X ↔ X.IsSymm :=
    isHermitian_iff_isSelfAdjoint.symm.trans isHermitian_iff_isSymm
  obtain ⟨⟨k, X⟩, hkX, huniq⟩ := G.existsUnique_unitary_mul_exp hstar hexp hg
  refine ⟨(Unitary.toUnits (k : unitary (Matrix m m ℝ)), X),
    ⟨⟨k.property, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 k.val.property⟩,
      mem_linearLieAlgebra_iff.2 X.property, (hsymm _).1 X.val.property, Units.ext ?_⟩, ?_⟩
  · simpa using hkX
  · rintro ⟨k', X'⟩ ⟨hk', hX', hs, h⟩
    let u : unitary (Matrix m m ℝ) := ⟨k', mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk'.2⟩
    have hu : Unitary.toUnits u = k' := Units.ext (Unitary.val_toUnits_apply u)
    have := huniq (⟨u, hu ▸ hk'.1⟩, ⟨⟨X', (hsymm _).2 hs⟩, mem_linearLieAlgebra_iff.1 hX'⟩)
      (by simpa using congrArg Units.val h)
    rw [Prod.ext_iff] at this
    refine Prod.ext (Units.ext ?_) (congrArg (fun Y ↦ (Y.val : Matrix m m ℝ)) this.2)
    simpa [u] using congrArg Subtype.val (congrArg Subtype.val this.1)

/-- **The Lie algebra of a transpose-stable subgroup of `GL m ℝ` is reductive**: its radical
is its centre. For the `ℓ∞` operator norm on matrices this is
`Subgroup.hasCentralRadical_linearLieSubalgebra`; here the norm is the `ℓ²` operator norm. -/
theorem hasCentralRadical_linearLieSubalgebra_l2_opNorm (hG : ∀ g ∈ G, star g ∈ G) :
    LieAlgebra.HasCentralRadical ℝ G.linearLieSubalgebra :=
  (G.linearLieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose
    fun _ ↦ star_mem_linearLieSubalgebra hG).hasCentralRadical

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
    hS c Z Z.property (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hZ))

/-- For a transpose-stable subgroup `G` of `GL m ℝ`, a symmetric `Φ ∈ 𝔤` commuting with the
orthogonal elements of `G` commutes with all of `𝔤`. It commutes with the skew part `𝔨` of `𝔤`, the
Lie algebra of `K = G ∩ O(m)`; for symmetric `A ∈ 𝔤` the commutator `C = [A, Φ]` is skew, so it
commutes with `Φ`, and `tr (C C) = tr (A [Φ, C]) = 0` forces `C = 0`. -/
theorem commute_of_forall_commute_inf_unitarySubgroup (hstar : ∀ g ∈ G, star g ∈ G)
    {Φ : Matrix m m ℝ} (hΦ : Φ ∈ G.linearLieAlgebra) (hΦs : Φ.IsSymm)
    (hK : ∀ k ∈ G ⊓ unitarySubgroup (GL m ℝ), Commute (k : Matrix m m ℝ) Φ)
    {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra) : Commute Φ X := by
  -- `Φ` commutes with the skew part `𝔨` of `𝔤`, the Lie algebra of `K`.
  have hskew {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieAlgebra) (hZs : Zᵀ = -Z) : Commute Φ Z := by
    refine forall_commute_exp_smul_iff.1 fun t ↦ ?_
    have h : expUnit (t • Z) ∈ G ⊓ unitarySubgroup (GL m ℝ) :=
      mem_linearLieAlgebra_iff.1 (mem_linearLieAlgebra_inf_unitarySubgroup_iff.2
        ⟨hZ, by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hZs]⟩) t
    simpa using (hK _ h).symm
  -- For symmetric `A ∈ 𝔤`, the commutator `C = [A, Φ]` is skew, so it commutes with `Φ`, and then
  -- `tr (C C) = tr (A [Φ, C]) = 0` forces `C = 0`.
  have hsymm {A : Matrix m m ℝ} (hA : A ∈ G.linearLieAlgebra) (hAs : A.IsSymm) :
      Commute Φ A := by
    set C := A * Φ - Φ * A with hCdef
    have hC : C ∈ G.linearLieAlgebra := commutator_mem_linearLieAlgebra hA hΦ
    have hCs : Cᵀ = -C := by
      rw [hCdef, transpose_sub, transpose_mul, transpose_mul, hAs.eq, hΦs.eq, neg_sub]
    have hΦC := hskew hC hCs
    have hCC : (C * C).trace = 0 := by
      have h := trace_commutator_mul A Φ C
      rw [← hCdef, hΦC.eq, sub_self, Matrix.mul_zero, trace_zero] at h
      exact h
    have hC0 : C = 0 := by
      by_contra hne
      exact (trace_mul_self_neg_of_transpose_eq_neg hCs hne).ne hCC
    exact (commute_iff_eq Φ A).2 (sub_eq_zero.1 hC0).symm
  obtain ⟨⟨P, Z⟩, ⟨⟨hP, hPs⟩, ⟨hZ, hZs⟩, hXPZ⟩, -⟩ :=
    existsUnique_isSymm_add_transpose_eq_neg_of_star_mem hstar hX
  rw [hXPZ]
  exact (hsymm hP hPs).add_right (hskew hZ hZs)

namespace IsSelfAdjointLinearGroup

variable (hG : G.IsSelfAdjointLinearGroup)

include hG

/-- Being a self-adjoint linear group does not depend on the labelling of the coordinates. -/
theorem map_reindexGL {n : Type*} [Fintype n] [DecidableEq n] (e : m ≃ n) :
    (G.map (e.reindexGL ℝ : GL m ℝ →* GL n ℝ)).IsSelfAdjointLinearGroup where
  isClosed := Equiv.isClosed_map_reindexGL hG.isClosed
  star_mem := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨star g, hG.star_mem g hg, (Equiv.star_reindexGL e ℝ g).symm⟩
  finite_connectedComponents := by
    have := hG.finite_connectedComponents
    have hc : Continuous (G.equivMapOfInjective (e.reindexGL ℝ : GL m ℝ →* GL n ℝ)
        (e.reindexGL ℝ).injective) :=
      (Equiv.continuous_reindexGL.comp continuous_subtypeVal).subtype_mk _
    exact hc.finite_connectedComponents_of_surjective (MulEquiv.surjective _)

-- The body is exposed so that the dependent field `N` reduces to `Fintype.card m`; the statements
-- of `finiteCartanMatrixModel_H` and `coe_finiteCartanMatrixModel_π_apply` need this.
/-- A self-adjoint linear group has a global matrix-cover model: it is isomorphic to its
conjugate in `GL (Fin N) ℝ` by an enumeration of the coordinates. -/
@[expose]
def finiteCartanMatrixModel : FiniteCartanMatrixModel G :=
  have hG' := hG.map_reindexGL (Fintype.equivFin m)
  .ofContinuousMulEquiv
    ((reindexContinuousMulEquiv ℝ (Fintype.equivFin m)).ofSubgroups G
      (G.map ((Fintype.equivFin m).reindexGL ℝ : GL m ℝ →* GL (Fin (Fintype.card m)) ℝ))
      (congrArg G.map (MonoidHom.ext fun g ↦ congrFun (coe_reindexContinuousMulEquiv _) g)))
    hG'.isClosed hG'.star_mem hG'.finite_connectedComponents

/-- The matrix group of the model of `G` is `G` with the coordinates renumbered by
`Fintype.equivFin m`. -/
@[simp]
theorem finiteCartanMatrixModel_H :
    hG.finiteCartanMatrixModel.H =
      G.map ((Fintype.equivFin m).reindexGL ℝ : GL m ℝ →* GL (Fin (Fintype.card m)) ℝ) :=
  rfl

/-- The covering homomorphism of the model of `G` renumbers the coordinates by
`Fintype.equivFin m`. -/
theorem coe_finiteCartanMatrixModel_π_apply (g : G) :
    (hG.finiteCartanMatrixModel.π g).val =
      (Fintype.equivFin m).reindexGL ℝ g :=
  (ContinuousMulEquiv.coe_ofSubgroups_apply _ _ _).trans
    (congrFun (coe_reindexContinuousMulEquiv _) _)

/-- `K = G ∩ O(m)` is a maximal compact subgroup of `G`. -/
theorem maximal_isCompact_unitarySubgroup_subgroupOf :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G))
      ((unitarySubgroup (GL m ℝ)).subgroupOf G) :=
  maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed hG.isClosed hG.star_mem
    hG.finite_connectedComponents

/-- **The polar decomposition of a self-adjoint linear group**: every `g ∈ G` is uniquely
`k * exp X` with `k ∈ G ∩ O(m)` and `X` a symmetric element of the Lie algebra of `G`. -/
theorem existsUnique_mul_expUnit {g : GL m ℝ} (hg : g ∈ G) :
    ∃! p : GL m ℝ × Matrix m m ℝ, p.1 ∈ G ⊓ unitarySubgroup (GL m ℝ) ∧
      p.2 ∈ G.linearLieAlgebra ∧ p.2.IsSymm ∧ g = p.1 * expUnit p.2 :=
  existsUnique_mul_expUnit_of_star_mem hG.star_mem
    (expUnit_smul_mem_of_isClosed hG.isClosed hG.star_mem hG.finite_connectedComponents) hg

/-! ### The Lie algebra -/

/-- **The Lie algebra of a self-adjoint linear group is the direct sum of its symmetric and skew
parts.** Every `X ∈ 𝔤` is uniquely `P + Z` with `P, Z ∈ 𝔤`, `P` symmetric and `Z` skew. -/
theorem existsUnique_isSymm_add_transpose_eq_neg {X : Matrix m m ℝ}
    (hX : X ∈ G.linearLieAlgebra) :
    ∃! p : Matrix m m ℝ × Matrix m m ℝ, (p.1 ∈ G.linearLieAlgebra ∧ p.1.IsSymm) ∧
      (p.2 ∈ G.linearLieAlgebra ∧ p.2ᵀ = -p.2) ∧ X = p.1 + p.2 :=
  existsUnique_isSymm_add_transpose_eq_neg_of_star_mem hG.star_mem hX

/-- The Lie algebra of a self-adjoint linear group is the direct sum of its centre and its derived
algebra. -/
theorem isCompl_center_derivedSeries :
    IsCompl (LieAlgebra.center ℝ G.linearLieSubalgebra)
      (LieAlgebra.derivedSeries ℝ G.linearLieSubalgebra 1) :=
  have := hasCentralRadical_linearLieSubalgebra_l2_opNorm hG.star_mem
  TauCeti.isCompl_center_derivedSeries ℝ G.linearLieSubalgebra

/-- The derived algebra of the Lie algebra of a self-adjoint linear group is semisimple. -/
theorem isSemisimple_derivedSeries :
    LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ G.linearLieSubalgebra 1) :=
  have := hasCentralRadical_linearLieSubalgebra_l2_opNorm hG.star_mem
  inferInstance

end IsSelfAdjointLinearGroup

end Subgroup
