/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RestrictedRoot
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Normalizer
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Subgroup.Conjugation
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

/-!
# Conjugacy of maximal abelian subspaces of the symmetric part

Let `G` be a closed subgroup of `GL m ℝ` with Lie algebra `𝔤`, let `𝔭` be the symmetric part of `𝔤`,
and let `K⁰` be the identity component of the orthogonal part `K = G ⊓ unitarySubgroup (GL m ℝ)`. An
element `k` acts on matrices by conjugation, written `ConjAct.toConjAct k • H = k * H * k⁻¹`. This
file proves that `K⁰` conjugates every element of `𝔭` into a given maximal abelian subspace `𝔞` of
`𝔭`, and any two maximal abelian subspaces onto each other.

For `Y, H ∈ 𝔭` let `k ∈ K⁰` maximize `tr (k * Y * k⁻¹ * H)` on the compact group `K⁰`, and put
`Y' = k * Y * k⁻¹`. The first derivative along `exp (s Z) * k`, for skew `Z ∈ 𝔤`, is
`tr (Z * [Y', H])`; it vanishes for `Z = [Y', H]`, which is skew, so `Y'` commutes with `H`. For
`H` regular in `𝔞` this puts `Y'` in `𝔞`. The second derivative is `-tr ([Z, Y'] * [Z, H]) ≤ 0`.
When `G` is stable under transposition and `X` is a root vector for the restricted root `μ` of `𝔞`,
taking `Z = X - Xᵀ` gives `μ Y' * μ H ≥ 0`. So if `Y` and `H` are both regular, `k` carries the
subspace of `Y` onto that of `H` and the chamber of `Y` onto that of `H`: no separate argument with
the Weyl group is needed.

`G` need not be connected. Only `G = N_K(𝔞) * G⁰` needs a condition on its components: that `G`
contains `exp (t x)` for every real `t` whenever it contains `exp x` with `x` symmetric. For closed
transpose-stable `G` this amounts to having finitely many components.

Regularity is needed: in `GL₂(ℝ)` every `k` maximizes `tr (k * Y * k⁻¹ * 1) = tr Y`. So is
maximality: the line through a trace-zero symmetric matrix is abelian, but misses the identity.

## Main results

* `Subgroup.exists_mem_commute_smul`: some `k ∈ K⁰` satisfies the first and second order conditions
  above.
* `Subgroup.IsMaximalAbelianSymmetric.smul`, `Subgroup.IsRegularElement.smul`: transport by the
  normalizer of `G`, for the first by its orthogonal elements.
* `Subgroup.comp_orthogonalNormalizerRepresentation_mem_restrictedRoots_iff`: `N_K(𝔞)` permutes the
  restricted roots; `Subgroup.IsRegularElement.orthogonalNormalizerRepresentation`: it permutes the
  regular elements.
* `Subgroup.forall_restrictedRoots_pos_orthogonalNormalizerRepresentation_iff`: if `k ∈ N_K(𝔞)`
  keeps positive the restricted roots positive at `H₀`, it makes no other restricted root positive.
* `Subgroup.IsMaximalAbelianSymmetric.exists_smul_mem`: `𝔭` is the union of the `K⁰`-conjugates
  of `𝔞`.
* `Subgroup.IsMaximalAbelianSymmetric.exists_smul_eq`: two maximal abelian subspaces are
  `K⁰`-conjugate; `Subgroup.IsMaximalAbelianSymmetric.finrank_eq`: they have the same dimension.
* `Subgroup.IsMaximalAbelianSymmetric.exists_smul_eq_and_forall_restrictedRoots_apply_pos_iff`: for
  transpose-stable `G`, the conjugating element can be chosen to match the chambers of two regular
  elements.
* `Subgroup.IsMaximalAbelianSymmetric.exists_orthogonalNormalizer_mul_eq_of_mem_inf`,
  `Subgroup.IsMaximalAbelianSymmetric.exists_orthogonalNormalizer_mul_eq`: `K = N_K(𝔞) * K⁰`; and
  `G = N_K(𝔞) * G⁰` if `G` is moreover stable under transposition and contains `exp (t x)` for every
  real `t` whenever it contains `exp x` with `x` symmetric.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §5 and Ch. VII §2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module Topology Pointwise

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}

/-! ### The maximizer -/

section Maximizer

/-- `A ↦ tr (A * H)` as a continuous linear functional. -/
private def traceMul (H : Matrix m m ℝ) : Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (traceLinearMap m ℝ ℝ ∘ₗ LinearMap.mulRight ℝ H)

private theorem traceMul_apply (H A : Matrix m m ℝ) : traceMul H A = (A * H).trace := by
  simp [traceMul]

/-- The derivative of `s ↦ tr (exp (s Z) * A * exp (-s Z) * H)`. -/
private theorem hasDerivAt_traceMul (Z A H : Matrix m m ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ traceMul H (NormedSpace.exp (s • Z) * A * NormedSpace.exp (-(s • Z))))
      (traceMul H (NormedSpace.exp (s • Z) * (Z * A - A * Z) * NormedSpace.exp (-(s • Z)))) s :=
  (traceMul H).hasFDerivAt.comp_hasDerivAt s (TauCeti.hasDerivAt_exp_smul_conj Z A s)

/-- The first order condition: if, for symmetric `A` and `H` in the Lie algebra, every curve
`s ↦ tr (exp (s Z) * A * exp (-s Z) * H)` with `Z` skew in the Lie algebra has a local maximum at
`0`, then `A` commutes with `H`. -/
private theorem commute_of_forall_isLocalMax {A H : Matrix m m ℝ} (hA : A ∈ G.linearLieAlgebra)
    (hAs : A.IsSymm) (hH : H ∈ G.linearLieAlgebra) (hHs : H.IsSymm)
    (hmax : ∀ Z ∈ G.linearLieAlgebra, Zᵀ = -Z → IsLocalMax (fun s : ℝ ↦
      traceMul H (NormedSpace.exp (s • Z) * A * NormedSpace.exp (-(s • Z)))) 0) : Commute A H := by
  -- The derivative for `Z = [A, H]` is `tr ([Z, A] * H) = tr (Z * Z)`, and `Z` is skew.
  set Z := A * H - H * A
  have hZs : Zᵀ = -Z := by
    rw [transpose_sub, transpose_mul, transpose_mul, hAs, hHs, neg_sub]
  have h0 := (hmax Z (commutator_mem_linearLieAlgebra hA hH) hZs).hasDerivAt_eq_zero
    (hasDerivAt_traceMul Z A H 0)
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, traceMul_apply] at h0
  rw [trace_commutator_mul Z A H] at h0
  by_contra hne
  exact (trace_mul_self_neg_of_transpose_eq_neg hZs fun h ↦
    hne ((commute_iff_eq _ _).2 (sub_eq_zero.1 h))).ne h0

/-- The second order condition: if `s ↦ tr (exp (s Z) * A * exp (-s Z) * H)` has a local maximum at
`0`, then `tr ([Z, A] * [Z, H]) ≥ 0`. -/
private theorem trace_commutator_mul_commutator_nonneg {Z A H : Matrix m m ℝ}
    (hmax : IsLocalMax (fun s : ℝ ↦
      traceMul H (NormedSpace.exp (s • Z) * A * NormedSpace.exp (-(s • Z)))) 0) :
    0 ≤ ((Z * A - A * Z) * (Z * H - H * Z)).trace := by
  have h2 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
    (hasDerivAt_traceMul Z A H 0).continuousAt hmax
  rw [funext fun s ↦ (hasDerivAt_traceMul Z A H s).deriv, (hasDerivAt_traceMul Z _ H 0).deriv] at h2
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, traceMul_apply] at h2
  rwa [← neg_nonneg, ← trace_neg, ← neg_mul, neg_sub, trace_commutator_mul] at h2

/-- **Moving a symmetric element of the Lie algebra to commute with another.** Let `G` be a closed
subgroup of `GL m ℝ`, and `Y`, `H` symmetric elements of its Lie algebra. Some `k` in the identity
component of `G ⊓ unitarySubgroup (GL m ℝ)` conjugates `Y` to a `Y'` commuting with `H` such that
`tr ([Z, Y'] * [Z, H]) ≥ 0` for every skew `Z` in the Lie algebra. These are the first and second
order conditions at a maximum of `tr (k * Y * k⁻¹ * H)`. -/
theorem exists_mem_commute_smul (hG : IsClosed (G : Set (GL m ℝ))) {Y H : Matrix m m ℝ}
    (hY : Y ∈ G.linearLieAlgebra) (hYs : Y.IsSymm) (hH : H ∈ G.linearLieAlgebra) (hHs : H.IsSymm) :
    ∃ k ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
      Commute (ConjAct.toConjAct k • Y) H ∧ ∀ Z ∈ G.linearLieAlgebra, Zᵀ = -Z →
        0 ≤ ((Z * ConjAct.toConjAct k • Y - (ConjAct.toConjAct k • Y) * Z) *
          (Z * H - H * Z)).trace := by
  set K₀ := (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne
  have hKc : IsClosed ((G ⊓ unitarySubgroup (GL m ℝ) : Subgroup (GL m ℝ)) : Set (GL m ℝ)) :=
    hG.inter isCompact_unitarySubgroup.isClosed
  have hcomp : IsCompact (K₀ : Set (GL m ℝ)) :=
    isCompact_unitarySubgroup.of_isClosed_subset (isClosed_ambientConnectedComponentOfOne hKc)
      ((ambientConnectedComponentOfOne_le _).trans inf_le_right)
  obtain ⟨k, hk, hmax⟩ := hcomp.exists_isMaxOn ⟨1, one_mem K₀⟩
    (f := fun k ↦ traceMul H ((k : Matrix m m ℝ) * Y * (k⁻¹ : GL m ℝ)))
    ((traceMul H).continuous.comp ((Units.continuous_val.mul continuous_const).mul
      Units.continuous_coe_inv)).continuousOn
  have hkK := mem_inf.1 (ambientConnectedComponentOfOne_le _ hk)
  have hYk : ConjAct.toConjAct k • Y = (k : Matrix m m ℝ) * Y * (k⁻¹ : GL m ℝ) :=
    ConjAct.units_smul_def _ _
  set Y' := ConjAct.toConjAct k • Y
  have hY'G : Y' ∈ G.linearLieAlgebra :=
    (toConjAct_smul_mem_linearLieAlgebra_iff (le_normalizer hkK.1)).2 hY
  have hY's : Y'.IsSymm :=
    (TauCeti.isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup hkK.2).2 hYs
  -- `s ↦ tr (exp (s Z) * Y' * exp (-s Z) * H)` has a maximum at `s = 0`.
  have hloc (Z) (hZ : Z ∈ G.linearLieAlgebra) (hZs : Zᵀ = -Z) : IsLocalMax (fun s : ℝ ↦
      traceMul H (NormedSpace.exp (s • Z) * Y' * NormedSpace.exp (-(s • Z)))) 0 := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hZK : Z ∈ (G ⊓ unitarySubgroup (GL m ℝ)).linearLieAlgebra :=
      mem_linearLieAlgebra_inf_unitarySubgroup_iff.2
        ⟨hZ, by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hZs]⟩
    have hs : TauCeti.expUnit (s • Z) ∈ K₀ :=
      expUnit_mem_ambientConnectedComponentOfOne (smul_mem_linearLieAlgebra s hZK)
    have h := isMaxOn_iff.1 hmax _ (mul_mem hs hk)
    have he : (((TauCeti.expUnit (s • Z) * k : GL m ℝ)) : Matrix m m ℝ) * Y *
        ((TauCeti.expUnit (s • Z) * k)⁻¹ : GL m ℝ) =
          NormedSpace.exp (s • Z) * Y' * NormedSpace.exp (-(s • Z)) := by
      rw [← TauCeti.expUnit_conj_eq, hYk, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    simpa only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, he, ← hYk] using h
  exact ⟨k, hk, commute_of_forall_isLocalMax hY'G hY's hH hHs hloc,
    fun Z hZ hZs ↦ trace_commutator_mul_commutator_nonneg (hloc Z hZ hZs)⟩

end Maximizer

/-! ### Transport by the orthogonal part -/

variable {𝔞 𝔞' : Submodule ℝ (Matrix m m ℝ)} {H₀ H₀' : Matrix m m ℝ} {k : GL m ℝ}

/-- The conjugate of a maximal abelian subspace of the symmetric part by an orthogonal element of
the normalizer of `G` is one. -/
theorem IsMaximalAbelianSymmetric.smul (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (hk : k ∈ normalizer (G : Set (GL m ℝ))) (hkU : k ∈ unitarySubgroup (GL m ℝ)) :
    G.IsMaximalAbelianSymmetric (ConjAct.toConjAct k • 𝔞) := by
  have hsymm {A : Matrix m m ℝ} : (ConjAct.toConjAct k • A).IsSymm ↔ A.IsSymm :=
    TauCeti.isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup hkU
  refine .mk (fun Z hZ ↦ ?_) (fun Z hZ ↦ ?_) (fun Z hZ Z' hZ' ↦ ?_) fun Z hZ hZs hc ↦ ?_
  · obtain ⟨H, hH, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hZ
    exact hsymm.2 (h𝔞.isSymm H hH)
  · obtain ⟨H, hH, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hZ
    exact (toConjAct_smul_mem_linearLieAlgebra_iff hk).2 (h𝔞.mem_linearLieAlgebra H hH)
  · obtain ⟨H, hH, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hZ
    obtain ⟨H', hH', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hZ'
    exact TauCeti.commute_smul_smul_iff.2 (h𝔞.commute H hH H' hH')
  · obtain ⟨A, rfl⟩ := MulAction.surjective (ConjAct.toConjAct k) Z
    refine Submodule.smul_mem_pointwise_smul _ _ _ (h𝔞.mem_of_forall_commute A
      ((toConjAct_smul_mem_linearLieAlgebra_iff hk).1 hZ) (hsymm.1 hZs) fun H hH ↦ ?_)
    exact TauCeti.commute_smul_smul_iff.1 (hc _ (Submodule.smul_mem_pointwise_smul _ _ _ hH))

/-- The conjugate of a regular element by an element of the normalizer of `G` is regular in the
conjugate subspace. -/
theorem IsRegularElement.smul (hH₀ : G.IsRegularElement 𝔞 H₀)
    (hk : k ∈ normalizer (G : Set (GL m ℝ))) :
    G.IsRegularElement (ConjAct.toConjAct k • 𝔞) (ConjAct.toConjAct k • H₀) := by
  refine ⟨Submodule.smul_mem_pointwise_smul _ _ _ hH₀.mem, fun Z hZ hc H' hH' ↦ ?_⟩
  obtain ⟨H, hH, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hH'
  obtain ⟨A, rfl⟩ := MulAction.surjective (ConjAct.toConjAct k) Z
  exact TauCeti.commute_smul_smul_iff.2 (hH₀.commute_of_commute A
    ((toConjAct_smul_mem_linearLieAlgebra_iff hk).1 hZ) (TauCeti.commute_smul_smul_iff.1 hc) H hH)

/-! ### The action of `N_K(𝔞)` on `𝔞` -/

/-- **`N_K(𝔞)` permutes the restricted roots**: `H ↦ μ (k * H * kᵀ)` is a restricted root if and
only if `μ` is one. If `Z` is a root vector for `μ`, then `k⁻¹ * Z * k` is one for the other. -/
@[simp↓]
theorem comp_orthogonalNormalizerRepresentation_mem_restrictedRoots_iff
    (k : G.orthogonalNormalizer 𝔞) {μ : Dual ℝ 𝔞} :
    μ ∘ₗ G.orthogonalNormalizerRepresentation 𝔞 k ∈ G.restrictedRoots 𝔞 ↔
      μ ∈ G.restrictedRoots 𝔞 := by
  have key (k : G.orthogonalNormalizer 𝔞) {μ : Dual ℝ 𝔞} (hμ : μ ∈ G.restrictedRoots 𝔞) :
      μ ∘ₗ G.orthogonalNormalizerRepresentation 𝔞 k ∈ G.restrictedRoots 𝔞 := by
    obtain ⟨hμ0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
    have hkG := (mem_orthogonalNormalizer.1 k.property).1
    refine mem_restrictedRoots_iff_exists.2 ⟨fun h ↦ hμ0 ?_,
      (ConjAct.toConjAct (k : GL m ℝ))⁻¹ • Z, mem_restrictedRootSpace.2 ⟨?_, fun H ↦ ?_⟩,
      (smul_ne_zero_iff_ne _).2 hZ0⟩
    · refine LinearMap.ext fun H ↦ ?_
      have h1 := LinearMap.congr_fun h (G.orthogonalNormalizerRepresentation 𝔞 k⁻¹ H)
      rwa [LinearMap.comp_apply, Representation.self_inv_apply] at h1
    · rw [← ConjAct.toConjAct_inv]
      exact (toConjAct_smul_mem_linearLieAlgebra_iff (inv_mem (le_normalizer hkG))).2
        (mem_restrictedRootSpace.1 hZ).1
    · have h1 := (mem_restrictedRootSpace.1 hZ).2 (G.orthogonalNormalizerRepresentation 𝔞 k H)
      have h2 := congrArg ((ConjAct.toConjAct (k : GL m ℝ))⁻¹ • ·) h1
      rw [coe_orthogonalNormalizerRepresentation_eq_smul] at h2
      simp only [smul_sub, smul_mul', inv_smul_smul] at h2
      rw [h2, LinearMap.comp_apply, smul_comm]
  refine ⟨fun h ↦ ?_, key k⟩
  convert key k⁻¹ h using 1
  refine LinearMap.ext fun H ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.self_inv_apply]

/-- `N_K(𝔞)` permutes the regular elements of `𝔞`. -/
theorem IsRegularElement.orthogonalNormalizerRepresentation {H₀ : 𝔞}
    (hH₀ : G.IsRegularElement 𝔞 H₀) (k : G.orthogonalNormalizer 𝔞) :
    G.IsRegularElement 𝔞 (G.orthogonalNormalizerRepresentation 𝔞 k H₀) := by
  have h := hH₀.smul (le_normalizer (mem_orthogonalNormalizer.1 k.property).1)
  rwa [smul_eq_of_mem_orthogonalNormalizer k.property,
    ← coe_orthogonalNormalizerRepresentation_eq_smul] at h

/-- If the restricted roots positive at `H₀` are positive at `k * H₀ * kᵀ` for a `k ∈ N_K(𝔞)`, then
those positive at `k * H₀ * kᵀ` are positive at `H₀`, and conversely: `k` permutes the finitely many
restricted roots. -/
theorem forall_restrictedRoots_pos_orthogonalNormalizerRepresentation_iff
    (k : G.orthogonalNormalizer 𝔞) (H₀ : 𝔞) :
    (∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 < μ (G.orthogonalNormalizerRepresentation 𝔞 k H₀)) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ (G.orthogonalNormalizerRepresentation 𝔞 k H₀) →
        0 < μ H₀ := by
  have key (k : G.orthogonalNormalizer 𝔞) (H₀ : 𝔞) (h : ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ →
      0 < μ (G.orthogonalNormalizerRepresentation 𝔞 k H₀)) (μ : Dual ℝ 𝔞)
      (hμ : μ ∈ G.restrictedRoots 𝔞) (h0 : 0 < μ (G.orthogonalNormalizerRepresentation 𝔞 k H₀)) :
      0 < μ H₀ := by
    -- `ν ↦ ν ∘ k` is an injective map of the finite set of the roots positive at `H₀` to itself.
    have hinj : Function.Injective fun ν : Dual ℝ 𝔞 ↦
        ν ∘ₗ G.orthogonalNormalizerRepresentation 𝔞 k := fun ν ν' hν ↦ LinearMap.ext fun H ↦ by
      have h1 := LinearMap.congr_fun hν (G.orthogonalNormalizerRepresentation 𝔞 k⁻¹ H)
      simpa only [LinearMap.comp_apply, Representation.self_inv_apply] using h1
    have hroot {ν : Dual ℝ 𝔞} (hν : ν ∈ G.restrictedRoots 𝔞) :=
      (comp_orthogonalNormalizerRepresentation_mem_restrictedRoots_iff k).2 hν
    have hfin : {ν ∈ G.restrictedRoots 𝔞 | 0 < ν H₀}.Finite :=
      (G.finite_restrictedRoots 𝔞).subset (Set.sep_subset _ _)
    -- So it is onto. If `μ` is positive at `k * H₀ * kᵀ`, then `μ ∘ k` is positive at `H₀`.
    obtain ⟨ν, hν, hνμ⟩ := ((hfin.injOn_iff_bijOn_of_mapsTo fun ν hν ↦
      ⟨hroot hν.1, h ν hν.1 hν.2⟩).1 hinj.injOn).surjOn ⟨hroot hμ, h0⟩
    exact hinj hνμ ▸ hν.2
  refine ⟨key k H₀, fun h ↦ ?_⟩
  have h1 := key k⁻¹ (G.orthogonalNormalizerRepresentation 𝔞 k H₀)
  rw [Representation.inv_self_apply] at h1
  exact h1 h

namespace IsMaximalAbelianSymmetric

/-! ### Conjugacy -/

/-- **`𝔭` is the union of the conjugates of `𝔞` under `K⁰`**: for a closed subgroup `G` of `GL m ℝ`
and a maximal abelian subspace `𝔞` of the symmetric part of its Lie algebra, every symmetric element
of the Lie algebra is carried into `𝔞` by an element of the identity component of
`G ⊓ unitarySubgroup (GL m ℝ)`. -/
theorem exists_smul_mem (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (hG : IsClosed (G : Set (GL m ℝ)))
    {Y : Matrix m m ℝ} (hY : Y ∈ G.linearLieAlgebra) (hYs : Y.IsSymm) :
    ∃ k ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
      ConjAct.toConjAct k • Y ∈ 𝔞 := by
  obtain ⟨H, hH⟩ := h𝔞.exists_isRegularElement
  obtain ⟨k, hk, hc, -⟩ := exists_mem_commute_smul hG hY hYs
    (h𝔞.mem_linearLieAlgebra H hH.mem) (h𝔞.isSymm H hH.mem)
  obtain ⟨hkG, hkU⟩ := mem_inf.1 (ambientConnectedComponentOfOne_le _ hk)
  exact ⟨k, hk, (hH.mem_iff_commute h𝔞).2
    ⟨(toConjAct_smul_mem_linearLieAlgebra_iff (le_normalizer hkG)).2 hY,
      (TauCeti.isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup hkU).2 hYs, hc⟩⟩

/-- **Conjugacy of maximal abelian subspaces under `K⁰`**: for a closed subgroup `G` of `GL m ℝ`,
any two maximal abelian subspaces of the symmetric part of its Lie algebra are carried onto each
other by an element of the identity component of `G ⊓ unitarySubgroup (GL m ℝ)`. -/
theorem exists_smul_eq (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞')
    (hG : IsClosed (G : Set (GL m ℝ))) :
    ∃ k ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
      ConjAct.toConjAct k • 𝔞 = 𝔞' := by
  obtain ⟨H, hH⟩ := h𝔞.exists_isRegularElement
  obtain ⟨H', hH'⟩ := h𝔞'.exists_isRegularElement
  obtain ⟨k, hk, hkH⟩ := h𝔞'.exists_smul_mem hG (h𝔞.mem_linearLieAlgebra H hH.mem)
    (h𝔞.isSymm H hH.mem)
  obtain ⟨hkG, hkU⟩ := mem_inf.1 (ambientConnectedComponentOfOne_le _ hk)
  have hkN := le_normalizer hkG
  exact ⟨k, hk, (hH.smul hkN).eq_of_commute hH' (h𝔞.smul hkN hkU) h𝔞'
    (h𝔞'.commute _ hkH _ hH'.mem)⟩

/-- For a closed subgroup of `GL m ℝ`, any two maximal abelian subspaces of the symmetric part of
its Lie algebra have the same dimension. -/
theorem finrank_eq (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞')
    (hG : IsClosed (G : Set (GL m ℝ))) : finrank ℝ 𝔞 = finrank ℝ 𝔞' := by
  obtain ⟨k, -, rfl⟩ := h𝔞.exists_smul_eq h𝔞' hG
  rw [Submodule.pointwise_smul_def]
  exact (LinearEquiv.finrank_map_eq (DistribMulAction.toLinearEquiv ℝ (Matrix m m ℝ)
    (ConjAct.toConjAct k)) 𝔞).symm

/-- **Conjugacy of maximal abelian subspaces with chambers**: let `G` be a closed transpose-stable
subgroup of `GL m ℝ`, and `H₀`, `H₀'` regular elements of maximal abelian subspaces `𝔞`, `𝔞'` of the
symmetric part of its Lie algebra. Some element `k` of the identity component of
`G ⊓ unitarySubgroup (GL m ℝ)` carries `𝔞` onto `𝔞'` and `H₀` to an element on the same side as
`H₀'` of the kernel of every restricted root of `𝔞'`. -/
theorem exists_smul_eq_and_forall_restrictedRoots_apply_pos_iff
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞')
    (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) (hH₀' : G.IsRegularElement 𝔞' H₀') :
    ∃ k ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
      ConjAct.toConjAct k • 𝔞 = 𝔞' ∧ ∃ h : ConjAct.toConjAct k • H₀ ∈ 𝔞',
        ∀ μ ∈ G.restrictedRoots 𝔞', (0 < μ ⟨_, h⟩ ↔ 0 < μ ⟨H₀', hH₀'.mem⟩) := by
  obtain ⟨k, hk, hc, h2⟩ := exists_mem_commute_smul hG (h𝔞.mem_linearLieAlgebra H₀ hH₀.mem)
    (h𝔞.isSymm H₀ hH₀.mem) (h𝔞'.mem_linearLieAlgebra H₀' hH₀'.mem) (h𝔞'.isSymm H₀' hH₀'.mem)
  obtain ⟨hkG, hkU⟩ := mem_inf.1 (ambientConnectedComponentOfOne_le _ hk)
  have hreg := hH₀.smul (le_normalizer hkG)
  have heq := hreg.eq_of_commute hH₀' (h𝔞.smul (le_normalizer hkG) hkU) h𝔞' hc
  rw [heq] at hreg
  refine ⟨k, hk, heq, hreg.mem, fun μ hμ ↦ ?_⟩
  set Y : 𝔞' := ⟨_, hreg.mem⟩
  set H : 𝔞' := ⟨H₀', hH₀'.mem⟩
  have hiff := isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞'.isSymm h𝔞'.commute
    h𝔞'.mem_linearLieAlgebra
  have hY0 : μ Y ≠ 0 := (hiff Y).1 hreg μ hμ
  have hH0 : μ H ≠ 0 := (hiff H).1 hH₀' μ hμ
  -- The second order condition for `Z = X - Xᵀ`, with `X` a root vector of `μ`.
  obtain ⟨hμ0, X, hX, hX0⟩ := mem_restrictedRoots_iff_exists.1 hμ
  have hS := add_transpose_ne_zero_of_mem_restrictedRootSpace h𝔞'.isSymm hμ0 hX hX0
  have hbr (A : 𝔞') : (X - Xᵀ) * (A : Matrix m m ℝ) - A * (X - Xᵀ) = -(μ A • (X + Xᵀ)) := by
    rw [← commutator_sub_transpose_eq_smul_add_transpose h𝔞'.isSymm hX A, neg_sub]
  have hXT := (transpose_mem_restrictedRootSpace_neg_iff hstar h𝔞'.isSymm).2 hX
  have hZ : X - Xᵀ ∈ G.linearLieAlgebra := by
    simpa [sub_eq_add_neg] using add_mem_linearLieAlgebra (mem_restrictedRootSpace.1 hX).1
      (neg_mem_linearLieAlgebra (mem_restrictedRootSpace.1 hXT).1)
  have h3 := h2 _ hZ (by rw [transpose_sub, transpose_transpose, neg_sub])
  rw [hbr Y, hbr H, neg_mul_neg, smul_mul_smul_comm, trace_smul, smul_eq_mul] at h3
  have hpos : 0 < ((X + Xᵀ) * (X + Xᵀ)).trace :=
    IsSymm.trace_mul_self_pos (isSymm_add_transpose_self X) hS
  have h4 : 0 < μ Y * μ H :=
    (nonneg_of_mul_nonneg_left h3 hpos).lt_of_ne (mul_ne_zero hY0 hH0).symm
  exact pos_iff_pos_of_mul_pos h4

/-! ### The normalizer of `𝔞` meets every component -/

/-- **`K = N_K(𝔞) * K⁰`**: for closed `G`, every orthogonal element of `G` is the product of an
element of the normalizer of `𝔞` and one of the identity component of the orthogonal part. -/
theorem exists_orthogonalNormalizer_mul_eq_of_mem_inf (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (hG : IsClosed (G : Set (GL m ℝ))) (hk : k ∈ G ⊓ unitarySubgroup (GL m ℝ)) :
    ∃ n ∈ G.orthogonalNormalizer 𝔞,
      ∃ k₁ ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne, n * k₁ = k := by
  -- `k⁻¹` carries `𝔞` to a maximal abelian subspace, which some `k₁ ∈ K⁰` carries back.
  obtain ⟨k₁, hk₁, h⟩ := h𝔞.exists_smul_eq
    (h𝔞.smul (inv_mem (le_normalizer (mem_inf.1 hk).1)) (inv_mem (mem_inf.1 hk).2)) hG
  have hk₁K := ambientConnectedComponentOfOne_le _ hk₁
  have hnK := mem_inf.1 (mul_mem hk hk₁K)
  refine ⟨k * k₁, mem_orthogonalNormalizer.2 ⟨hnK.1, hnK.2, fun H hH ↦ ?_⟩, k₁⁻¹, inv_mem hk₁,
    mul_inv_cancel_right k k₁⟩
  rw [← TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup hnK.2,
    ConjAct.toConjAct_mul, mul_smul]
  have h1 := Submodule.smul_mem_pointwise_smul _ (ConjAct.toConjAct k₁) _ hH
  rw [h] at h1
  have h2 := Submodule.smul_mem_pointwise_smul _ (ConjAct.toConjAct k) _ h1
  rwa [ConjAct.toConjAct_inv, smul_inv_smul] at h2

/-- **`G = N_K(𝔞) * G⁰`**: let `G` be a closed transpose-stable subgroup of `GL m ℝ` that contains
`exp (t x)` for every real `t` whenever it contains `exp x` with `x` symmetric. Then the normalizer
of `𝔞` in the orthogonal part meets every connected component of `G`. -/
theorem exists_orthogonalNormalizer_mul_eq (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) {g : GL m ℝ} (hg : g ∈ G) :
    ∃ n ∈ G.orthogonalNormalizer 𝔞, ∃ g₁ ∈ G.ambientConnectedComponentOfOne, n * g₁ = g := by
  -- `g = k * exp X` with `k ∈ K` and `X ∈ 𝔭`, and `exp X ∈ G⁰`.
  obtain ⟨⟨k, X⟩, ⟨hk, hX, -, rfl⟩, -⟩ := existsUnique_mul_expUnit_of_star_mem hstar hexp hg
  obtain ⟨n, hn, k₁, hk₁, hnk⟩ := h𝔞.exists_orthogonalNormalizer_mul_eq_of_mem_inf hG hk
  have hle : (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne ≤
      G.ambientConnectedComponentOfOne :=
    le_ambientConnectedComponentOfOne ((ambientConnectedComponentOfOne_le _).trans inf_le_left)
  exact ⟨n, hn, k₁ * TauCeti.expUnit X,
    mul_mem (hle hk₁) (expUnit_mem_ambientConnectedComponentOfOne hX), by rw [← mul_assoc, hnk]⟩

end IsMaximalAbelianSymmetric

end Subgroup
