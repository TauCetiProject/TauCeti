/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MinimalParabolic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.WeylGroup
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Bruhat
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Chamber
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The component condition for a self-adjoint linear group

Let `G` be a subgroup of `GL m ℝ`, `𝔞` a maximal abelian subspace of the symmetric part of its Lie
algebra, and `M = Z_K(𝔞)` the centralizer of `𝔞` in `K = G ⊓ unitarySubgroup (GL m ℝ)`. The
**component condition** says that `M` meets every connected component of `G`
(`Subgroup.LinearComponentCondition`). It does not depend on `𝔞`, and it holds if `G` is connected
or consists of orthogonal matrices.

For a closed transpose-stable `G` that contains `exp (t x)` for every real `t` whenever it contains
`exp x` with `x` symmetric, the normalizer `N_K(𝔞)` meets every component, and its elements in the
identity component act on `𝔞` by the Weyl group `W(Σ)` of the restricted roots. So the condition
says that all of `N_K(𝔞)` acts by `W(Σ)`. As `W(Σ)` acts simply transitively on the chambers, this
holds if and only if the elements of `N_K(𝔞)` preserving a chamber centralize `𝔞`. For a regular
element `H₀` of `𝔞` with `N = G.dynamicUnipotent H₀` and `P = G.minimalParabolic 𝔞 H₀ = M A N`, this
is the statement that every `k ∈ N_K(𝔞)` with `k N k⁻¹ ⊆ N` commutes with `𝔞`, or that every `g ∈ G`
with `g P g⁻¹ ⊆ P` lies in `P`.

Under the condition the dynamic parabolic subgroup of `H₀` is `P`. In general it is larger: it
contains the elements of `N_K(𝔞)` commuting with `H₀`.

## Main definitions

* `Subgroup.LinearComponentCondition`: every element of `G` lies in the connected component, in `G`,
  of an element of `M`.

## Main results

* `Subgroup.linearComponentCondition_iff_forall_exists_inv_mul_mem`: the condition in terms of the
  identity component: every `g ∈ G` is `k * g₁` with `k ∈ M` and `g₁ ∈ G⁰`.
* `Subgroup.IsMaximalAbelianSymmetric.linearComponentCondition_congr`: the condition does not depend
  on `𝔞`.
* `Subgroup.IsMaximalAbelianSymmetric.linearComponentCondition_iff_range_eq`: the condition holds if
  and only if `N_K(𝔞)` acts on `𝔞` by `W(Σ)`.
* `Subgroup.IsMaximalAbelianSymmetric.linearComponentCondition_iff`: the condition holds if and only
  if every `k ∈ N_K(𝔞)` with `k N k⁻¹ ⊆ N` commutes with `𝔞`.
* `Subgroup.IsMaximalAbelianSymmetric.linearComponentCondition_iff_smul_minimalParabolic_le`: the
  condition holds if and only if every `g ∈ G` with `g P g⁻¹ ⊆ P` lies in `P`.
* `Subgroup.IsMaximalAbelianSymmetric.dynamicParabolic_eq_minimalParabolic`: under the condition the
  dynamic parabolic subgroup of a regular element is `P`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §§2, 7.
-/

public section

open Matrix Matrix.GeneralLinearGroup Module

open scoped Matrix.Norms.L2Operator Pointwise

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The component condition** for a subgroup `G` of `GL m ℝ` and a subspace `𝔞` of the matrices:
every element of `G` lies in the connected component, in `G`, of an element of
`M = G.orthogonalCentralizer 𝔞`, the orthogonal elements of `G` commuting with `𝔞`. It is meant for
`𝔞` maximal abelian in the symmetric part of the Lie algebra of `G`
(`Subgroup.IsMaximalAbelianSymmetric`). -/
def LinearComponentCondition (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) : Prop :=
  ∀ g ∈ G, ∃ k ∈ G.orthogonalCentralizer 𝔞, g ∈ connectedComponentIn (G : Set (GL m ℝ)) k

variable {G : Subgroup (GL m ℝ)} {𝔞 𝔞' : Submodule ℝ (Matrix m m ℝ)}

theorem linearComponentCondition_def : G.LinearComponentCondition 𝔞 ↔
    ∀ g ∈ G, ∃ k ∈ G.orthogonalCentralizer 𝔞, g ∈ connectedComponentIn (G : Set (GL m ℝ)) k :=
  Iff.rfl

/-- The component condition says that every `g ∈ G` is the product of an element of
`G.orthogonalCentralizer 𝔞` and one of the identity component of `G`. -/
theorem linearComponentCondition_iff_forall_exists_inv_mul_mem :
    G.LinearComponentCondition 𝔞 ↔ ∀ g ∈ G, ∃ k ∈ G.orthogonalCentralizer 𝔞,
      k⁻¹ * g ∈ G.ambientConnectedComponentOfOne :=
  forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun hk ↦
    mem_connectedComponentIn_iff (mem_orthogonalCentralizer.1 hk).1

/-- A connected group satisfies the component condition. -/
theorem linearComponentCondition_of_connectedSpace [ConnectedSpace G]
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) : G.LinearComponentCondition 𝔞 :=
  linearComponentCondition_iff_forall_exists_inv_mul_mem.2 fun g hg ↦
    ⟨1, one_mem _, by simpa using le_ambientConnectedComponentOfOne le_rfl hg⟩

/-- **The component condition does not depend on `𝔞`** (one direction). -/
private theorem LinearComponentCondition.congr_aux (h : G.LinearComponentCondition 𝔞)
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞')
    (hG : IsClosed (G : Set (GL m ℝ))) : G.LinearComponentCondition 𝔞' := by
  rw [linearComponentCondition_iff_forall_exists_inv_mul_mem] at h ⊢
  intro g hg
  obtain ⟨a, ha, hag⟩ := h g hg
  -- Some `k ∈ K⁰` carries `𝔞` onto `𝔞'`, and `k * a * k⁻¹` lies in the component of `a`.
  obtain ⟨k, hk, rfl⟩ := h𝔞.exists_smul_eq h𝔞' hG
  obtain ⟨hkG, hkU⟩ := mem_inf.1 (ambientConnectedComponentOfOne_le _ hk)
  have hk₀ : k ∈ G.ambientConnectedComponentOfOne :=
    le_ambientConnectedComponentOfOne ((ambientConnectedComponentOfOne_le _).trans inf_le_left) hk
  have haG := (mem_orthogonalCentralizer.1 ha).1
  refine ⟨k * a * k⁻¹, ?_, ?_⟩
  · have h1 := orthogonalCentralizer_smul (s := (𝔞 : Set (Matrix m m ℝ))) (le_normalizer hkG) hkU
    rw [Submodule.coe_pointwise_smul, h1, mem_conjAct_smul_iff]
    simpa [mul_assoc] using ha
  · have h1 := (mem_normalizer_iff.1 (le_normalizer_ambientConnectedComponentOfOne G
      (inv_mem haG)) _).1 (inv_mem hk₀)
    have h2 := mul_mem (mul_mem hk₀ h1) hag
    convert h2 using 1
    group

namespace IsMaximalAbelianSymmetric

/-- **The component condition does not depend on the maximal abelian subspace**, for closed `G`. -/
theorem linearComponentCondition_congr (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞') (hG : IsClosed (G : Set (GL m ℝ))) :
    G.LinearComponentCondition 𝔞 ↔ G.LinearComponentCondition 𝔞' :=
  ⟨fun h ↦ h.congr_aux h𝔞 h𝔞' hG, fun h ↦ h.congr_aux h𝔞' h𝔞 hG⟩

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-- A group of orthogonal matrices satisfies the component condition: the symmetric part of its Lie
algebra is `0`, and so `M` is the whole group. -/
theorem linearComponentCondition_of_le_unitarySubgroup (hU : G ≤ unitarySubgroup (GL m ℝ)) :
    G.LinearComponentCondition 𝔞 := by
  intro g hg
  refine ⟨g, mem_orthogonalCentralizer.2 ⟨hg, hU hg, fun H hH ↦ ?_⟩, mem_connectedComponentIn hg⟩
  have h1 := h𝔞.mem_linearLieAlgebra H hH
  rw [← inf_eq_left.2 hU, mem_linearLieAlgebra_inf_unitarySubgroup_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, (h𝔞.isSymm H hH).eq] at h1
  have h2 : H = 0 := by simpa [← two_smul ℝ H] using eq_neg_iff_add_eq_zero.1 h1.2
  rw [h2]
  exact Commute.zero_right _

/-! ### The stabilizer of a chamber -/

/-- For regular `x` and `y`, if the restricted roots positive at `x` are positive at `y`, then those
positive at `y` are positive at `x`. -/
private theorem forall_pos_symm (hstar : ∀ g ∈ G, star g ∈ G) {x y : 𝔞}
    (hx : G.IsRegularElement 𝔞 x) (h : ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ x → 0 < μ y) :
    ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ y → 0 < μ x := by
  intro μ hμ hy
  have hne := (isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra x).1 hx μ hμ
  by_contra hx0
  have h1 := h (-μ) ((neg_mem_restrictedRoots_iff hstar h𝔞.isSymm).2 hμ)
    (by simpa using lt_of_le_of_ne (not_lt.1 hx0) hne)
  rw [LinearMap.neg_apply, neg_pos] at h1
  exact h1.not_gt hy

/-- **The stabilizer of `N`**: for regular `H₀` and `k ∈ N_K(𝔞)`, `k * N * k⁻¹ ⊆ N` for
`N = G.dynamicUnipotent H₀` if and only if the restricted roots positive at `H₀` are positive at
`k * H₀ * kᵀ`. -/
theorem smul_dynamicUnipotent_le_iff (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G) {H₀ : 𝔞} (hH₀ : G.IsRegularElement 𝔞 H₀)
    (k : G.orthogonalNormalizer 𝔞) :
    ConjAct.toConjAct (k : GL m ℝ) • G.dynamicUnipotent (H₀ : Matrix m m ℝ) ≤
        G.dynamicUnipotent (H₀ : Matrix m m ℝ) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ →
        0 < μ (G.orthogonalNormalizerRepresentation 𝔞 k H₀) := by
  rw [← dynamicUnipotent_smul (le_normalizer (mem_orthogonalNormalizer.1 k.property).1),
    ← coe_orthogonalNormalizerRepresentation_eq_smul, dynamicUnipotent_le_iff h𝔞.isSymm h𝔞.commute
      h𝔞.mem_linearLieAlgebra hG]
  exact ⟨h𝔞.forall_pos_symm hstar (hH₀.orthogonalNormalizerRepresentation k),
    h𝔞.forall_pos_symm hstar hH₀⟩

/-- **The stabilizer of `P` in `N_K(𝔞)`**: for regular `H₀` and `k ∈ N_K(𝔞)`, `k * P * k⁻¹ ⊆ P` for
the minimal parabolic subgroup `P` of `(𝔞, H₀)` if and only if `k * N * k⁻¹ ⊆ N` for its unipotent
part `N = G.dynamicUnipotent H₀`. -/
theorem smul_minimalParabolic_le_iff (hG : IsClosed (G : Set (GL m ℝ)))
    {H₀ : Matrix m m ℝ} (hH₀ : H₀ ∈ 𝔞) {k : GL m ℝ} (hk : k ∈ G.orthogonalNormalizer 𝔞) :
    ConjAct.toConjAct k • G.minimalParabolic 𝔞 H₀ ≤ G.minimalParabolic 𝔞 H₀ ↔
      ConjAct.toConjAct k • G.dynamicUnipotent H₀ ≤ G.dynamicUnipotent H₀ := by
  obtain ⟨hkG, hkU, -⟩ := mem_orthogonalNormalizer.1 hk
  lift H₀ to 𝔞 using hH₀
  rw [← dynamicUnipotent_smul (le_normalizer hkG), ← minimalParabolic_smul (le_normalizer hkG) hkU,
    smul_eq_of_mem_orthogonalNormalizer hk,
    ← coe_orthogonalNormalizerRepresentation_eq_smul ⟨k, hk⟩, h𝔞.minimalParabolic_le_iff hG,
    dynamicUnipotent_le_iff h𝔞.isSymm h𝔞.commute h𝔞.mem_linearLieAlgebra hG]

/-! ### Characterizations of the component condition -/

/-- **The component condition says that `N_K(𝔞)` acts by the Weyl group of the restricted roots**:
let `G` be a closed transpose-stable subgroup of `GL m ℝ` that contains `exp (t x)` for every real
`t` whenever it contains `exp x` with `x` symmetric. The condition holds if and only if the image of
`N_K(𝔞)` in the automorphisms of `𝔞` is `W(Σ)`. -/
theorem linearComponentCondition_iff_range_eq (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) :
    G.LinearComponentCondition 𝔞 ↔
      (G.orthogonalNormalizerToLinearEquiv 𝔞).range = G.restrictedWeylGroup 𝔞 := by
  set φ := G.orthogonalNormalizerToLinearEquiv 𝔞
  have hW : G.restrictedWeylGroup 𝔞 ≤ φ.range := fun w hw ↦ by
    obtain ⟨k, -, rfl⟩ := (h𝔞.mem_restrictedWeylGroup_iff_exists hstar).1 hw
    exact ⟨k, rfl⟩
  have hker {k : G.orthogonalNormalizer 𝔞} :
      φ k = 1 ↔ (k : GL m ℝ) ∈ G.orthogonalCentralizer 𝔞 := by
    rw [← MonoidHom.mem_ker, ker_orthogonalNormalizerToLinearEquiv, mem_subgroupOf]
  rw [linearComponentCondition_iff_forall_exists_inv_mul_mem]
  refine ⟨fun h ↦ hW.antisymm' ?_, fun h g hg ↦ ?_⟩
  · -- `k = a * k₁` with `a ∈ M` and `k₁ ∈ G⁰ ∩ K = K⁰`, and `k₁` acts as `k`.
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, ha, hak⟩ := h k (mem_orthogonalNormalizer.1 k.property).1
    set a' : G.orthogonalNormalizer 𝔞 := ⟨a, orthogonalCentralizer_le_orthogonalNormalizer G 𝔞 ha⟩
    have h1 := h𝔞.orthogonalNormalizerToLinearEquiv_mem_restrictedWeylGroup hstar (k := a'⁻¹ * k)
      (by
      rw [← ambientConnectedComponentOfOne_inf_unitarySubgroup hstar hexp]
      exact mem_inf.2 ⟨hak, (mem_orthogonalNormalizer.1 (a'⁻¹ * k).property).2.1⟩)
    rwa [map_mul, map_inv, hker.2 ha, inv_one, one_mul] at h1
  · -- `g = n * g₁` with `n ∈ N_K(𝔞)` and `g₁ ∈ G⁰`, and `n` acts as an element of `K⁰`.
    obtain ⟨n, hn, g₁, hg₁, rfl⟩ := h𝔞.exists_orthogonalNormalizer_mul_eq hG hstar hexp hg
    obtain ⟨k, hk, hkn⟩ := (h𝔞.mem_restrictedWeylGroup_iff_exists hstar).1
      (h.le ⟨⟨n, hn⟩, rfl⟩)
    refine ⟨n * (k : GL m ℝ)⁻¹, ?_, ?_⟩
    · have h1 : φ (⟨n, hn⟩ * k⁻¹) = 1 := by rw [map_mul, map_inv, ← hkn, mul_inv_cancel]
      exact hker.1 h1
    · have hk' := le_ambientConnectedComponentOfOne
        ((ambientConnectedComponentOfOne_le _).trans inf_le_left) hk
      convert mul_mem hk' hg₁ using 1
      group

/-- **The component condition says that the stabilizer of `N` in `N_K(𝔞)` is `M`**: let `G` be a
closed transpose-stable subgroup of `GL m ℝ` that contains `exp (t x)` for every real `t` whenever
it contains `exp x` with `x` symmetric, and let `H₀ ∈ 𝔞` be regular. The condition holds if and only
if every `k ∈ N_K(𝔞)` with `k * N * k⁻¹ ⊆ N` commutes with `𝔞`, for `N = G.dynamicUnipotent H₀`. -/
theorem linearComponentCondition_iff (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    {H₀ : Matrix m m ℝ} (hH₀ : G.IsRegularElement 𝔞 H₀) :
    G.LinearComponentCondition 𝔞 ↔ ∀ k ∈ G.orthogonalNormalizer 𝔞,
      ConjAct.toConjAct k • G.dynamicUnipotent H₀ ≤ G.dynamicUnipotent H₀ →
        ∀ H ∈ 𝔞, Commute (k : Matrix m m ℝ) H := by
  lift H₀ to 𝔞 using hH₀.mem
  set φ := G.orthogonalNormalizerToLinearEquiv 𝔞
  have hker {k : G.orthogonalNormalizer 𝔞} :
      φ k = 1 ↔ ∀ H ∈ 𝔞, Commute ((k : GL m ℝ) : Matrix m m ℝ) H := by
    rw [← MonoidHom.mem_ker, ker_orthogonalNormalizerToLinearEquiv, mem_subgroupOf,
      mem_orthogonalCentralizer]
    have h := mem_orthogonalNormalizer.1 k.property
    exact ⟨fun h1 ↦ h1.2.2, fun h1 ↦ ⟨h.1, h.2.1, h1⟩⟩
  rw [h𝔞.linearComponentCondition_iff_range_eq hG hstar hexp]
  refine ⟨fun h k hk hkN ↦ ?_, fun h ↦ le_antisymm ?_ fun w hw ↦ ?_⟩
  · -- `k` acts by an element of `W(Σ)` preserving a chamber, so trivially.
    refine (hker (k := ⟨k, hk⟩)).1 (h𝔞.eq_one_of_forall_pos hstar hH₀ (h.le ⟨_, rfl⟩) ?_)
    simpa only [φ, orthogonalNormalizerToLinearEquiv_apply] using
      (h𝔞.smul_dynamicUnipotent_le_iff hG hstar hH₀ ⟨k, hk⟩).1 hkN
  · -- Correct `k` by an element of `W(Σ)` to preserve the chamber of `H₀`.
    rintro _ ⟨k, rfl⟩
    obtain ⟨w, hw, hwk⟩ := h𝔞.exists_mem_restrictedWeylGroup_forall_pos_iff
      (fun _ ↦ transpose_mem_linearLieAlgebra_l2_opNorm hstar)
      (hH₀.orthogonalNormalizerRepresentation k) hH₀
    obtain ⟨k₁, -, hk₁⟩ := (h𝔞.mem_restrictedWeylGroup_iff_exists hstar).1 hw
    have h1 : φ (k₁ * k) = 1 := hker.2 <| h _ (k₁ * k).property <|
      (h𝔞.smul_dynamicUnipotent_le_iff hG hstar hH₀ _).2 fun μ hμ h0 ↦ by
        rw [← orthogonalNormalizerToLinearEquiv_apply, map_mul, hk₁]
        have h2 := (hwk μ hμ).2 h0
        rwa [← orthogonalNormalizerToLinearEquiv_apply] at h2
    rw [map_mul, hk₁] at h1
    rw [eq_inv_of_mul_eq_one_right h1]
    exact inv_mem hw
  · obtain ⟨k, -, rfl⟩ := (h𝔞.mem_restrictedWeylGroup_iff_exists hstar).1 hw
    exact ⟨k, rfl⟩

/-- **The component condition says that `P` is its own normalizer in a strong sense**: let `G` be a
closed transpose-stable subgroup of `GL m ℝ` that contains `exp (t x)` for every real `t` whenever
it contains `exp x` with `x` symmetric, and let `P` be the minimal parabolic subgroup of a regular
element `H₀ ∈ 𝔞`. The condition holds if and only if every `g ∈ G` with `g * P * g⁻¹ ⊆ P` lies in
`P`. -/
theorem linearComponentCondition_iff_smul_minimalParabolic_le (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    {H₀ : Matrix m m ℝ} (hH₀ : G.IsRegularElement 𝔞 H₀) :
    G.LinearComponentCondition 𝔞 ↔ ∀ g ∈ G,
      ConjAct.toConjAct g • G.minimalParabolic 𝔞 H₀ ≤ G.minimalParabolic 𝔞 H₀ →
        g ∈ G.minimalParabolic 𝔞 H₀ := by
  set P := G.minimalParabolic 𝔞 H₀
  rw [h𝔞.linearComponentCondition_iff hG hstar hexp hH₀]
  refine ⟨fun h g hg hgP ↦ ?_, fun h k hk hkN H hH ↦ ?_⟩
  · -- `g = u * k * p` with `u, p ∈ P` and `k ∈ N_K(𝔞)`, so `k` satisfies the same condition.
    obtain ⟨k, hk, u, hu, p, hp, -, rfl⟩ :=
      h𝔞.exists_dynamicUnipotent_mul_mul_eq hG hstar hexp hH₀ hg
    have huP : u ∈ P := dynamicUnipotent_le_minimalParabolic G 𝔞 H₀ hu
    have hkP : ConjAct.toConjAct k • P ≤ P := by
      intro x hx
      rw [mem_conjAct_smul_iff] at hx
      have h1 := hgP (x := u * k * p * (p⁻¹ * (k⁻¹ * x * k) * p) * (u * k * p)⁻¹) (by
        rw [mem_conjAct_smul_iff]
        convert mul_mem (mul_mem (inv_mem hp) hx) hp using 1
        group)
      convert mul_mem (mul_mem (inv_mem huP) h1) huP using 1
      group
    have hkM : k ∈ G.orthogonalCentralizer 𝔞 :=
      have h1 := mem_orthogonalNormalizer.1 hk
      mem_orthogonalCentralizer.2 ⟨h1.1, h1.2.1,
        h k hk ((h𝔞.smul_minimalParabolic_le_iff hG hH₀.mem hk).1 hkP)⟩
    exact mul_mem (mul_mem huP (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hkM)) hp
  · obtain ⟨hkG, hkU, -⟩ := mem_orthogonalNormalizer.1 hk
    have h1 := h k hkG ((h𝔞.smul_minimalParabolic_le_iff hG hH₀.mem hk).2 hkN)
    have h2 := (h𝔞.unitarySubgroup_inf_minimalParabolic hH₀.mem).le (mem_inf.2 ⟨hkU, h1⟩)
    exact (mem_orthogonalCentralizer.1 h2).2.2 H hH

/-- **Under the component condition the dynamic parabolic subgroup of a regular element is the
minimal parabolic subgroup**: let `G` be a closed transpose-stable subgroup of `GL m ℝ` that
contains `exp (t x)` for every real `t` whenever it contains `exp x` with `x` symmetric, and let
`H₀ ∈ 𝔞` be regular. -/
theorem dynamicParabolic_eq_minimalParabolic (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hcomp : G.LinearComponentCondition 𝔞) {H₀ : Matrix m m ℝ} (hH₀ : G.IsRegularElement 𝔞 H₀) :
    G.dynamicParabolic H₀ = G.minimalParabolic 𝔞 H₀ := by
  refine le_antisymm (fun g hg ↦ ?_) (h𝔞.minimalParabolic_le_dynamicParabolic hH₀.mem)
  obtain ⟨k, hk, hkH, hgk⟩ :=
    (h𝔞.mem_dynamicParabolic_iff_exists_mem_doubleCoset hG hstar hexp hH₀).1 hg
  obtain ⟨hkG, hkU, -⟩ := mem_orthogonalNormalizer.1 hk
  -- `k` commutes with `H₀`, so it normalizes `N`.
  have h1 := (h𝔞.linearComponentCondition_iff hG hstar hexp hH₀).1 hcomp k hk (by
    rw [← dynamicUnipotent_smul (le_normalizer hkG),
      TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup hkU,
      (TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hkU H₀).2 hkH])
  have hkP := orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀
    (mem_orthogonalCentralizer.2 ⟨hkG, hkU, h1⟩)
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hgk
  exact mul_mem (mul_mem hx hkP) hy

end IsMaximalAbelianSymmetric

end Subgroup
