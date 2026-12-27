/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.Adjoint.Normalizer
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.Geometry.Lie.Adjoint.CartanInvolution
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.Geometry.Lie.RealReductive.TraceForm

/-!
# Conjugacy of maximal abelian subspaces of `𝔭` in a real reductive group

Let `θ` be a Cartan involution of a real Lie group `G` (`TauCeti.Lie.CartanInvolution`), `K` its
fixed subgroup and `K⁰` the identity component of `K`, and let `𝔞` be a maximal abelian subspace of
the `-1`-eigenspace `𝔭` of `dθ`. Neither `G` nor `K` is assumed connected, and the Lie algebra `𝔤`
of `G` may have a centre. This file proves:

* `𝔭` is the union of the subspaces `Ad k 𝔞` for `k ∈ K⁰`;
* any two maximal abelian subspaces of `𝔭` are conjugate under `K⁰`;
* the normalizer `N_K(𝔞)` meets every connected component of `K` and of `G`: `K = N_K(𝔞) K⁰` and
  `G = N_K(𝔞) G⁰`.

The remaining elementary fact of this circle, that `𝔞` contains the split central part `𝔷 ∩ 𝔭`,
is `LieEquiv.IsMaximalAbelianInP.cartanP_inf_center_le`; it holds for every automorphism of a Lie
algebra.

These are statements about the involution. A reductive Cartan datum
(`TauCeti.Lie.ReductiveCartanDatum`) enters only through the proof, by its invariant form `B`: for
`Y, H ∈ 𝔭`, let `k ∈ K⁰` maximize `B (Ad k Y, H)` on the compact group `K⁰`. The derivative along
`t ↦ exp (t Z) k`, for `Z ∈ 𝔨`, is `B (⁅Z, Ad k Y⁆, H) = B (Z, ⁅Ad k Y, H⁆)`. It vanishes for
`Z = ⁅Ad k Y, H⁆ ∈ 𝔨`, on which `B` is negative definite, so `Ad k Y` commutes with `H`. For `H`
regular in `𝔞` this puts `Ad k Y` in `𝔞`.

Regularity of `H` is needed: in `GL₂(ℝ)` every `k` maximizes `tr (k Y k⁻¹ 1) = tr Y`. So is
maximality of `𝔞`: the line through a trace-zero symmetric matrix is abelian, but misses the
identity.

The corresponding results for matrix groups are in
`TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy`, and those for the group of inner
automorphisms of a semisimple Lie algebra that commute with a Cartan involution are in
`TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Conjugacy`.

## Main results

* `TauCeti.Lie.CartanInvolution.lieExp_mem_ambientConnectedComponentOfOne`: `exp X ∈ K⁰` for
  `X ∈ 𝔨`.
* `TauCeti.Lie.CartanInvolution.isMaximalAbelianInP_map_Ad`: `Ad k 𝔞` is maximal abelian in `𝔭`
  for `k ∈ K`.
* `TauCeti.Lie.CartanInvolution.exists_Ad_lie_eq_zero`: for `Y, H ∈ 𝔭`, some `k ∈ K⁰` makes
  `Ad k Y` commute with `H`.
* `TauCeti.Lie.CartanInvolution.exists_Ad_mem` and
  `TauCeti.Lie.CartanInvolution.biUnion_image_Ad_eq_cartanP`: `𝔭 = ⋃ Ad k 𝔞` over `k ∈ K⁰`.
* `TauCeti.Lie.CartanInvolution.exists_map_Ad_eq`: conjugacy of maximal abelian subspaces under
  `K⁰`.
* `TauCeti.Lie.CartanInvolution.exists_adjointNormalizer_mul_eq_of_mem_fixedSubgroup` and
  `TauCeti.Lie.CartanInvolution.exists_adjointNormalizer_mul_eq`: `K = N_K(𝔞) K⁰` and
  `G = N_K(𝔞) G⁰`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 5.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace CartanInvolution

variable (D : CartanInvolution I G)

/-- For `X ∈ 𝔨`, `exp X` is fixed by the Cartan involution. -/
theorem lieExp_mem_fixedSubgroup [T2Space G] {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) : lieExp X ∈ D.fixedSubgroup := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom] at hX
  rw [mem_fixedSubgroup, θ_lieExp, hX]

/-! ### Transport by the fixed subgroup -/

section Transport

variable {D} {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}

/-- `Ad k`, for `k` fixed by the Cartan involution, commutes with its differential. -/
theorem conj_Ad_differential {k : G} (hk : k ∈ D.fixedSubgroup) :
    (Ad (I := I) k).conj D.differential = D.differential := by
  refine LieEquiv.ext fun X ↦ ?_
  have h := D.θ.lieEquiv_Ad (I := I) (I' := I) k ((Ad (I := I) k).symm X)
  rw [D.mem_fixedSubgroup.1 hk, LieEquiv.apply_symm_apply] at h
  rw [LieEquiv.conj_apply, ← h]

/-- **`Ad k 𝔞` is a maximal abelian subspace of `𝔭`** when `𝔞` is one and `k` is fixed by the Cartan
involution. -/
theorem isMaximalAbelianInP_map_Ad (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) {k : G}
    (hk : k ∈ D.fixedSubgroup) :
    D.differential.IsMaximalAbelianInP
      (𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap) := by
  simpa only [conj_Ad_differential hk] using h𝔞.map (Ad (I := I) k)

end Transport

/-! ### The identity component of `K` -/

variable [IsTopologicalGroup G]

/-- For `X ∈ 𝔨`, `exp X` lies in the identity component `K⁰` of the fixed subgroup `K` of the Cartan
involution. -/
theorem lieExp_mem_ambientConnectedComponentOfOne [T2Space G] {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) :
    lieExp X ∈ D.fixedSubgroup.ambientConnectedComponentOfOne := by
  simpa only [one_smul] using Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
    (continuous_lieExp_smul X) (fun t : ℝ ↦ D.lieExp_mem_fixedSubgroup (SMulMemClass.smul_mem t hX))
    (x₀ := 0) (by simp) 1

omit [FiniteDimensional ℝ E] in
/-- The identity component of the fixed subgroup of a Cartan involution is compact. -/
theorem isCompact_ambientConnectedComponentOfOne_fixedSubgroup :
    IsCompact (D.fixedSubgroup.ambientConnectedComponentOfOne : Set G) :=
  D.isCompact_fixedSubgroup.of_isClosed_subset
    (Subgroup.isClosed_ambientConnectedComponentOfOne D.isClosed_fixedSubgroup)
    (Subgroup.ambientConnectedComponentOfOne_le _)

/-! ### The maximizer -/

/-- **Moving an element of `𝔭` to commute with another**, for a reductive Cartan datum: the element
`k` maximizes `B (Ad k Y, H)` on `K⁰`. The statement does not involve the form, see
`TauCeti.Lie.CartanInvolution.exists_Ad_lie_eq_zero`. -/
private theorem exists_Ad_lie_eq_zero_aux (D : ReductiveCartanDatum I G)
    {Y H : LeftInvariantDerivation I G} (hY : Y ∈ D.differential.cartanP)
    (hH : H ∈ D.differential.cartanP) :
    ∃ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne, ⁅Ad (I := I) k Y, H⁆ = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let φ := LinearMap.toContinuousLinearMap (D.form.flip H)
  have hφ (X : LeftInvariantDerivation I G) : φ X = D.form X H := by simp [φ]
  have hcont : Continuous fun g : G ↦ φ (Ad (I := I) g Y) :=
    φ.continuous.comp ((contMDiff_Ad_apply (I := I) (G := G)).continuous.comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨k, hk, hmax⟩ := D.isCompact_ambientConnectedComponentOfOne_fixedSubgroup.exists_isMaxOn
    ⟨1, one_mem _⟩ hcont.continuousOn
  have hkY : Ad (I := I) k Y ∈ D.differential.cartanP :=
    ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv
      (D.mem_fixedSubgroup.1 (Subgroup.ambientConnectedComponentOfOne_le _ hk)) hY
  refine ⟨k, hk, ?_⟩
  -- Along `exp (s Z) k`, for `Z = ⁅Ad k Y, H⁆ ∈ 𝔨`, the value at `s = 0` is maximal.
  set Z := ⁅Ad (I := I) k Y, H⁆
  have hZ : Z ∈ D.differential.toLieHom.fixedSubalgebra :=
    LieEquiv.lie_mem_fixedSubalgebra_of_mem_cartanP hkY hH
  have hloc : IsLocalMax (fun s : ℝ ↦ φ (Ad (I := I) (lieExp (s • Z)) (Ad (I := I) k Y))) 0 := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    simpa using hmax (mul_mem (D.lieExp_mem_ambientConnectedComponentOfOne
      (SMulMemClass.smul_mem s hZ)) hk)
  -- So `0 = B (⁅Z, Ad k Y⁆, H) = B (Z, Z)`, and `B` is negative definite on `𝔨`.
  have h0 := hloc.hasDerivAt_eq_zero (φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) Z (Ad (I := I) k Y)))
  rw [hφ, ← lie_skew, map_neg, LinearMap.neg_apply, D.lieInvariant_form, neg_neg] at h0
  by_contra hne
  exact (D.form_apply_self_neg_of_mem_fixedSubalgebra hZ hne).ne h0

/-- **Moving an element of `𝔭` to commute with another.** For elements `Y` and `H` of `𝔭`, some `k`
in the identity component of the fixed subgroup of the Cartan involution makes `Ad k Y` commute with
`H`. -/
theorem exists_Ad_lie_eq_zero {Y H : LeftInvariantDerivation I G}
    (hY : Y ∈ D.differential.cartanP) (hH : H ∈ D.differential.cartanP) :
    ∃ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne, ⁅Ad (I := I) k Y, H⁆ = 0 := by
  have h := @exists_Ad_lie_eq_zero_aux _ _ _ _ _ _ I _ _ _ _ _ _ D.reductiveCartanDatum Y H
  rw [toCartanInvolution_reductiveCartanDatum] at h
  exact h hY hH

/-! ### Conjugacy -/

variable {D} {𝔞 𝔞' : Submodule ℝ (LeftInvariantDerivation I G)}

/-- **`𝔭` is the union of the conjugates of `𝔞` under `K⁰`**: every element of `𝔭` is carried into a
maximal abelian subspace `𝔞` of `𝔭` by `Ad k` for some `k` in the identity component of the fixed
subgroup of the Cartan involution. -/
theorem exists_Ad_mem (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞)
    {Y : LeftInvariantDerivation I G} (hY : Y ∈ D.differential.cartanP) :
    ∃ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne, Ad (I := I) k Y ∈ 𝔞 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨H, hH𝔞, hH⟩ :=
    D.isReductiveCartanInvolution_differential.exists_ker_ad_inf_cartanP_eq h𝔞
  obtain ⟨k, hk, hkY⟩ := D.exists_Ad_lie_eq_zero hY (h𝔞.le_cartanP hH𝔞)
  refine ⟨k, hk, hH.le (Submodule.mem_inf.2 ⟨?_, ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv
    (D.mem_fixedSubgroup.1 (Subgroup.ambientConnectedComponentOfOne_le _ hk)) hY⟩)⟩
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, ← lie_skew, hkY, neg_zero]

/-- **`𝔭 = ⋃ Ad k 𝔞`**, the union over `k` in the identity component `K⁰` of the fixed subgroup of
the Cartan involution, for a maximal abelian subspace `𝔞` of `𝔭`. -/
theorem biUnion_image_Ad_eq_cartanP (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) :
    ⋃ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne,
      Ad (I := I) k '' (𝔞 : Set (LeftInvariantDerivation I G)) = D.differential.cartanP := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun k hk ↦ ?_) fun Y hY ↦ ?_
  · rintro _ ⟨X, hX, rfl⟩
    exact ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv (D.mem_fixedSubgroup.1
      (Subgroup.ambientConnectedComponentOfOne_le _ hk)) (h𝔞.le_cartanP hX)
  · obtain ⟨k, hk, hkY⟩ := exists_Ad_mem h𝔞 hY
    exact Set.mem_iUnion₂.2 ⟨k⁻¹, inv_mem hk, Ad (I := I) k Y, hkY, by simp⟩

/-- **Conjugacy of maximal abelian subspaces of `𝔭` under `K⁰`**: any two maximal abelian subspaces
`𝔞` and `𝔞'` of `𝔭` satisfy `Ad k 𝔞 = 𝔞'` for some `k` in the identity component of the fixed
subgroup of the Cartan involution. -/
theorem exists_map_Ad_eq (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞)
    (h𝔞' : D.differential.IsMaximalAbelianInP 𝔞') :
    ∃ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne,
      𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap = 𝔞' := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  -- `Ad k` carries `𝔞` onto `𝔞'` as soon as it carries a regular element of `𝔞` into `𝔞'`.
  obtain ⟨H, hH𝔞, hH⟩ :=
    D.isReductiveCartanInvolution_differential.exists_ker_ad_inf_cartanP_eq h𝔞
  obtain ⟨k, hk, hkH⟩ := exists_Ad_mem h𝔞' (h𝔞.le_cartanP hH𝔞)
  exact ⟨k, hk, h𝔞.map_eq_of_apply_mem hH.le (Ad (I := I) k)
    (by rwa [conj_Ad_differential (Subgroup.ambientConnectedComponentOfOne_le _ hk)]) hkH⟩

/-! ### The normalizer of `𝔞` meets every component -/

/-- **`K = N_K(𝔞) K⁰`**: every element of the fixed subgroup `K` of the Cartan involution is the
product of an element of `K` normalizing the maximal abelian subspace `𝔞` of `𝔭` and an element of
the identity component of `K`. -/
theorem exists_adjointNormalizer_mul_eq_of_mem_fixedSubgroup
    (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) {k : G} (hk : k ∈ D.fixedSubgroup) :
    ∃ n ∈ D.fixedSubgroup ⊓ adjointNormalizer 𝔞,
      ∃ k₁ ∈ D.fixedSubgroup.ambientConnectedComponentOfOne, n * k₁ = k := by
  -- `k⁻¹` carries `𝔞` to a maximal abelian subspace, which some `k₁ ∈ K⁰` carries back.
  obtain ⟨k₁, hk₁, h⟩ := exists_map_Ad_eq h𝔞 (isMaximalAbelianInP_map_Ad h𝔞 (inv_mem hk))
  refine ⟨k * k₁, ⟨mul_mem hk (Subgroup.ambientConnectedComponentOfOne_le _ hk₁),
    mem_adjointNormalizer_iff_forall_mem.2 fun X hX ↦ ?_⟩, k₁⁻¹, inv_mem hk₁,
    mul_inv_cancel_right k k₁⟩
  have hk₁X := Submodule.mem_map_of_mem (f := (Ad (I := I) k₁).toLinearEquiv.toLinearMap) hX
  rw [h] at hk₁X
  obtain ⟨X', hX', hXX'⟩ := hk₁X
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    LieEquiv.coe_toLinearEquiv] at hXX'
  have hX : Ad (I := I) (k * k₁) X = X' := by rw [map_mul, mul_apply_eq_comp, ← hXX']; simp
  exact hX ▸ hX'

/-- **`G = N_K(𝔞) G⁰`**: every element of `G` is the product of an element of the fixed subgroup `K`
of the Cartan involution normalizing the maximal abelian subspace `𝔞` of `𝔭` and an element of the
identity component of `G`. So `N_K(𝔞)` meets every connected component of `G`. -/
theorem exists_adjointNormalizer_mul_eq (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) (g : G) :
    ∃ n ∈ D.fixedSubgroup ⊓ adjointNormalizer 𝔞,
      ∃ g₁ ∈ Subgroup.connectedComponentOfOne G, n * g₁ = g := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- `g = k exp X` with `k ∈ K` and `X ∈ 𝔭`, and `exp X ∈ G⁰`.
  obtain ⟨⟨k, X⟩, rfl⟩ := D.cartanHomeomorph.surjective g
  obtain ⟨n, hn, k₁, hk₁, hnk⟩ :=
    exists_adjointNormalizer_mul_eq_of_mem_fixedSubgroup h𝔞 k.property
  refine ⟨n, hn, k₁ * lieExp X.val, mul_mem ?_ ?_, by
    rw [← mul_assoc, hnk, cartanHomeomorph_apply]⟩
  · exact (Subgroup.isPreconnected_ambientConnectedComponentOfOne _).subset_connectedComponent
      (one_mem _) hk₁
  · exact lieExp_mem_connectedComponent_one X.val

end CartanInvolution

end TauCeti.Lie
