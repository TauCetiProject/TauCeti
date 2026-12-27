/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.RestrictedWeylGroup
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.RealReductive.MaximalAbelian
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.Geometry.Lie.RealReductive.Quotient
import TauCeti.Geometry.Lie.RealReductive.TraceForm

/-!
# The decomposition `G = K A K` of a real reductive group

Let `D` be Iwasawa data of a real Lie group `G`, with Cartan involution `θ`, maximal compact
subgroup `K`, maximal abelian subspace `𝔞` of `𝔭 = ker (dθ + 1)`, closed positive chamber
`𝔞₊ ⊆ 𝔞` and restricted Weyl group `W = N_K(𝔞) / Z_K(𝔞)`. This file proves that `𝔭 = Ad(K) 𝔞₊` and
that `G = K exp(𝔞₊) K`.

The middle factor is unique modulo `W`: for `X` and `X'` in `𝔞`, `exp(X')` lies in `K exp(X) K`
exactly when `X'` is in the orbit of `X` under `W`. In the chamber it need not be unique, since `G`
may be disconnected: in the automorphism group of `𝔰𝔩₃(ℝ)`, which has two components, some element
of `N_K(𝔞)` acts on the chamber by `diag(h₁, h₂, h₃) ↦ -diag(h₃, h₂, h₁)`.

## Main results

* `TauCeti.Lie.IwasawaData.exists_mem_K_Ad_mem_chamber`: every element of `𝔭` is conjugate under
  `K` to an element of the closed positive chamber.
* `TauCeti.Lie.IwasawaData.kakDecomposition`: `G = K exp(𝔞₊) K`.
* `TauCeti.Lie.IwasawaData.exists_restrictedWeylGroupAction_eq_iff_exists_Ad_eq`: conjugacy under
  `K` in `𝔞` is conjugacy under `W`.
* `TauCeti.Lie.IwasawaData.exists_mul_lieExp_mul_eq_lieExp_iff`: uniqueness of the middle factor
  modulo `W`.

## Proof

Every element of `𝔭` is conjugate under `K` to an element of `𝔞`
(`TauCeti.Lie.CartanInvolution.exists_Ad_mem`), which `W` moves into the chamber. With the Cartan
decomposition `G = K exp 𝔭` this gives `G = K exp(𝔞₊) K`. For the uniqueness, let `Ad_k X = X'` with
`X, X' ∈ 𝔞`, and let `H₀ ∈ 𝔞` be regular. Hunt's lemma for the centralizer of `X'` in `K` gives an
element `c` of it for which `Ad_{ck} H₀` commutes with `H₀`. So `Ad_{ck} H₀` lies in `𝔞`, hence
`c k` normalizes `𝔞`, and `Ad_{ck} X = X'`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §3.
-/

public section

open Module
open scoped ContDiff Manifold Pointwise

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie.IwasawaData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

variable (D : IwasawaData I G)

/-! ### Conjugacy under `K` -/

/-- **`𝔭 = Ad(K) 𝔞₊`**: every element of `𝔭` is conjugate under `K` to an element of the closed
positive chamber. -/
theorem exists_mem_K_Ad_mem_chamber {Y : LeftInvariantDerivation I G}
    (hY : Y ∈ D.cartan.differential.cartanP) : ∃ k ∈ D.K, Ad (I := I) k Y ∈ D.chamber := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨k, hk, h⟩ := CartanInvolution.exists_Ad_mem D.isMaximalAbelianInP hY
  obtain ⟨w, hw⟩ := D.exists_restrictedWeylGroupAction_mem_chamber ⟨_, h⟩
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  refine ⟨n * k, mul_mem (mem_normalizerK.1 n.property).1
    (Subgroup.ambientConnectedComponentOfOne_le _ hk), ?_⟩
  rwa [map_mul, mul_apply_eq_comp, ← D.coe_normalizerKAction_apply n ⟨_, h⟩,
    ← restrictedWeylGroupAction_mk]

/-- **`𝔭 = Ad(K) 𝔞₊`**, as an equality of sets. -/
theorem biUnion_image_Ad_chamber :
    ⋃ k ∈ D.K, Ad (I := I) k '' (D.chamber : Set (LeftInvariantDerivation I G)) =
      D.cartan.differential.cartanP := by
  refine subset_antisymm (Set.iUnion₂_subset fun k hk ↦ Set.image_subset_iff.2 fun X hX ↦
    D.cartan.isSymmetricPair.Ad_mem_cartanP hk
      (D.isMaximalAbelianInP.le_cartanP (D.chamber_subset hX))) fun Y hY ↦ ?_
  obtain ⟨k, hk, h⟩ := D.exists_mem_K_Ad_mem_chamber hY
  refine Set.mem_iUnion₂.2 ⟨k⁻¹, inv_mem hk, _, h, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- An element of `K` sending a regular element of `𝔞` into `𝔞` normalizes `𝔞`. -/
theorem mem_normalizerK_of_Ad_mem {k : G} (hk : k ∈ D.K) {H₀ : D.𝔞}
    (hH₀ : ∀ μ ∈ D.𝔞.restrictedRoots, μ H₀ ≠ 0)
    (h : Ad (I := I) k (H₀ : LeftInvariantDerivation I G) ∈ D.𝔞) : k ∈ D.normalizerK := by
  have := finiteDimensional_leftInvariantDerivation (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hmap := D.isMaximalAbelianInP.map_eq_of_apply_mem
    (D.cartan.isReductiveCartanInvolution_differential.ker_ad_inf_cartanP_eq
      D.isMaximalAbelianInP hH₀).le (Ad (I := I) k) (𝔟 := D.𝔞)
    (by rw [D.cartan.conj_Ad_differential hk]; exact D.isMaximalAbelianInP) h
  exact mem_normalizerK.2 ⟨hk, fun X hX ↦ hmap.le (Submodule.mem_map_of_mem hX)⟩

/-- **Conjugacy under `K` in `𝔞` is conjugacy under `N_K(𝔞)`**: if `Ad_k X` lies in `𝔞` for
`X ∈ 𝔞` and `k ∈ K`, then `Ad_k X = Ad_n X` for some `n ∈ N_K(𝔞)`. -/
theorem exists_mem_normalizerK_Ad_eq {k : G} (hk : k ∈ D.K)
    {X : LeftInvariantDerivation I G} (hX : X ∈ D.𝔞) (hkX : Ad (I := I) k X ∈ D.𝔞) :
    ∃ n ∈ D.normalizerK, Ad (I := I) n X = Ad (I := I) k X := by
  have := finiteDimensional_leftInvariantDerivation (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  obtain ⟨H₀, hH₀, -⟩ := D.exists_regular
  have hH₀P := D.isMaximalAbelianInP.le_cartanP H₀.property
  let R := D.cartan.reductiveCartanDatum
  have hR : R.toCartanInvolution = D.cartan := D.cartan.toCartanInvolution_reductiveCartanDatum
  set X' := Ad (I := I) k X with hX'
  -- move `Ad_k H₀` by the centralizer of `X'` in `K` to commute with `H₀`
  obtain ⟨c, hc, hzero⟩ := exists_mem_apply_lie_Ad_self_eq_zero R.lieInvariant_form
    (D.isCompact_K_inf_adjointCentralizer {X'}) (Ad (I := I) k H₀)
    (H₀ : LeftInvariantDerivation I G)
  have hck : c * k ∈ D.K := mul_mem hc.1 hk
  have hckX : Ad (I := I) (c * k) X = X' := by
    rw [map_mul, mul_apply_eq_comp, ← hX', mem_adjointCentralizer.1 hc.2 X' rfl]
  rw [← mul_apply_eq_comp, ← map_mul] at hzero
  have hY := D.cartan.isSymmetricPair.Ad_mem_cartanP hck hH₀P
  set Y := Ad (I := I) (c * k) (H₀ : LeftInvariantDerivation I G) with hYdef
  -- `Y` and `H₀` commute with `X'`, so `⁅Y, H₀⁆` is in the Lie algebra of the centralizer
  have hZ𝔨 := LieEquiv.lie_mem_fixedSubalgebra_of_mem_cartanP hY hH₀P
  have hZ : ⁅Y, (H₀ : LeftInvariantDerivation I G)⁆ ∈
      lieSubalgebraOfSubgroup (I := I) (D.K ⊓ adjointCentralizer {X'}) := by
    refine D.mem_lieSubalgebraOfSubgroup_K_inf_adjointCentralizer.2
      ⟨D.cartan.isSymmetricPair.lieSubalgebraOfSubgroup_eq ▸ hZ𝔨, fun W hW ↦ ?_⟩
    have hYX' : ⁅Y, X'⁆ = 0 := by
      rw [← hckX, hYdef, ← LieEquiv.map_lie, D.lie_eq_zero H₀.property hX, map_zero]
    rw [Set.mem_singleton_iff.1 hW, lie_lie, D.lie_eq_zero H₀.property hkX, hYX', lie_zero,
      lie_zero, sub_zero]
  have hcomm : ⁅Y, (H₀ : LeftInvariantDerivation I G)⁆ = 0 := by
    by_contra hne
    exact (R.form_apply_self_neg_of_mem_fixedSubalgebra (hR ▸ hZ𝔨) hne).ne <| hzero <|
      (mem_lieSubalgebraOfSubgroup (D.isCompact_K_inf_adjointCentralizer _).isClosed).1 hZ
  have hY𝔞 : Y ∈ D.𝔞 := by
    rw [← D.cartan.isReductiveCartanInvolution_differential.ker_ad_inf_cartanP_eq
      D.isMaximalAbelianInP hH₀]
    refine ⟨?_, hY⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LieAlgebra.ad_apply, ← lie_skew, hcomm, neg_zero]
  exact ⟨c * k, D.mem_normalizerK_of_Ad_mem hck hH₀ hY𝔞, hckX⟩

/-- **Conjugacy under `K` in `𝔞` is conjugacy under the restricted Weyl group.** -/
theorem exists_restrictedWeylGroupAction_eq_iff_exists_Ad_eq {X X' : D.𝔞} :
    (∃ w, D.restrictedWeylGroupAction w X = X') ↔
      ∃ k ∈ D.K, Ad (I := I) k (X : LeftInvariantDerivation I G) = X' := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    refine ⟨n, (mem_normalizerK.1 n.property).1, ?_⟩
    rw [restrictedWeylGroupAction_mk, coe_normalizerKAction_apply]
  · rintro ⟨k, hk, h⟩
    obtain ⟨n, hn, h'⟩ :=
      D.exists_mem_normalizerK_Ad_eq hk X.property (h ▸ X'.property)
    refine ⟨QuotientGroup.mk ⟨n, hn⟩, Subtype.ext ?_⟩
    rw [restrictedWeylGroupAction_mk, coe_normalizerKAction_apply, h', h]

/-! ### The decomposition of the group -/

/-- **The decomposition `G = K A K`**: every element of `G` is `k₁ exp(X) k₂` with `k₁, k₂ ∈ K` and
`X` in the closed positive chamber. -/
theorem kakDecomposition (g : G) :
    ∃ k₁ ∈ D.K, ∃ X ∈ D.chamber, ∃ k₂ ∈ D.K, g = k₁ * lieExp X * k₂ := by
  obtain ⟨p, rfl⟩ := D.cartan.cartanHomeomorph.surjective g
  obtain ⟨k, hk, hX⟩ := D.exists_mem_K_Ad_mem_chamber p.2.property
  refine ⟨p.1 * k⁻¹, mul_mem p.1.property (inv_mem hk), _, hX, k, hk, ?_⟩
  rw [CartanInvolution.cartanHomeomorph_apply, ← conj_lieExp]
  group

/-- **`G = K A K`**, as an equality of sets, for the exponential of the closed positive chamber. -/
theorem coe_K_mul_lieExp_image_chamber_mul_coe_K :
    (D.K : Set G) * lieExp (I := I) '' (D.chamber : Set (LeftInvariantDerivation I G)) *
      (D.K : Set G) = Set.univ :=
  Set.eq_univ_of_forall fun g ↦ by
    obtain ⟨k₁, hk₁, X, hX, k₂, hk₂, rfl⟩ := D.kakDecomposition g
    exact Set.mul_mem_mul (Set.mul_mem_mul hk₁ ⟨X, hX, rfl⟩) hk₂

/-- **`G = K A K`** for the subgroup `A = exp 𝔞`. -/
theorem coe_K_mul_coe_A_mul_coe_K : (D.K : Set G) * (D.A : Set G) * (D.K : Set G) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← D.coe_K_mul_lieExp_image_chamber_mul_coe_K, D.coe_A]
  gcongr
  exact D.chamber_subset

/-- **Uniqueness of the middle factor in `G = K A K`**: if
`k₁ exp(X) k₂ = k₁' exp(X') k₂'` with `X, X' ∈ 𝔞`, then `X' = Ad_n X` for some `n ∈ N_K(𝔞)`. -/
theorem exists_mem_normalizerK_Ad_eq_of_mul_lieExp_mul_eq {k₁ k₂ k₁' k₂' : G}
    (hk₁ : k₁ ∈ D.K) (hk₂ : k₂ ∈ D.K) (hk₁' : k₁' ∈ D.K) (hk₂' : k₂' ∈ D.K)
    {X X' : LeftInvariantDerivation I G} (hX : X ∈ D.𝔞) (hX' : X' ∈ D.𝔞)
    (h : k₁ * lieExp X * k₂ = k₁' * lieExp X' * k₂') :
    ∃ n ∈ D.normalizerK, Ad (I := I) n X = X' := by
  have hk : k₂' * k₂⁻¹ ∈ D.K := mul_mem hk₂' (inv_mem hk₂)
  have hP := D.isMaximalAbelianInP.le_cartanP
  -- compare the two sides in the Cartan decomposition `G = K exp 𝔭`
  have hpolar : D.cartan.cartanHomeomorph
      (⟨k₁'⁻¹ * k₁ * (k₂' * k₂⁻¹)⁻¹, mul_mem (mul_mem (inv_mem hk₁') hk₁) (inv_mem hk)⟩,
        ⟨Ad (I := I) (k₂' * k₂⁻¹) X, D.cartan.isSymmetricPair.Ad_mem_cartanP hk (hP hX)⟩) =
      D.cartan.cartanHomeomorph (1, ⟨X', hP hX'⟩) := by
    rw [CartanInvolution.cartanHomeomorph_apply, CartanInvolution.cartanHomeomorph_apply,
      ← conj_lieExp, OneMemClass.coe_one, one_mul]
    have h' : lieExp X' = k₁'⁻¹ * (k₁ * lieExp X * k₂) * k₂'⁻¹ := by rw [h]; group
    rw [h']
    group
  have hAd : Ad (I := I) (k₂' * k₂⁻¹) X = X' :=
    congrArg (fun p ↦ (p.2 : LeftInvariantDerivation I G)) <|
      D.cartan.cartanHomeomorph.injective hpolar
  obtain ⟨n, hn, h⟩ := D.exists_mem_normalizerK_Ad_eq hk hX (hAd ▸ hX')
  exact ⟨n, hn, h.trans hAd⟩

/-- **The middle factor of `G = K A K` is unique modulo the restricted Weyl group**: for `X` and
`X'` in `𝔞`, `exp(X')` lies in `K exp(X) K` exactly when `X'` is in the orbit of `X`. -/
theorem exists_mul_lieExp_mul_eq_lieExp_iff {X X' : D.𝔞} :
    (∃ k₁ ∈ D.K, ∃ k₂ ∈ D.K, k₁ * lieExp (X : LeftInvariantDerivation I G) * k₂ =
      lieExp (X' : LeftInvariantDerivation I G)) ↔ ∃ w, D.restrictedWeylGroupAction w X = X' := by
  constructor
  · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
    obtain ⟨n, hn, h'⟩ := D.exists_mem_normalizerK_Ad_eq_of_mul_lieExp_mul_eq hk₁ hk₂
      (one_mem _) (one_mem _) X.property X'.property (by rw [h, one_mul, mul_one])
    refine ⟨QuotientGroup.mk ⟨n, hn⟩, Subtype.ext ?_⟩
    rw [restrictedWeylGroupAction_mk, coe_normalizerKAction_apply, h']
  · intro h
    obtain ⟨k, hk, h⟩ := D.exists_restrictedWeylGroupAction_eq_iff_exists_Ad_eq.1 h
    exact ⟨k, hk, k⁻¹, inv_mem hk, by rw [conj_lieExp, h]⟩

end TauCeti.Lie.IwasawaData
