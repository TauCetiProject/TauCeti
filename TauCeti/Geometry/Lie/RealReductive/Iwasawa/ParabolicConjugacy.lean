/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.MinimalParabolic
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Equiv
import TauCeti.Geometry.Lie.Adjoint.Normalizer
import TauCeti.Geometry.Lie.RealReductive.MaximalAbelian
import TauCeti.Geometry.Lie.RealReductive.RestrictedWeylGroup
import TauCeti.Geometry.Lie.RealReductive.TraceForm
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Conjugacy of the minimal parabolic subgroups for a fixed Cartan involution

Let `θ` be a Cartan involution of a real Lie group `G`, with fixed subgroup `K` and
`𝔤 = 𝔨 ⊕ 𝔭`. A minimal parabolic subgroup `P = M A N₊` (`TauCeti.Lie.IwasawaData.minimalParabolic`)
depends on a maximal abelian subspace `𝔞` of `𝔭` and on a positive system of restricted roots of
`𝔞`. This file shows that, for a fixed `θ`, these subgroups form one conjugacy class under the
identity component `K⁰` of `K`. The group `G` need not be connected.

## Proof

The maximal abelian subspaces of `𝔭` are conjugate under `K⁰`
(`TauCeti.Lie.CartanInvolution.exists_map_Ad_eq`), so it remains to move one positive system of `𝔞`
to another by an element of `N_{K⁰}(𝔞)`
(`TauCeti.Lie.ReductiveCartanDatum.exists_forall_restrictedRoots_pos`).

## Main results

* `TauCeti.Lie.IwasawaData.exists_conj_minimalParabolic_eq`: for two Iwasawa data with the same
  Cartan involution, some `k ∈ K⁰` carries `𝔞`, `N₊` and `P` of the first to those of the second.
* `TauCeti.Lie.IwasawaData.exists_minimalParabolic_eq_iff`: the minimal parabolic subgroups for a
  fixed Cartan involution are the conjugates of one of them by the elements of `K⁰`.

The corresponding results for groups of real matrices closed under transposition are in
`TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.ParabolicConjugacy`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5 and Chapter VII, §§2, 7.
-/

public section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-! ### Conjugacy of minimal parabolic subgroups -/

namespace IwasawaData

variable {D D' : IwasawaData I G}

/-- If `Ad k` carries `𝔫₊` onto `𝔫₊'`, conjugation by `k` carries `N₊` onto `N₊'`. -/
private theorem conj_mem_Nplus_iff {k : G}
    (hS : ∀ Y, Ad (I := I) k Y ∈ lieSubalgebraOfSubgroup (I := I) D'.Nplus ↔
      Y ∈ lieSubalgebraOfSubgroup (I := I) D.Nplus) (g : G) :
    k * g * k⁻¹ ∈ D'.Nplus ↔ g ∈ D.Nplus := by
  rw [mem_Nplus_iff_exists_mem_lieSubalgebraOfSubgroup,
    mem_Nplus_iff_exists_mem_lieSubalgebraOfSubgroup, (EquivLike.surjective (Ad (I := I) k)).exists]
  refine exists_congr fun Y ↦ and_congr (hS Y) ?_
  rw [← conj_lieExp, mul_left_inj, mul_right_inj]

/-- If `Ad k` carries `𝔞` onto `𝔞'` and `𝔫₊` onto `𝔫₊'`, conjugation by `k` carries `P` onto
`P'`. -/
private theorem conj_mem_minimalParabolic_iff {k : G}
    (hk : D.𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap = D'.𝔞)
    (hS : ∀ Y, Ad (I := I) k Y ∈ lieSubalgebraOfSubgroup (I := I) D'.Nplus ↔
      Y ∈ lieSubalgebraOfSubgroup (I := I) D.Nplus) (g : G) :
    k * g * k⁻¹ ∈ D'.minimalParabolic ↔ g ∈ D.minimalParabolic := by
  rw [mem_minimalParabolic_iff_forall_Ad_sub_mem, mem_minimalParabolic_iff_forall_Ad_sub_mem, ← hk]
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun X _ ↦ ?_
  rw [← hS, map_sub, ← Ad_mul_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    ← Ad_mul_apply, inv_mul_cancel_right]

/-- Let `Ad k` carry `𝔞` onto `𝔞'`, and let `H₀`, `H₀'` be regular elements defining the positive
systems. If the restricted roots of `𝔞'` positive at `H₀'` are positive at `Ad k H₀`, then `Ad k`
carries `𝔫₊` onto `𝔫₊'`. -/
private theorem Ad_mem_Nplus_iff {k : G}
    (hk : D.𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap = D'.𝔞) {H₀ : D.𝔞} {H₀' : D'.𝔞}
    (hpos : D.positiveRestrictedRoots = {μ ∈ D.𝔞.restrictedRoots | 0 < μ H₀})
    (hne' : ∀ μ ∈ D'.𝔞.restrictedRoots, μ H₀' ≠ 0)
    (hpos' : D'.positiveRestrictedRoots = {μ ∈ D'.𝔞.restrictedRoots | 0 < μ H₀'})
    {X' : D'.𝔞} (hX' : Ad (I := I) k H₀ = X')
    (h : ∀ μ ∈ D'.𝔞.restrictedRoots, 0 < μ H₀' → 0 < μ X') (Y : LeftInvariantDerivation I G) :
    Ad (I := I) k Y ∈ lieSubalgebraOfSubgroup (I := I) D'.Nplus ↔
      Y ∈ lieSubalgebraOfSubgroup (I := I) D.Nplus := by
  let e : D.𝔞 ≃ₗ[ℝ] D'.𝔞 := (Ad (I := I) k).toLinearEquiv.ofSubmodules D.𝔞 D'.𝔞 hk
  have he (Y : D.𝔞) : (e Y : LeftInvariantDerivation I G) = Ad (I := I) k Y :=
    LinearEquiv.ofSubmodules_apply (e := (Ad (I := I) k).toLinearEquiv) hk Y
  have heH : e H₀ = X' := Subtype.ext ((he H₀).trans hX')
  -- `H₀'` and `Ad k H₀` define the same positive restricted roots of `𝔞'`.
  have hset : {μ ∈ D'.𝔞.restrictedRoots | 0 < μ H₀'} = {μ ∈ D'.𝔞.restrictedRoots | 0 < μ X'} := by
    refine Set.ext fun μ ↦ and_congr_right fun hμ ↦ ⟨h μ hμ, fun hμX ↦ ?_⟩
    refine lt_of_le_of_ne (not_lt.1 fun hlt ↦ ?_) (hne' μ hμ).symm
    have h1 := h _ (D'.neg_mem_restrictedRoots hμ) (neg_pos.2 hlt)
    exact lt_asymm hμX (neg_pos.1 h1)
  rw [D.lieSubalgebraOfSubgroup_Nplus_eq_positiveRestrictedRootSubalgebra hpos,
    D'.lieSubalgebraOfSubgroup_Nplus_eq_positiveRestrictedRootSubalgebra (hpos'.trans hset), ← heH,
    Submodule.mem_positiveRestrictedRootSubalgebra, Submodule.mem_positiveRestrictedRootSubalgebra,
    Submodule.apply_mem_positiveRestrictedRootSpace_iff he]

/-- For two Iwasawa data with the same Cartan involution, some `k ∈ K⁰` carries `𝔞` onto `𝔞'` and a
regular element defining the first positive system into the chamber of the second. -/
private theorem exists_map_Ad_eq_and_forall_pos [IsTopologicalGroup G] (h : D.cartan = D'.cartan)
    {H₀ : D.𝔞} (hne : ∀ μ ∈ D.𝔞.restrictedRoots, μ H₀ ≠ 0) (H₀' : D'.𝔞) :
    ∃ k ∈ D.K.ambientConnectedComponentOfOne,
      D.𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap = D'.𝔞 ∧
      ∃ X' : D'.𝔞, Ad (I := I) k H₀ = X' ∧
        ∀ μ ∈ D'.𝔞.restrictedRoots, 0 < μ H₀' → 0 < μ X' := by
  have h𝔞' : D.cartan.differential.IsMaximalAbelianInP D'.𝔞 := by
    rw [h]
    exact D'.isMaximalAbelianInP
  obtain ⟨k₀, hk₀, hmap⟩ := CartanInvolution.exists_map_Ad_eq D.isMaximalAbelianInP h𝔞'
  let e : D.𝔞 ≃ₗ[ℝ] D'.𝔞 := (Ad (I := I) k₀).toLinearEquiv.ofSubmodules D.𝔞 D'.𝔞 hmap
  have he (Y : D.𝔞) : (e Y : LeftInvariantDerivation I G) = Ad (I := I) k₀ Y :=
    LinearEquiv.ofSubmodules_apply (e := (Ad (I := I) k₀).toLinearEquiv) hmap Y
  -- `Ad k₀ H₀` is regular in `𝔞'`.
  have hreg : ∀ μ ∈ D'.𝔞.restrictedRoots, μ (e H₀) ≠ 0 := fun _ hμ ↦
    hne _ ((Submodule.comp_mem_restrictedRoots_iff he).2 hμ)
  -- Correct `k₀` by an element of `N_{K⁰}(𝔞')`.
  obtain ⟨w, hw, X', hwX, hX'⟩ : ∃ w ∈ D.K.ambientConnectedComponentOfOne ⊓ adjointNormalizer D'.𝔞,
      ∃ X' : D'.𝔞, Ad (I := I) w (e H₀) = X' ∧
        ∀ μ ∈ D'.𝔞.restrictedRoots, 0 < μ H₀' → 0 < μ X' := by
    have hR := D.cartan.toCartanInvolution_reductiveCartanDatum
    have h := D.cartan.reductiveCartanDatum.exists_forall_restrictedRoots_pos (𝔞 := D'.𝔞)
      (by rw [hR]; exact h𝔞') hreg H₀'
    rwa [hR] at h
  obtain ⟨hwK, hwN⟩ := Subgroup.mem_inf.1 hw
  refine ⟨w * k₀, mul_mem hwK hk₀, ?_, X', ?_, hX'⟩
  · rw [← mem_adjointNormalizer_iff_map_eq.1 hwN, ← hmap, ← Submodule.map_comp]
    congr 1
    ext Y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
      Ad_mul_apply]
  · rw [Ad_mul_apply, ← he, hwX]

/-- **Conjugacy of minimal parabolic subgroups for a fixed Cartan involution.** Let `D` and `D'` be
Iwasawa data with the same Cartan involution. Some `k` in the identity component of `K` satisfies
`Ad k 𝔞 = 𝔞'`, `k N₊ k⁻¹ = N₊'` and `k P k⁻¹ = P'`. -/
theorem exists_conj_minimalParabolic_eq [IsTopologicalGroup G] (h : D.cartan = D'.cartan) :
    ∃ k ∈ D.K.ambientConnectedComponentOfOne,
      D.𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap = D'.𝔞 ∧
      D.Nplus.map (MulAut.conj k).toMonoidHom = D'.Nplus ∧
      D.minimalParabolic.map (MulAut.conj k).toMonoidHom = D'.minimalParabolic := by
  obtain ⟨H₀, hne, hpos⟩ := D.exists_regular
  obtain ⟨H₀', hne', hpos'⟩ := D'.exists_regular
  obtain ⟨k, hk, hmap, X', hX', hchamber⟩ := exists_map_Ad_eq_and_forall_pos h hne H₀'
  have hS := Ad_mem_Nplus_iff hmap hpos hne' hpos' hX' hchamber
  simp only [← Subgroup.conjAct_smul_eq_map]
  exact ⟨k, hk, hmap, (Subgroup.eq_conjAct_smul_iff.2 (conj_mem_Nplus_iff hS)).symm,
    (Subgroup.eq_conjAct_smul_iff.2 (conj_mem_minimalParabolic_iff hmap hS)).symm⟩

variable (D) in
/-- **Transport by `K`**: for `k ∈ K` there are Iwasawa data with the same Cartan involution, with
the subspace `Ad k 𝔞` and with the subgroups `k N₊ k⁻¹` and `k P k⁻¹`. -/
theorem exists_minimalParabolic_eq_map_conj {k : G} (hk : k ∈ D.K) :
    ∃ D' : IwasawaData I G, D'.cartan = D.cartan ∧
      D'.𝔞 = D.𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap ∧
      D'.Nplus = D.Nplus.map (MulAut.conj k).toMonoidHom ∧
      D'.minimalParabolic = D.minimalParabolic.map (MulAut.conj k).toMonoidHom := by
  obtain ⟨H₀, hne, hpos⟩ := D.exists_regular
  let e := (Ad (I := I) k).toLinearEquiv.submoduleMap D.𝔞
  have he (Y : D.𝔞) : (e Y : LeftInvariantDerivation I G) = Ad (I := I) k Y :=
    LinearEquiv.submoduleMap_apply (Ad (I := I) k).toLinearEquiv D.𝔞 Y
  let D' := D.cartan.positiveIwasawaData (H₀ := e H₀)
    (CartanInvolution.isMaximalAbelianInP_map_Ad D.isMaximalAbelianInP hk)
    fun _ hμ ↦ hne _ ((Submodule.comp_mem_restrictedRoots_iff he).2 hμ)
  have h𝔞 : D'.𝔞 = D.𝔞.map (Ad (I := I) k).toLinearEquiv.toLinearMap :=
    D.cartan.positiveIwasawaData_𝔞 _ _
  have hS (Y : LeftInvariantDerivation I G) :
      Ad (I := I) k Y ∈ lieSubalgebraOfSubgroup (I := I) D'.Nplus ↔
        Y ∈ lieSubalgebraOfSubgroup (I := I) D.Nplus := by
    rw [CartanInvolution.positiveIwasawaData_Nplus,
      CartanInvolution.lieSubalgebraOfSubgroup_positiveIwasawaData_N,
      D.lieSubalgebraOfSubgroup_Nplus_eq_positiveRestrictedRootSubalgebra hpos,
      Submodule.mem_positiveRestrictedRootSubalgebra,
      Submodule.mem_positiveRestrictedRootSubalgebra,
      Submodule.apply_mem_positiveRestrictedRootSpace_iff he]
  simp only [← Subgroup.conjAct_smul_eq_map]
  exact ⟨D', D.cartan.positiveIwasawaData_cartan _ _, h𝔞,
    Subgroup.eq_conjAct_smul_iff.2 (conj_mem_Nplus_iff hS),
    Subgroup.eq_conjAct_smul_iff.2 (conj_mem_minimalParabolic_iff h𝔞.symm hS)⟩

variable (D) in
/-- **The minimal parabolic subgroups for a fixed Cartan involution form one conjugacy class under
the identity component of `K`.** -/
theorem exists_minimalParabolic_eq_iff [IsTopologicalGroup G] {P : Subgroup G} :
    (∃ D' : IwasawaData I G, D'.cartan = D.cartan ∧ D'.minimalParabolic = P) ↔
      ∃ k ∈ D.K.ambientConnectedComponentOfOne,
        D.minimalParabolic.map (MulAut.conj k).toMonoidHom = P := by
  constructor
  · rintro ⟨D', h, rfl⟩
    obtain ⟨k, hk, -, -, hP⟩ := exists_conj_minimalParabolic_eq h.symm
    exact ⟨k, hk, hP⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨D', h, -, -, hP⟩ := D.exists_minimalParabolic_eq_map_conj
      (Subgroup.ambientConnectedComponentOfOne_le _ hk)
    exact ⟨D', h, hP⟩

end IwasawaData

end TauCeti.Lie
