/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.RealReductive.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Iwasawa.Logarithm
import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Model
import TauCeti.Geometry.Lie.Subgroup.PosUpperTriangular.Matrix
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Exponential subgroups normalized by `𝔞`

Let `θ` be a Cartan involution of a real Lie group `G`, let `𝔞` be an abelian subspace of the
`-1`-eigenspace `𝔭` of its differential, and let `𝔫` be a Lie subalgebra of the Lie algebra of `G`
normalized by `𝔞` which meets the centralizer of `𝔞` trivially. This file proves that `exp 𝔫` is a
closed connected subgroup of `G` with Lie algebra `𝔫`
(`TauCeti.Lie.CartanInvolution.expSubgroup`). For example `𝔫` can be the sum of the restricted root
spaces of a system of positive roots.

In a matrix model of `G` in which `𝔫` is strictly upper triangular, `exp 𝔫` is closed under
multiplication. This lifts to `G`: along the path `t ↦ exp (t X) exp Y` the logarithm of the matrix
model is a continuous path `Z t` in `𝔫`, and `exp (t X) exp Y (exp (Z t))⁻¹` is a continuous path in
the finite kernel of the model starting at `1`.

## Main definitions

* `TauCeti.Lie.CartanInvolution.expSubgroup`: the subgroup `exp 𝔫`.

## Main results

* `TauCeti.Lie.CartanInvolution.injOn_lieExp_of_disjoint_restrictedRootSpace_zero`: the exponential
  is injective on `𝔫`, so every element of `exp 𝔫` has a unique logarithm in `𝔫`.
* `TauCeti.Lie.CartanInvolution.isClosed_expSubgroup`,
  `TauCeti.Lie.CartanInvolution.isConnected_expSubgroup`: it is closed and connected.
* `TauCeti.Lie.CartanInvolution.lieSubalgebraOfSubgroup_expSubgroup`: its Lie algebra is `𝔫`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public noncomputable section

open Module Topology
open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Lie.CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] (θ : CartanInvolution I G)
  {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
  (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
  (h𝔞 : 𝔞 ≤ θ.differential.cartanP) (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0)
  (h𝔫 : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫) (h0 : Disjoint (𝔞.restrictedRootSpace 0) 𝔫.toSubmodule)

include θ h𝔞 hab h𝔫 h0 in
/-- **A logarithm on `exp 𝔫`.** There is a continuous map `u : G → 𝔫` with `u (exp Y) = Y` for
`Y ∈ 𝔫`, and `exp 𝔫` is closed under multiplication. -/
private theorem exists_log :
    ∃ u : G → LeftInvariantDerivation I G, Continuous u ∧ (∀ g, u g ∈ 𝔫) ∧
      (∀ Y ∈ 𝔫, u (lieExp Y) = Y) ∧
      ∀ X ∈ 𝔫, ∀ Y ∈ 𝔫, ∃ Z ∈ 𝔫, lieExp Z = lieExp X * lieExp Y := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨n, φ, f, hker, hf, hexp, -, -, hup⟩ := θ.exists_triangular_model h𝔞 hab h𝔫 h0
  have hinj : LinearMap.ker ((f : LeftInvariantDerivation I G →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) ∘ₗ
      𝔫.toSubmodule.subtype) = ⊥ :=
    LinearMap.ker_eq_bot.2 (hf.comp Subtype.val_injective)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hφ : Continuous (φ : G →* GL (Fin n) ℝ) := map_continuous φ
  let u : G → 𝔫.toSubmodule := fun g ↦ L (φ g).iwasawaUnitriangularLog
  have huc : Continuous u :=
    (Matrix.GeneralLinearGroup.contMDiff_iwasawaUnitriangularLog_comp (I := I) hφ L).continuous
  -- if the matrix of `g` is `exp (f Y)`, then `u g = Y`
  have hu {g : G} {Y : LeftInvariantDerivation I G} (hY : Y ∈ 𝔫)
      (hg : (φ g : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (f Y)) : u g = ⟨Y, hY⟩ := by
    have h := Matrix.GeneralLinearGroup.iwasawaUnitriangularLog_eq (g := φ g) (k := 1)
      (X := 0) (one_mem _) Matrix.isDiag_zero (hup Y hY) (by simp [hg])
    exact (congrArg L h).trans (LinearMap.congr_fun hL ⟨Y, hY⟩)
  refine ⟨fun g ↦ u g, continuous_subtypeVal.comp huc, fun g ↦ (u g).property,
    fun Y hY ↦ congrArg Subtype.val (hu hY (hexp Y).symm), fun X hX Y hY ↦ ?_⟩
  -- the path `g t = exp (t X) exp Y` and its matrix
  let g : ℝ → G := fun t ↦ lieExp (t • X) * lieExp Y
  have hg : Continuous g := (continuous_lieExp_smul X).mul continuous_const
  have hφg (t : ℝ) : φ (lieExp (u (g t) : LeftInvariantDerivation I G)) = φ (g t) := by
    obtain ⟨C, ⟨Z, hZ, rfl⟩, hC⟩ := (𝔫.map f).exists_mem_exp_eq_exp_mul_exp
      (by
        rintro _ ⟨Z, hZ, rfl⟩
        exact ⟨(hup Z hZ).blockTriangular, fun _ ↦ RCLike.im_to_real⟩)
      (⟨t • X, 𝔫.smul_mem t hX, rfl⟩ : f (t • X) ∈ 𝔫.map f) (⟨Y, hY, rfl⟩ : f Y ∈ 𝔫.map f)
    have hgZ : (φ (g t) : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (f Z) := by
      rw [map_mul, Units.val_mul, ← hexp, ← hexp]
      exact hC.symm
    rw [hu hZ hgZ]
    exact Units.ext ((hexp Z).symm.trans hgZ.symm)
  -- the path `g t * (exp (u (g t)))⁻¹` stays in the finite kernel of the model
  let c : ℝ → G := fun t ↦ g t * (lieExp (u (g t) : LeftInvariantDerivation I G))⁻¹
  have hc : Continuous c := hg.mul
    (contMDiff_lieExp.continuous.comp (continuous_subtypeVal.comp (huc.comp hg))).inv
  have hφc (t : ℝ) : φ (c t) = 1 := by simp only [c, map_mul, map_inv, hφg, mul_inv_cancel]
  have hfin : (Set.range c).Finite := by
    refine Set.Finite.subset (s := ((φ : G →* GL (Fin n) ℝ).ker : Set G)) hker ?_
    rintro _ ⟨t, rfl⟩
    exact MonoidHom.mem_ker.2 (hφc t)
  have hsub : (Set.range c).Subsingleton := by
    by_contra h
    exact (isPreconnected_range hc).infinite_of_nontrivial (Set.not_subsingleton_iff.1 h) hfin
  have hc0 : c 0 = 1 := by simp [c, g, hu hY (hexp Y).symm]
  have hc1 : c 1 = 1 := (hsub ⟨1, rfl⟩ ⟨0, rfl⟩).trans hc0
  refine ⟨u (g 1), (u (g 1)).property, ?_⟩
  exact (mul_inv_eq_one.1 hc1).symm.trans (by simp [g])

include θ h𝔞 hab h𝔫 h0 in
/-- The exponential is injective on a Lie subalgebra `𝔫` normalized by an abelian subspace `𝔞` of
`𝔭` and meeting the centralizer of `𝔞` trivially. -/
theorem injOn_lieExp_of_disjoint_restrictedRootSpace_zero :
    Set.InjOn (lieExp (I := I) (G := G)) (𝔫 : Set (LeftInvariantDerivation I G)) :=
  let ⟨_, _, _, hu, _⟩ := θ.exists_log 𝔫 h𝔞 hab h𝔫 h0
  Set.LeftInvOn.injOn hu

/-- **The subgroup `exp 𝔫`** of a Lie subalgebra `𝔫` normalized by an abelian subspace `𝔞` of `𝔭`
and meeting the centralizer of `𝔞` trivially. -/
def expSubgroup : Subgroup G where
  carrier := lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G))
  mul_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    obtain ⟨-, -, -, -, h⟩ := θ.exists_log 𝔫 h𝔞 hab h𝔫 h0
    exact h X hX Y hY
  one_mem' := ⟨0, zero_mem _, lieExp_zero⟩
  inv_mem' := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, neg_mem hX, lieExp_neg X⟩

theorem coe_expSubgroup : (θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0 : Set G) =
    lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G)) :=
  (rfl)

@[simp]
theorem mem_expSubgroup {g : G} :
    g ∈ θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0 ↔ ∃ Y ∈ 𝔫, lieExp Y = g :=
  Iff.rfl

/-- The subgroup `exp 𝔫` is closed. -/
theorem isClosed_expSubgroup : IsClosed (θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0 : Set G) := by
  obtain ⟨u, huc, hu𝔫, hu, -⟩ := θ.exists_log 𝔫 h𝔞 hab h𝔫 h0
  have h : (θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0 : Set G) = {g | lieExp (u g) = g} := by
    ext g
    rw [SetLike.mem_coe, mem_expSubgroup]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      rw [Set.mem_ofPred_eq, hu Y hY]
    · exact fun hg ↦ ⟨u g, hu𝔫 g, hg⟩
  rw [h]
  exact isClosed_eq (contMDiff_lieExp.continuous.comp huc) continuous_id

/-- The subgroup `exp 𝔫` is connected. -/
theorem isConnected_expSubgroup : IsConnected (θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0 : Set G) := by
  rw [coe_expSubgroup]
  exact (𝔫.toSubmodule.convex.isConnected 𝔫.toSubmodule.nonempty).image _
    contMDiff_lieExp.continuous.continuousOn

/-- **The Lie algebra of `exp 𝔫` is `𝔫`.** -/
@[simp]
theorem lieSubalgebraOfSubgroup_expSubgroup :
    lieSubalgebraOfSubgroup (I := I) (θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0) = 𝔫 := by
  refine le_antisymm (fun X hX ↦ ?_) fun Y hY ↦
    mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ⟨t • Y, 𝔫.smul_mem t hY, rfl⟩
  rw [mem_lieSubalgebraOfSubgroup (θ.isClosed_expSubgroup 𝔫 h𝔞 hab h𝔫 h0)] at hX
  obtain ⟨u, huc, hu𝔫, hu, -⟩ := θ.exists_log 𝔫 h𝔞 hab h𝔫 h0
  have hlog (t : ℝ) : lieExp (u (lieExp (t • X))) = lieExp (t • X) := by
    obtain ⟨Y, hY, h⟩ := (θ.mem_expSubgroup 𝔫 h𝔞 hab h𝔫 h0).1 (hX t)
    rw [← h, hu Y hY]
  -- for small `t` both `t X` and `u (exp (t X)) ∈ 𝔫` are in a set on which `exp` is injective
  obtain ⟨U, hU, hinj⟩ := (isLocalDiffeomorphAt_lieExp_zero (I := I) (G := G)).exists_mem_nhds_injOn
  have h1 : Filter.Tendsto (fun t : ℝ ↦ t • X) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ X)
  have h2 : Filter.Tendsto (fun t : ℝ ↦ u (lieExp (t • X))) (𝓝 0) (𝓝 0) := by
    refine (huc.comp (continuous_lieExp_smul (I := I) X)).tendsto' _ _ ?_
    have h0 := hu 0 (zero_mem _)
    rw [lieExp_zero] at h0
    rw [Function.comp_apply, zero_smul, lieExp_zero, h0]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t • X ∈ U ∧ u (lieExp (t • X)) ∈ U :=
    (h1.eventually_mem hU).and (h2.eventually_mem hU)
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have htX : t • X ∈ 𝔫 := hinj ht2 ht1 (hlog t) ▸ hu𝔫 _
  simpa [smul_smul, inv_mul_cancel₀ (Set.mem_compl_singleton_iff.1 ht0)] using
    𝔫.smul_mem t⁻¹ htX

end TauCeti.Lie.CartanInvolution
