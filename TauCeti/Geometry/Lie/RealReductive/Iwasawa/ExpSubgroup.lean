/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.RealReductive.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Hausdorff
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
* `TauCeti.Lie.CartanInvolution.expSubgroupHomeomorph`: the exponential, as a homeomorphism from `𝔫`
  onto `exp 𝔫`. Its inverse is the logarithm.

## Main results

* `TauCeti.Lie.CartanInvolution.exists_contMDiff_leftInvOn_lieExp`: the logarithm of `exp 𝔫` extends
  to a smooth map from `G` to `𝔫`.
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
/-- There is a smooth map `u : G → 𝔫` with `u (exp Y) = Y` for `Y ∈ 𝔫`, and `exp 𝔫` is closed under
multiplication. The first part is public as `exists_contMDiff_leftInvOn_lieExp`, and the second as
the subgroup `expSubgroup`. -/
private theorem exists_log :
    ∃ u : G → LeftInvariantDerivation I G,
      ContMDiff I 𝓘(ℝ, LeftInvariantDerivation I G) ∞ u ∧ (∀ g, u g ∈ 𝔫) ∧
      Set.LeftInvOn u (lieExp (I := I) (G := G)) 𝔫 ∧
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
  refine ⟨fun g ↦ u g, Matrix.GeneralLinearGroup.contMDiff_iwasawaUnitriangularLog_comp hφ
    (𝔫.toSubmodule.subtype ∘ₗ L), fun g ↦ (u g).property,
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
  have hc0 : c 0 = 1 := by simp [c, g, hu hY (hexp Y).symm]
  have hc1 : c 1 = 1 := .trans (isPreconnected_univ.constant_of_mapsTo
    (T := ((φ : G →* GL (Fin n) ℝ).ker : Set G)) (Set.Finite.isDiscrete hker) hc.continuousOn
    (fun t _ ↦ MonoidHom.mem_ker.2 (hφc t)) (Set.mem_univ 1) (Set.mem_univ 0)) hc0
  refine ⟨u (g 1), (u (g 1)).property, ?_⟩
  exact (mul_inv_eq_one.1 hc1).symm.trans (by simp [g])

include θ h𝔞 hab h𝔫 h0 in
/-- **A smooth logarithm on `exp 𝔫`.** For a Lie subalgebra `𝔫` normalized by an abelian subspace
`𝔞` of `𝔭` and meeting the centralizer of `𝔞` trivially, there is a smooth map `u : G → 𝔫` with
`u (exp Y) = Y` for `Y ∈ 𝔫`. Only its restriction to `exp 𝔫` is determined by `𝔫`; as a
homeomorphism this restriction is the inverse of `expSubgroupHomeomorph`. -/
theorem exists_contMDiff_leftInvOn_lieExp :
    ∃ u : G → LeftInvariantDerivation I G,
      ContMDiff I 𝓘(ℝ, LeftInvariantDerivation I G) ∞ u ∧ (∀ g, u g ∈ 𝔫) ∧
      Set.LeftInvOn u (lieExp (I := I) (G := G)) 𝔫 :=
  let ⟨u, hu, hu𝔫, hinv, _⟩ := θ.exists_log 𝔫 h𝔞 hab h𝔫 h0
  ⟨u, hu, hu𝔫, hinv⟩

include θ h𝔞 hab h𝔫 h0 in
/-- The exponential is injective on a Lie subalgebra `𝔫` normalized by an abelian subspace `𝔞` of
`𝔭` and meeting the centralizer of `𝔞` trivially. -/
theorem injOn_lieExp_of_disjoint_restrictedRootSpace_zero :
    Set.InjOn (lieExp (I := I) (G := G)) (𝔫 : Set (LeftInvariantDerivation I G)) :=
  let ⟨_, _, _, hu⟩ := θ.exists_contMDiff_leftInvOn_lieExp 𝔫 h𝔞 hab h𝔫 h0
  hu.injOn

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

/-- **The exponential is a homeomorphism from `𝔫` onto `exp 𝔫`**, for a Lie subalgebra `𝔫`
normalized by an abelian subspace `𝔞` of `𝔭` and meeting the centralizer of `𝔞` trivially. The
inverse is the logarithm of `exp 𝔫`. -/
def expSubgroupHomeomorph : 𝔫 ≃ₜ θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0 :=
  have h := θ.exists_contMDiff_leftInvOn_lieExp 𝔫 h𝔞 hab h𝔫 h0
  { toFun := fun Y ↦ ⟨lieExp (Y : LeftInvariantDerivation I G), Y, Y.property, rfl⟩
    invFun := fun g ↦ ⟨h.choose g, h.choose_spec.2.1 g⟩
    left_inv := fun Y ↦ Subtype.ext (h.choose_spec.2.2 Y.property)
    right_inv := by
      rintro ⟨_, Y, hY, rfl⟩
      exact Subtype.ext (congrArg lieExp (h.choose_spec.2.2 hY))
    continuous_toFun :=
      (contMDiff_lieExp.continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun :=
      (h.choose_spec.1.continuous.comp continuous_subtypeVal).subtype_mk _ }

@[simp]
theorem coe_expSubgroupHomeomorph_apply (Y : 𝔫) :
    (θ.expSubgroupHomeomorph 𝔫 h𝔞 hab h𝔫 h0 Y : G) = lieExp (Y : LeftInvariantDerivation I G) :=
  (rfl)

/-- The inverse of `expSubgroupHomeomorph` is a logarithm. -/
@[simp]
theorem lieExp_expSubgroupHomeomorph_symm_apply (g : θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0) :
    lieExp ((θ.expSubgroupHomeomorph 𝔫 h𝔞 hab h𝔫 h0).symm g : LeftInvariantDerivation I G) = g := by
  rw [← coe_expSubgroupHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The subgroup `exp 𝔫` is closed. -/
theorem isClosed_expSubgroup : IsClosed (θ.expSubgroup 𝔫 h𝔞 hab h𝔫 h0 : Set G) := by
  obtain ⟨u, huc, hu𝔫, hu⟩ := θ.exists_contMDiff_leftInvOn_lieExp 𝔫 h𝔞 hab h𝔫 h0
  -- `u` is a continuous left inverse of `exp` on `𝔫`
  rw [coe_expSubgroup, ← Set.range_domRestrict]
  exact Function.LeftInverse.isClosed_range (f := fun g ↦ (⟨u g, hu𝔫 g⟩ : 𝔫))
    (fun Y ↦ Subtype.ext (hu Y.property)) (huc.continuous.subtype_mk hu𝔫)
    (contMDiff_lieExp.continuous.comp continuous_subtypeVal)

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
  obtain ⟨u, huc, hu𝔫, hu⟩ := θ.exists_contMDiff_leftInvOn_lieExp 𝔫 h𝔞 hab h𝔫 h0
  have hlog (t : ℝ) : lieExp (u (lieExp (t • X))) = lieExp (t • X) := by
    obtain ⟨Y, hY, h⟩ := (θ.mem_expSubgroup 𝔫 h𝔞 hab h𝔫 h0).1 (hX t)
    rw [← h, hu hY]
  -- for small `t` both `t X` and `u (exp (t X)) ∈ 𝔫` are in a set on which `exp` is injective
  obtain ⟨U, hU, hinj⟩ := (isLocalDiffeomorphAt_lieExp_zero (I := I) (G := G)).exists_mem_nhds_injOn
  have h1 : Filter.Tendsto (fun t : ℝ ↦ t • X) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ X)
  have h2 : Filter.Tendsto (fun t : ℝ ↦ u (lieExp (t • X))) (𝓝 0) (𝓝 0) := by
    refine (huc.continuous.comp (continuous_lieExp_smul (I := I) X)).tendsto' _ _ ?_
    have h0 := hu (zero_mem 𝔫)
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
