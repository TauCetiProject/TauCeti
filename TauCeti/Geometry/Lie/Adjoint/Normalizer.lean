/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer

/-!
# The normalizer in a Lie group of a subspace of its Lie algebra

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, and let `S` be a linear
subspace of `𝔤`. The **normalizer** of `S` in `G` is `N_G(S) = {g ∈ G | Ad_g S = S}`. It is a closed
subgroup, and its Lie algebra is `{X ∈ 𝔤 | [X, S] ⊆ S}`. For a Lie subalgebra `𝔮` this is the
normalizer of `𝔮` in `𝔤`. So if `𝔮` is self-normalizing, `N_G(𝔮)` has Lie algebra `𝔮`; it is then
the largest subgroup of `G` with Lie algebra `𝔮`, and it is its own normalizer in `G`.

A parabolic subgroup of a real semisimple Lie group is the normalizer `N_G(𝔮)` of its Lie algebra
`𝔮`; the case of the standard parabolic subalgebras is in
`TauCeti.Geometry.Lie.Adjoint.StandardParabolic`.

## Main definitions

* `TauCeti.Lie.adjointNormalizer`: the normalizer `N_G(S)` of a subspace `S` of `𝔤`.

## Main results

* `TauCeti.Lie.mem_adjointNormalizer_iff_forall_mem` and
  `TauCeti.Lie.mem_adjointNormalizer_iff_map_eq`:
  `g ∈ N_G(S)` exactly when `Ad_g S ⊆ S`, and exactly when `Ad_g S = S`.
* `TauCeti.Lie.mem_adjointNormalizer_nonnegEigenspaces_of_Ad_eq`: if `Ad_g X = X`, then `g`
  normalizes the sum of the eigenspaces of `ad X` with nonnegative eigenvalue.
* `TauCeti.Lie.isClosed_adjointNormalizer`: `N_G(S)` is closed.
* `TauCeti.Lie.mem_lieSubalgebraOfSubgroup_adjointNormalizer`: the Lie algebra of `N_G(S)` is
  `{X | [X, S] ⊆ S}`.
* `TauCeti.Lie.lieSubalgebraOfSubgroup_adjointNormalizer`: the Lie algebra of `N_G(𝔮)` is the
  normalizer of `𝔮` in `𝔤`.
* `TauCeti.Lie.adjointNormalizer_map_Ad`: `N_G(Ad_g S) = g N_G(S) g⁻¹`.
* `TauCeti.Lie.normalizer_le_adjointNormalizer`: `N_G(K) ⊆ N_G(Lie K)`, with equality for `K` closed
  and connected (`TauCeti.Lie.normalizer_eq_adjointNormalizer`).
* `TauCeti.Lie.normalizer_adjointNormalizer`: `N_G(𝔮)` is its own normalizer when `𝔮` is.
* `TauCeti.Lie.normalizer_le_normalizer_of_adjointNormalizer_le`: if `N_G(𝔮) ⊆ N_G(𝔮')`, then the
  normalizer of `𝔮` in `𝔤` is contained in that of `𝔮'`. So `𝔮 ↦ N_G(𝔮)` is injective on
  self-normalizing Lie subalgebras (`TauCeti.Lie.adjointNormalizer_injOn`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The normalizer of a subspace -/

/-- **The normalizer in `G` of a subspace `S` of the Lie algebra**: the subgroup
`N_G(S) = {g ∈ G | Ad_g S = S}`, the preimage under `Ad` of the stabilizer of `S` in the group of
linear automorphisms of `𝔤`. Since `S` is finite-dimensional, `Ad_g S ⊆ S` is enough
(`TauCeti.Lie.mem_adjointNormalizer_iff_forall_mem`). -/
def adjointNormalizer (S : Submodule ℝ (LeftInvariantDerivation I G)) : Subgroup G :=
  (MulAction.stabilizer (LeftInvariantDerivation I G ≃ₗ[ℝ] LeftInvariantDerivation I G) S).comap
    (LieEquiv.toLinearEquivMonoidHom.comp (Ad (I := I)))

variable {S : Submodule ℝ (LeftInvariantDerivation I G)}
  {𝔮 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} {g : G}

/-- The pointwise action of the linear automorphism `Ad_g` sends a subspace `S` to `Ad_g S`. -/
private theorem toLinearEquivMonoidHom_Ad_smul (g : G)
    (S : Submodule ℝ (LeftInvariantDerivation I G)) :
    LieEquiv.toLinearEquivMonoidHom (Ad (I := I) g) • S =
      S.map (Ad (I := I) g).toLinearEquiv.toLinearMap := by
  ext Y
  simp only [Submodule.mem_smul_pointwise_iff_exists, LieEquiv.toLinearEquivMonoidHom_apply,
    LinearEquiv.smul_def, Submodule.mem_map, LinearEquiv.coe_toLinearMap]

/-- `g` normalizes `S` exactly when `Ad_g S = S`. -/
theorem mem_adjointNormalizer_iff_map_eq :
    g ∈ adjointNormalizer S ↔ S.map (Ad (I := I) g).toLinearEquiv.toLinearMap = S := by
  rw [adjointNormalizer, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MonoidHom.comp_apply,
    toLinearEquivMonoidHom_Ad_smul]

/-- `g` normalizes `S` as soon as `Ad_g S ⊆ S`: `Ad_g` is injective and `S` is
finite-dimensional. -/
theorem mem_adjointNormalizer_iff_forall_mem :
    g ∈ adjointNormalizer S ↔ ∀ Y ∈ S, Ad (I := I) g Y ∈ S := by
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  simp only [adjointNormalizer, Subgroup.mem_comap, Submodule.mem_stabilizer_iff_forall_smul_mem,
    MonoidHom.comp_apply, LieEquiv.toLinearEquivMonoidHom_apply, LinearEquiv.smul_def,
    LieEquiv.coe_toLinearEquiv]

@[simp]
theorem adjointNormalizer_top :
    adjointNormalizer (⊤ : Submodule ℝ (LeftInvariantDerivation I G)) = ⊤ := by
  rw [adjointNormalizer, MulAction.stabilizer_top, Subgroup.comap_top]

@[simp]
theorem adjointNormalizer_bot :
    adjointNormalizer (⊥ : Submodule ℝ (LeftInvariantDerivation I G)) = ⊤ := by
  rw [adjointNormalizer, MulAction.stabilizer_bot, Subgroup.comap_top]

/-- **The normalizer of a translate is the conjugate of the normalizer**:
`N_G(Ad_g S) = g N_G(S) g⁻¹`. -/
theorem adjointNormalizer_map_Ad (g : G) (S : Submodule ℝ (LeftInvariantDerivation I G)) :
    adjointNormalizer (S.map (Ad (I := I) g).toLinearEquiv.toLinearMap) =
      (adjointNormalizer S).map (MulAut.conj g).toMonoidHom := by
  rw [← toLinearEquivMonoidHom_Ad_smul, adjointNormalizer,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  ext h
  simp only [adjointNormalizer, Subgroup.mem_comap, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
    MonoidHom.comp_apply, map_mul, map_inv]

/-- **If `Ad_g` fixes `X`, then `g` normalizes the sum of the eigenspaces of `ad X` with nonnegative
eigenvalue**: `Ad_g` commutes with `ad X`, so it preserves each eigenspace of `ad X`. -/
theorem mem_adjointNormalizer_nonnegEigenspaces_of_Ad_eq {X : LeftInvariantDerivation I G}
    (hg : Ad (I := I) g X = X) :
    g ∈ adjointNormalizer (LieAlgebra.ad ℝ _ X).nonnegEigenspaces := by
  rw [mem_adjointNormalizer_iff_forall_mem]
  suffices h : (LieAlgebra.ad ℝ _ X).nonnegEigenspaces ≤
      (LieAlgebra.ad ℝ _ X).nonnegEigenspaces.comap (Ad (I := I) g).toLinearEquiv.toLinearMap by
    intro Y hY
    simpa only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
      using h hY
  have had (Y : LeftInvariantDerivation I G) : (Ad (I := I) g).toLinearEquiv
      (LieAlgebra.ad ℝ _ X Y) = LieAlgebra.ad ℝ _ X ((Ad (I := I) g).toLinearEquiv Y) := by
    simp only [LieEquiv.coe_toLinearEquiv, LieAlgebra.ad_apply, LieEquiv.map_lie, hg]
  exact Module.End.nonnegEigenspaces_le_iff.mpr fun c hc ↦
    (eigenspace_eq_comap_of_intertwine had c).le.trans
      (Submodule.comap_mono (Module.End.eigenspace_le_nonnegEigenspaces _ hc))

/-- **The normalizer of a subspace of the Lie algebra is a closed subgroup.** -/
theorem isClosed_adjointNormalizer (S : Submodule ℝ (LeftInvariantDerivation I G)) :
    IsClosed (adjointNormalizer S : Set G) := by
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have h : (adjointNormalizer S : Set G) =
      ⋂ Y ∈ S, (fun g : G ↦ Ad (I := I) g Y) ⁻¹' (S : Set (LeftInvariantDerivation I G)) := by
    ext g
    simp [mem_adjointNormalizer_iff_forall_mem]
  rw [h]
  exact isClosed_biInter fun Y _ ↦ S.isClosed_of_finiteDimensional.preimage <|
    (contMDiff_Ad_apply (I := I) (G := G)).continuous.comp (continuous_id.prodMk continuous_const)

/-! ### The Lie algebra of the normalizer -/

variable [T2Space G]

/-- **The Lie algebra of `N_G(S)`** consists of the `X` with `[X, S] ⊆ S`. -/
theorem mem_lieSubalgebraOfSubgroup_adjointNormalizer {X : LeftInvariantDerivation I G} :
    X ∈ lieSubalgebraOfSubgroup (I := I) (adjointNormalizer S) ↔ ∀ Y ∈ S, ⁅X, Y⁆ ∈ S := by
  rw [mem_lieSubalgebraOfSubgroup (isClosed_adjointNormalizer S)]
  simp only [mem_adjointNormalizer_iff_forall_mem]
  refine ⟨fun h Y hY ↦ lie_mem_of_forall_Ad_lieExp_smul_mem fun s ↦ h s Y hY, fun h t Y hY ↦
    Ad_lieExp_mem_of_forall_lie_mem (fun Z hZ ↦ ?_) hY⟩
  rw [smul_lie]
  exact S.smul_mem t (h Z hZ)

variable (𝔮) in
/-- **The Lie algebra of the normalizer is the normalizer of the Lie algebra**: for a Lie subalgebra
`𝔮` of `𝔤`, the Lie algebra of `N_G(𝔮)` is `{X | [X, 𝔮] ⊆ 𝔮}`. -/
@[simp]
theorem lieSubalgebraOfSubgroup_adjointNormalizer :
    lieSubalgebraOfSubgroup (I := I) (adjointNormalizer 𝔮.toSubmodule) = 𝔮.normalizer := by
  ext X
  rw [mem_lieSubalgebraOfSubgroup_adjointNormalizer, LieSubalgebra.mem_normalizer_iff]
  simp only [LieSubalgebra.mem_toSubmodule]

/-- **The normalizer of a subgroup normalizes its Lie algebra**: `N_G(K) ⊆ N_G(Lie K)`. -/
theorem normalizer_le_adjointNormalizer (K : Subgroup G) :
    Subgroup.normalizer (K : Set G) ≤
      adjointNormalizer (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  fun _ hg ↦ mem_adjointNormalizer_iff_forall_mem.mpr fun _ ↦ Ad_mem_lieSubalgebraOfSubgroup hg

/-- A closed connected subgroup has the same normalizer as its Lie algebra. -/
theorem normalizer_eq_adjointNormalizer {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hconn : IsPreconnected (K : Set G)) :
    Subgroup.normalizer (K : Set G) =
      adjointNormalizer (lieSubalgebraOfSubgroup (I := I) K).toSubmodule := by
  ext g
  rw [mem_normalizer_iff_forall_Ad_mem (I := I) hK hconn, mem_adjointNormalizer_iff_forall_mem]
  simp only [LieSubalgebra.mem_toSubmodule]

/-- Every subgroup with Lie algebra `𝔮` lies in `N_G(𝔮)`. -/
theorem le_adjointNormalizer_of_lieSubalgebraOfSubgroup_eq {K : Subgroup G}
    (hK : lieSubalgebraOfSubgroup (I := I) K = 𝔮) : K ≤ adjointNormalizer 𝔮.toSubmodule :=
  hK ▸ Subgroup.le_normalizer.trans (normalizer_le_adjointNormalizer K)

omit [T2Space G] in
/-- **The normalizer of a self-normalizing Lie subalgebra is self-normalizing**: if `𝔮` is its own
normalizer in `𝔤`, then `N_G(𝔮)` is its own normalizer in `G`. -/
theorem normalizer_adjointNormalizer (h𝔮 : 𝔮.normalizer = 𝔮) :
    Subgroup.normalizer (adjointNormalizer 𝔮.toSubmodule : Set G) =
      adjointNormalizer 𝔮.toSubmodule := by
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine le_antisymm ((normalizer_le_adjointNormalizer (I := I) _).trans_eq ?_)
    Subgroup.le_normalizer
  rw [lieSubalgebraOfSubgroup_adjointNormalizer, h𝔮]

omit [T2Space G] in
/-- **An inclusion of normalizers in `G` gives an inclusion of normalizers in `𝔤`**: if
`N_G(𝔮) ⊆ N_G(𝔮')`, then every `X` with `[X, 𝔮] ⊆ 𝔮` satisfies `[X, 𝔮'] ⊆ 𝔮'`. -/
theorem normalizer_le_normalizer_of_adjointNormalizer_le
    {𝔮' : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (h : adjointNormalizer 𝔮.toSubmodule ≤ adjointNormalizer 𝔮'.toSubmodule) :
    𝔮.normalizer ≤ 𝔮'.normalizer := by
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [← lieSubalgebraOfSubgroup_adjointNormalizer 𝔮, ← lieSubalgebraOfSubgroup_adjointNormalizer 𝔮']
  exact lieSubalgebraOfSubgroup_mono h

omit [T2Space G] in
/-- **A self-normalizing Lie subalgebra `𝔮` is determined by `N_G(𝔮)`.** -/
theorem adjointNormalizer_injOn :
    Set.InjOn (fun 𝔮 : LieSubalgebra ℝ (LeftInvariantDerivation I G) ↦
      adjointNormalizer 𝔮.toSubmodule) {𝔮 | 𝔮.normalizer = 𝔮} := by
  intro 𝔮 h𝔮 𝔮' h𝔮' h
  rw [← Set.mem_ofPred_eq.mp h𝔮, ← Set.mem_ofPred_eq.mp h𝔮']
  exact (normalizer_le_normalizer_of_adjointNormalizer_le h.le).antisymm
    (normalizer_le_normalizer_of_adjointNormalizer_le h.ge)

end TauCeti.Lie
