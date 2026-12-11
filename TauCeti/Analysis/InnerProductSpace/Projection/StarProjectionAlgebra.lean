/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenspace
public import TauCeti.LinearAlgebra.End.Preserving
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# The algebra of an orthogonal projection preserving a submodule, and its augmentation

Let `𝔬` be a commutative ring with an algebra map to `𝕜 = ℝ` or `ℂ`, `V` an inner product space
over `𝕜` that is also an `𝔬`-module through `𝕜`, `Z` a subspace with orthogonal projection
`pr_Z`, and `L` an `𝔬`-submodule of `V`. The maps `a • pr_Z + b • (1 - pr_Z)` with `a, b ∈ 𝔬`
that preserve `L` form a commutative `𝔬`-subalgebra `ℋ_Z` of `Module.End 𝕜 V`
(`Submodule.starProjectionAlgebra`). When `Z ≠ 0` and `𝔬 → 𝕜` is injective, the coefficient `a`
is determined by the map, and `a • pr_Z + b • (1 - pr_Z) ↦ a` is a surjective augmentation
`aug_Z : ℋ_Z →ₐ[𝔬] 𝔬` (`Submodule.starProjectionAugmentation`).

For `V` finite-dimensional, the `𝕜`-span of the action of `ℋ_Z` is stable under adjoints. If
`δ • (1 - pr_Z) ∈ ℋ_Z` for a nonzero `δ ∈ 𝔬`, the joint eigenspace of `aug_Z` is `Z`. Such a `δ`
exists, together with `δ • pr_Z ∈ ℋ_Z`, when `𝔬` has fraction field `𝕜` and `L` is finitely
generated and spans `V` (for instance a full lattice).

## Main definitions

* `Submodule.starProjectionAlgebra Z L`: the `𝔬`-algebra `ℋ_Z` of the maps
  `a • pr_Z + b • (1 - pr_Z)` preserving `L`; it is commutative.
* `Submodule.starProjectionAugmentation Z L hZ`: the augmentation
  `a • pr_Z + b • (1 - pr_Z) ↦ a` of `ℋ_Z`, for `Z ≠ 0` and `𝔬 → 𝕜` injective.

## Main results

* `Submodule.starProjectionAugmentation_apply`, `Submodule.starProjectionAugmentation_surjective`:
  `aug_Z (a • pr_Z + b • (1 - pr_Z)) = a`, and `aug_Z` is surjective.
* `Submodule.adjoint_mem_span_starProjectionAlgebra`: for `V` finite-dimensional, the `𝕜`-span
  of the action of `ℋ_Z` is stable under adjoints.
* `Submodule.jointEigenspace_starProjectionAugmentation_of_smul_one_sub_mem`: for `Z ≠ 0`,
  `𝔬 → 𝕜` injective and `δ • (1 - pr_Z) ∈ ℋ_Z` with `δ ≠ 0`, the joint eigenspace of `aug_Z`
  is `Z`.
* `Submodule.exists_smul_starProjection_mem_starProjectionAlgebra`,
  `Submodule.jointEigenspace_starProjectionAugmentation`: for `𝔬` with fraction field `𝕜` and a
  finitely generated `L` spanning `V`, some nonzero `δ` has `δ • pr_Z` and `δ • (1 - pr_Z)` in
  `ℋ_Z`, so for `Z ≠ 0` the joint eigenspace of `aug_Z` is `Z`.

## References

The congruence module of `Z` in `L` defined with `ℋ_Z` and `aug_Z` is in
`TauCeti.Analysis.InnerProductSpace.Spectral.CanonicalAugmentation`.
-/

public section

namespace Submodule

section Algebra

variable {𝔬 𝕜 V : Type*} [CommRing 𝔬] [RCLike 𝕜] [Algebra 𝔬 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [Module 𝔬 V] [IsScalarTower 𝔬 𝕜 V]
  (Z : Submodule 𝕜 V) [Z.HasOrthogonalProjection] (L : Submodule 𝔬 V)

/-- The `𝔬`-algebra `ℋ_Z` of the endomorphisms `a • pr_Z + b • (1 - pr_Z)`, `a, b ∈ 𝔬`, of `V`
that preserve the `𝔬`-submodule `L`, where `pr_Z` is the orthogonal projection onto `Z`. -/
def starProjectionAlgebra : Subalgebra 𝔬 (Module.End 𝕜 V) where
  carrier := {f | f ∈ L.endPreserving 𝕜 ∧ ∃ a b : 𝔬,
    f = a • (Z.starProjection : Module.End 𝕜 V) + b • (1 - (Z.starProjection : Module.End 𝕜 V))}
  mul_mem' := by
    rintro f g ⟨hf, a, b, rfl⟩ ⟨hg, c, d, rfl⟩
    exact ⟨mul_mem hf hg, a * c, b * d,
      IsIdempotentElem.smul_add_smul_one_sub_mul_smul_add_smul_one_sub
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap Z.isIdempotentElem_starProjection) ..⟩
  add_mem' := by
    rintro f g ⟨hf, a, b, rfl⟩ ⟨hg, c, d, rfl⟩
    exact ⟨add_mem hf hg, a + c, b + d, by module⟩
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, r, r, by
    rw [Algebra.algebraMap_eq_smul_one]; module⟩

variable {Z L} in
/-- An endomorphism lies in `ℋ_Z` exactly when it preserves `L` and has the form
`a • pr_Z + b • (1 - pr_Z)` with `a, b ∈ 𝔬`. -/
theorem mem_starProjectionAlgebra_iff {f : Module.End 𝕜 V} :
    f ∈ Z.starProjectionAlgebra L ↔ (∀ x ∈ L, f x ∈ L) ∧ ∃ a b : 𝔬,
      f = a • (Z.starProjection : Module.End 𝕜 V) +
        b • (1 - (Z.starProjection : Module.End 𝕜 V)) :=
  and_congr (mem_endPreserving 𝕜) Iff.rfl

/-- Every element of `ℋ_Z` preserves `L`: `ℋ_Z` is contained in `L.endPreserving 𝕜`. -/
theorem starProjectionAlgebra_le_endPreserving :
    Z.starProjectionAlgebra L ≤ L.endPreserving 𝕜 :=
  fun _ hf => hf.1

/-- The algebra `ℋ_Z` is commutative: its elements multiply coefficientwise. -/
instance instCommRingStarProjectionAlgebra : CommRing (Z.starProjectionAlgebra L) :=
  { (Z.starProjectionAlgebra L).toRing with
    mul_comm f g := by
      obtain ⟨-, a, b, hf⟩ := mem_starProjectionAlgebra_iff.1 f.property
      obtain ⟨-, c, d, hg⟩ := mem_starProjectionAlgebra_iff.1 g.property
      have hP := ContinuousLinearMap.IsIdempotentElem.toLinearMap Z.isIdempotentElem_starProjection
      refine Subtype.ext ?_
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hf, hg,
        hP.smul_add_smul_one_sub_mul_smul_add_smul_one_sub,
        hP.smul_add_smul_one_sub_mul_smul_add_smul_one_sub, mul_comm a, mul_comm b] }

end Algebra

section Augmentation

variable {𝔬 𝕜 V : Type*} [CommRing 𝔬] [RCLike 𝕜] [Algebra 𝔬 𝕜] [FaithfulSMul 𝔬 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module 𝔬 V] [IsScalarTower 𝔬 𝕜 V]
  (Z : Submodule 𝕜 V) [Z.HasOrthogonalProjection] (L : Submodule 𝔬 V)

variable {Z} in
/-- For `Z ≠ 0` and `𝔬 → 𝕜` injective, `a ↦ a • pr_Z` is injective. -/
theorem smul_starProjection_injective (hZ : Z ≠ ⊥) :
    Function.Injective fun a : 𝔬 => a • (Z.starProjection : Module.End 𝕜 V) := by
  intro a c (h : a • _ = c • _)
  obtain ⟨z, hz, hz0⟩ := Z.ne_bot_iff.1 hZ
  have hz' := LinearMap.congr_fun h z
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    starProjection_eq_self_iff.2 hz, ← algebraMap_smul 𝕜 a, ← algebraMap_smul 𝕜 c] at hz'
  exact FaithfulSMul.algebraMap_injective 𝔬 𝕜 (smul_left_injective 𝕜 hz0 hz')

variable {Z L} in
/-- The coefficient of `pr_Z` chosen for an element of `ℋ_Z` is the coefficient of any of its
presentations, when `Z ≠ 0`. -/
private theorem choose_eq (hZ : Z ≠ ⊥) (f : Z.starProjectionAlgebra L)
    {a b : 𝔬} (hf : (f : Module.End 𝕜 V) = a • (Z.starProjection : Module.End 𝕜 V) +
      b • (1 - (Z.starProjection : Module.End 𝕜 V))) :
    (mem_starProjectionAlgebra_iff.1 f.property).2.choose = a :=
  (ContinuousLinearMap.IsIdempotentElem.toLinearMap
      Z.isIdempotentElem_starProjection).eq_of_smul_add_smul_one_sub_eq
    (smul_starProjection_injective hZ)
    ((mem_starProjectionAlgebra_iff.1 f.property).2.choose_spec.choose_spec.symm.trans hf)

/-- For `Z ≠ 0` and `𝔬 → 𝕜` injective, the augmentation `aug_Z : ℋ_Z →ₐ[𝔬] 𝔬` sending
`a • pr_Z + b • (1 - pr_Z)` to `a`. The coefficient `a` is chosen from the membership of the
element in `ℋ_Z`; `Submodule.starProjectionAugmentation_apply` computes it from any
presentation. -/
noncomputable def starProjectionAugmentation (hZ : Z ≠ ⊥) :
    Z.starProjectionAlgebra L →ₐ[𝔬] 𝔬 where
  toFun f := (mem_starProjectionAlgebra_iff.1 f.property).2.choose
  map_one' := choose_eq hZ 1 (b := 1) (by simp)
  map_mul' f g := by
    obtain ⟨-, a, b, hf⟩ := mem_starProjectionAlgebra_iff.1 f.property
    obtain ⟨-, c, d, hg⟩ := mem_starProjectionAlgebra_iff.1 g.property
    rw [choose_eq hZ f hf, choose_eq hZ g hg]
    exact choose_eq hZ _ (b := b * d) (by
      rw [Subalgebra.coe_mul, hf, hg,
        IsIdempotentElem.smul_add_smul_one_sub_mul_smul_add_smul_one_sub
          (ContinuousLinearMap.IsIdempotentElem.toLinearMap Z.isIdempotentElem_starProjection)])
  map_zero' := choose_eq hZ 0 (b := 0) (by simp)
  map_add' f g := by
    obtain ⟨-, a, b, hf⟩ := mem_starProjectionAlgebra_iff.1 f.property
    obtain ⟨-, c, d, hg⟩ := mem_starProjectionAlgebra_iff.1 g.property
    rw [choose_eq hZ f hf, choose_eq hZ g hg]
    exact choose_eq hZ _ (b := b + d) (by rw [Subalgebra.coe_add, hf, hg]; module)
  commutes' r := choose_eq hZ _ (b := r) (by
    rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]; module)

variable {Z L} in
/-- `aug_Z (a • pr_Z + b • (1 - pr_Z)) = a`. -/
theorem starProjectionAugmentation_apply (hZ : Z ≠ ⊥)
    (f : Z.starProjectionAlgebra L) {a b : 𝔬}
    (hf : (f : Module.End 𝕜 V) = a • (Z.starProjection : Module.End 𝕜 V) +
      b • (1 - (Z.starProjection : Module.End 𝕜 V))) :
    Z.starProjectionAugmentation L hZ f = a :=
  choose_eq hZ f hf

variable {Z L} in
/-- `aug_Z` sends the element `a • pr_Z + b • (1 - pr_Z)` of `ℋ_Z` to `a`. -/
@[simp]
theorem starProjectionAugmentation_mk (hZ : Z ≠ ⊥) {a b : 𝔬}
    (hmem : a • (Z.starProjection : Module.End 𝕜 V) +
      b • (1 - (Z.starProjection : Module.End 𝕜 V)) ∈ Z.starProjectionAlgebra L) :
    Z.starProjectionAugmentation L hZ ⟨_, hmem⟩ = a :=
  starProjectionAugmentation_apply hZ _ rfl

/-- The augmentation `aug_Z` is surjective: `a • 1 ∈ ℋ_Z` has `aug_Z (a • 1) = a`. -/
theorem starProjectionAugmentation_surjective (hZ : Z ≠ ⊥) :
    Function.Surjective (Z.starProjectionAugmentation L hZ) :=
  fun a => ⟨algebraMap 𝔬 _ a, AlgHom.commutes _ a⟩

end Augmentation

section Adjoint

variable {𝔬 𝕜 V : Type*} [CommRing 𝔬] [RCLike 𝕜] [Algebra 𝔬 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [Module 𝔬 V] [IsScalarTower 𝔬 𝕜 V]
  {Z : Submodule 𝕜 V} {L : Submodule 𝔬 V}

/-- For `V` finite-dimensional, the adjoint of the action of each element of `ℋ_Z` lies in the
`𝕜`-span of the action of `ℋ_Z`. -/
theorem adjoint_mem_span_starProjectionAlgebra (f : Z.starProjectionAlgebra L) :
    LinearMap.adjoint (Module.toModuleEnd 𝕜 (S := Z.starProjectionAlgebra L) V f) ∈
      span 𝕜 (Set.range (Module.toModuleEnd 𝕜 (S := Z.starProjectionAlgebra L) V)) := by
  -- the action of `g ∈ ℋ_Z` on `V` is `g` itself
  have hact (g : Z.starProjectionAlgebra L) :
      Module.toModuleEnd 𝕜 (S := Z.starProjectionAlgebra L) V g = g := by
    ext; simp [Subalgebra.smul_def]
  have h1 : (1 : Module.End 𝕜 V) ∈
      span 𝕜 (Set.range (Module.toModuleEnd 𝕜 (S := Z.starProjectionAlgebra L) V)) :=
    subset_span ⟨1, hact 1⟩
  obtain ⟨-, a, b, hf⟩ := mem_starProjectionAlgebra_iff.1 f.property
  rw [← algebraMap_smul 𝕜 a, ← algebraMap_smul 𝕜 b] at hf
  rw [hact, hf]
  simp only [map_add, map_sub, LinearEquiv.map_smulₛₗ, LinearMap.adjoint_one,
    Z.starProjection_isSymmetric.adjoint_eq]
  rcases eq_or_ne (algebraMap 𝔬 𝕜 a) (algebraMap 𝔬 𝕜 b) with hab | hab
  · rw [hab, ← smul_add, add_sub_cancel]
    exact smul_mem _ _ h1
  -- otherwise `pr_Z = (a - b)⁻¹ • (f - b • 1)` lies in the span
  have hP : (Z.starProjection : Module.End 𝕜 V) =
      (algebraMap 𝔬 𝕜 a - algebraMap 𝔬 𝕜 b)⁻¹ • ((f : Module.End 𝕜 V) - algebraMap 𝔬 𝕜 b • 1) := by
    rw [hf, eq_inv_smul_iff₀ (sub_ne_zero.2 hab)]
    module
  have hPmem : (Z.starProjection : Module.End 𝕜 V) ∈
      span 𝕜 (Set.range (Module.toModuleEnd 𝕜 (S := Z.starProjectionAlgebra L) V)) := by
    rw [hP]
    exact smul_mem _ _ (sub_mem (subset_span ⟨f, hact f⟩) (smul_mem _ _ h1))
  exact add_mem (smul_mem _ _ hPmem) (smul_mem _ _ (sub_mem h1 hPmem))

end Adjoint

section Eigenspace

variable {𝔬 𝕜 V : Type*} [CommRing 𝔬] [RCLike 𝕜] [Algebra 𝔬 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [Module 𝔬 V] [IsScalarTower 𝔬 𝕜 V]
  {Z : Submodule 𝕜 V} [Z.HasOrthogonalProjection] {L : Submodule 𝔬 V}

/-- `δ • (1 - pr_Z)` sends `x` to `δ • (x - pr_Z x)`. -/
private theorem smul_one_sub_starProjection_apply (δ : 𝔬) (x : V) :
    (δ • (1 - (Z.starProjection : Module.End 𝕜 V))) x = δ • (x - Z.starProjection x) := by
  rw [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    ContinuousLinearMap.coe_coe]

/-- For `Z ≠ 0` and `𝔬 → 𝕜` injective, if `δ • (1 - pr_Z) ∈ ℋ_Z` for a nonzero `δ ∈ 𝔬`, the joint
eigenspace of `aug_Z`, the vectors `y` with `h y = aug_Z h • y` for every `h ∈ ℋ_Z`, is `Z`. -/
theorem jointEigenspace_starProjectionAugmentation_of_smul_one_sub_mem [FaithfulSMul 𝔬 𝕜]
    (hZ : Z ≠ ⊥) {δ : 𝔬} (hδ : δ ≠ 0)
    (hmem : δ • (1 - (Z.starProjection : Module.End 𝕜 V)) ∈ Z.starProjectionAlgebra L) :
    (Z.starProjectionAugmentation L hZ).jointEigenspace 𝕜 V = Z := by
  ext y
  rw [AlgHom.mem_jointEigenspace]
  refine ⟨fun hy => ?_, fun hy f => ?_⟩
  · have h0 := hy ⟨_, hmem⟩
    rw [starProjectionAugmentation_apply hZ ⟨_, hmem⟩ (a := 0) (b := δ)
      (by rw [zero_smul, zero_add]), zero_smul, Subalgebra.smul_def, Module.End.smul_def,
      smul_one_sub_starProjection_apply, ← algebraMap_smul 𝕜] at h0
    rw [← starProjection_eq_self_iff, eq_comm, ← sub_eq_zero]
    exact (smul_eq_zero.1 h0).resolve_left
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝔬 𝕜)).2 hδ)
  · obtain ⟨-, a, b, hf⟩ := mem_starProjectionAlgebra_iff.1 f.property
    rw [Subalgebra.smul_def, starProjectionAugmentation_apply hZ f hf, hf]
    simp [starProjection_eq_self_iff.2 hy]

variable [IsFractionRing 𝔬 𝕜]

/-- For `𝔬` with fraction field `𝕜` and a finitely generated `L` spanning `V`, some nonzero
`δ ∈ 𝔬` has `δ • pr_Z ∈ ℋ_Z` and `δ • (1 - pr_Z) ∈ ℋ_Z`. -/
theorem exists_smul_starProjection_mem_starProjectionAlgebra (hfg : L.FG)
    (hL : span 𝕜 (L : Set V) = ⊤) : ∃ δ : 𝔬, δ ≠ 0 ∧
      δ • (Z.starProjection : Module.End 𝕜 V) ∈ Z.starProjectionAlgebra L ∧
      δ • (1 - (Z.starProjection : Module.End 𝕜 V)) ∈ Z.starProjectionAlgebra L := by
  -- clearing denominators: `δ • pr_Z` maps the finitely generated `pr_Z(L)` into `L`
  obtain ⟨δ, hδ, h⟩ := IsLattice.exists_ne_zero_forall_smul_mem 𝕜 L hL
    (hfg.map ((Z.starProjection : Module.End 𝕜 V).restrictScalars 𝔬))
  have hsub : δ • (1 - (Z.starProjection : Module.End 𝕜 V)) ∈ Z.starProjectionAlgebra L := by
    refine mem_starProjectionAlgebra_iff.2
      ⟨fun x hx => ?_, 0, δ, by rw [zero_smul, zero_add]⟩
    have hPx := h _ (mem_map_of_mem hx)
    rw [LinearMap.restrictScalars_apply] at hPx
    rw [smul_one_sub_starProjection_apply, smul_sub]
    exact sub_mem (L.smul_mem δ hx) hPx
  refine ⟨δ, hδ, ?_, hsub⟩
  have hP : δ • (Z.starProjection : Module.End 𝕜 V) =
      algebraMap 𝔬 _ δ - δ • (1 - (Z.starProjection : Module.End 𝕜 V)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, sub_sub_cancel]
  rw [hP]
  exact sub_mem (Subalgebra.algebraMap_mem _ δ) hsub

/-- For `Z ≠ 0`, `𝔬` with fraction field `𝕜` and a finitely generated `L` spanning `V`, the joint
eigenspace of `aug_Z`, the vectors `y` with `h y = aug_Z h • y` for every `h ∈ ℋ_Z`, is `Z`. -/
theorem jointEigenspace_starProjectionAugmentation (hZ : Z ≠ ⊥) (hfg : L.FG)
    (hL : span 𝕜 (L : Set V) = ⊤) :
    (Z.starProjectionAugmentation L hZ).jointEigenspace 𝕜 V = Z := by
  obtain ⟨δ, hδ, -, hmem⟩ := exists_smul_starProjection_mem_starProjectionAlgebra (Z := Z) hfg hL
  exact jointEigenspace_starProjectionAugmentation_of_smul_one_sub_mem hZ hδ hmem

end Eigenspace

end Submodule
