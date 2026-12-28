/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Rescaling the roots of a root pairing

Let `P` be a root pairing and `c` a family of units of the coefficient ring, one for each root,
that is invariant under the reflections: `c (sᵢ j) = c j`. Replacing each root `αᵢ` by `cᵢ αᵢ` and
each coroot `αᵢ^∨` by `cᵢ⁻¹ αᵢ^∨` gives a new root pairing `P.rescale c` on the same weight and
coweight spaces, with the same perfect pairing, the same reflections and the same permutations of
the root indices. The pairing `⟨αᵢ, αⱼ^∨⟩` becomes `cᵢ cⱼ⁻¹ ⟨αᵢ, αⱼ^∨⟩`.

The invariance of `c` is what makes the rescaled roots stable under the reflections, and two
injectivity hypotheses ask that distinct indices keep distinct roots and coroots. These cannot be
dropped: in the non-reduced root system `BC₁` with roots `±α, ±2α`, the invariant family with
`c = 2` on `±α` and `c = 1` on `±2α` sends `α` and `2α` to the same vector `2α`. For a reduced
root pairing over a field of characteristic other than `2`, the root condition holds for every
invariant family (`RootPairing.injective_smul_root`). The coroot condition is the root condition
for `P.flip` and `c⁻¹`, so it also holds when `P.flip` is reduced, for instance when `ι` is finite
and the characteristic is zero (`RootPairing.instFlipIsReduced`).

This is the construction behind the level-`ℓ` pairing of a root datum at a root of unity, whose
roots are the coroots `β^∨` scaled by `1/ℓ_β`.

## Main definitions

* `RootPairing.rescale`: the root pairing with roots `cᵢ αᵢ` and coroots `cᵢ⁻¹ αᵢ^∨`.

## Main results

* `RootPairing.pairing_rescale`: the rescaled pairing is `cᵢ cⱼ⁻¹ ⟨αᵢ, αⱼ^∨⟩`.
* `RootPairing.reflection_rescale`, `RootPairing.coreflection_rescale`: rescaling does not change
  the reflections.
* `RootPairing.instRescaleIsRootSystem`: a rescaling of a root system is a root system.
* `RootPairing.instRescaleIsReduced`: a rescaling of a reduced root pairing is reduced.
* `RootPairing.instRescaleIsIrreducible`: a rescaling of an irreducible root pairing is
  irreducible.
-/

public section

open Function Module

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- **Rescaling the roots of a root pairing**: for a reflection-invariant family `c` of units, the
root pairing with roots `cᵢ αᵢ` and coroots `cᵢ⁻¹ αᵢ^∨`, the same perfect pairing and the same
permutations of the root indices. -/
def rescale (c : ι → Rˣ) (hc : ∀ i j, c (P.reflectionPerm i j) = c j)
    (hroot : Injective fun i ↦ (c i : R) • P.root i)
    (hcoroot : Injective fun i ↦ ((c i)⁻¹ : Rˣ) • P.coroot i) : RootPairing ι R M N where
  toLinearMap := P.toLinearMap
  isPerfPair_toLinearMap := P.isPerfPair_toLinearMap
  root := ⟨_, hroot⟩
  coroot := ⟨_, hcoroot⟩
  root_coroot_two i := by
    simp only [Embedding.coeFn_mk, map_smul, LinearMap.smul_apply, Units.smul_def,
      P.root_coroot_two, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by
    simp only [Embedding.coeFn_mk, hc, map_smul, LinearMap.smul_apply, Units.smul_def,
      smul_eq_mul, smul_smul, P.root_coroot_eq_pairing]
    rw [← P.reflectionPerm_root i j, P.root_coroot_eq_pairing, smul_sub, smul_smul]
    congr 2
    linear_combination ((c j : R) * P.pairing j i) * (c i).inv_mul
  reflectionPerm_coroot i j := by
    simp only [Embedding.coeFn_mk, hc, map_smul, LinearMap.smul_apply, Units.smul_def,
      smul_eq_mul, smul_smul, P.root_coroot_eq_pairing]
    rw [← P.reflectionPerm_coroot i j, P.root_coroot_eq_pairing, smul_sub, smul_smul]
    congr 2
    linear_combination (((c j)⁻¹ : Rˣ) * P.pairing i j : R) * (c i).mul_inv

variable {c : ι → Rˣ} (hc : ∀ i j, c (P.reflectionPerm i j) = c j)
  (hroot : Injective fun i ↦ (c i : R) • P.root i)
  (hcoroot : Injective fun i ↦ ((c i)⁻¹ : Rˣ) • P.coroot i)

@[simp]
theorem rescale_toLinearMap : (P.rescale c hc hroot hcoroot).toLinearMap = P.toLinearMap :=
  (rfl)

@[simp]
theorem rescale_root (i : ι) : (P.rescale c hc hroot hcoroot).root i = (c i : R) • P.root i :=
  (rfl)

@[simp]
theorem rescale_coroot (i : ι) :
    (P.rescale c hc hroot hcoroot).coroot i = ((c i)⁻¹ : Rˣ) • P.coroot i :=
  (rfl)

@[simp]
theorem rescale_reflectionPerm (i : ι) :
    (P.rescale c hc hroot hcoroot).reflectionPerm i = P.reflectionPerm i :=
  (rfl)

/-- The rescaled pairing `⟨cᵢ αᵢ, cⱼ⁻¹ αⱼ^∨⟩ = cᵢ cⱼ⁻¹ ⟨αᵢ, αⱼ^∨⟩`. -/
@[simp]
theorem pairing_rescale (i j : ι) :
    (P.rescale c hc hroot hcoroot).pairing i j = c i * ((c j)⁻¹ : Rˣ) * P.pairing i j := by
  simp only [← root_coroot_eq_pairing, rescale_toLinearMap, rescale_root, rescale_coroot,
    map_smul, LinearMap.smul_apply, Units.smul_def, smul_eq_mul]
  ring

/-- Rescaling does not change the reflections. -/
@[simp]
theorem reflection_rescale (i : ι) :
    (P.rescale c hc hroot hcoroot).reflection i = P.reflection i := by
  ext x
  simp only [reflection_apply, rescale_root, rescale_coroot, LinearMap.flip_apply,
    rescale_toLinearMap, map_smul, Units.smul_def, smul_eq_mul, smul_smul]
  rw [mul_right_comm, Units.inv_mul, one_mul]

/-- Rescaling does not change the coreflections. -/
@[simp]
theorem coreflection_rescale (i : ι) :
    (P.rescale c hc hroot hcoroot).coreflection i = P.coreflection i := by
  ext x
  simp only [coreflection_apply, root', rescale_root, rescale_coroot, rescale_toLinearMap,
    map_smul, LinearMap.smul_apply, Units.smul_def, smul_eq_mul, smul_smul]
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- Rescaling does not change the span of the roots. -/
@[simp]
theorem rootSpan_rescale : (P.rescale c hc hroot hcoroot).rootSpan R = P.rootSpan R := by
  apply le_antisymm <;> rw [rootSpan, rootSpan, Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
  · rw [rescale_root]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, ← Submodule.smul_mem_iff' _ (c i)]
    exact Submodule.subset_span ⟨i, by rw [rescale_root, Units.smul_def]⟩

/-- Rescaling does not change the span of the coroots. -/
@[simp]
theorem corootSpan_rescale : (P.rescale c hc hroot hcoroot).corootSpan R = P.corootSpan R := by
  apply le_antisymm <;> rw [corootSpan, corootSpan, Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
  · rw [rescale_coroot]
    exact Submodule.smul_mem_iff' _ _ |>.mpr (Submodule.subset_span ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, ← Submodule.smul_mem_iff' _ (c i)⁻¹]
    exact Submodule.subset_span ⟨i, rescale_coroot P hc hroot hcoroot i⟩

/-- **A rescaling of a root system is a root system.** -/
instance instRescaleIsRootSystem [P.IsRootSystem] :
    (P.rescale c hc hroot hcoroot).IsRootSystem where
  span_root_eq_top := (P.rootSpan_rescale hc hroot hcoroot).trans IsRootSystem.span_root_eq_top
  span_coroot_eq_top :=
    (P.corootSpan_rescale hc hroot hcoroot).trans IsRootSystem.span_coroot_eq_top

/-- **A rescaling of a reduced root pairing is reduced.** -/
instance instRescaleIsReduced [P.IsReduced] : (P.rescale c hc hroot hcoroot).IsReduced := by
  -- proportional rescaled roots come from proportional roots, which are equal or opposite, and
  -- `c` takes the same value on a root and on its negative
  refine ⟨fun i j h ↦ ?_⟩
  have hdep : ¬ LinearIndependent R ![P.root i, P.root j] := by
    intro hli
    refine h ?_
    have := hli.units_smul ![c i, c j]
    convert this using 1
    ext k
    fin_cases k <;> simp [Units.smul_def]
  rcases IsReduced.eq_or_eq_neg i j hdep with hij | hij
  · left
    obtain rfl := P.root.injective hij
    rfl
  · right
    obtain rfl := (P.root_eq_neg_iff).mp hij
    simp [hc, smul_neg]

/-- **A rescaling of an irreducible root pairing is irreducible**: it has the same reflections
and coreflections. -/
instance instRescaleIsIrreducible [P.IsIrreducible] :
    (P.rescale c hc hroot hcoroot).IsIrreducible where
  nontrivial := IsIrreducible.nontrivial P
  nontrivial' := IsIrreducible.nontrivial' P
  eq_top_of_invtSubmodule_reflection q hq :=
    IsIrreducible.eq_top_of_invtSubmodule_reflection (P := P) q (by simpa using hq)
  eq_top_of_invtSubmodule_coreflection q hq :=
    IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := P) q (by simpa using hq)

/-- For a reduced root pairing over a field of characteristic other than `2`, every
reflection-invariant family of units keeps distinct roots distinct. -/
theorem injective_smul_root {K M N : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [P.IsReduced] {c : ι → Kˣ}
    (hc : ∀ i j, c (P.reflectionPerm i j) = c j) :
    Injective fun i ↦ (c i : K) • P.root i := by
  -- proportional roots are equal or opposite, and `c` agrees on a root and its negative
  intro i j h
  simp only at h
  have hdep : ¬ LinearIndependent K ![P.root i, P.root j] := by
    rw [LinearIndependent.pair_iff]
    push Not
    exact ⟨c i, -c j, by rw [h, neg_smul, add_neg_cancel], by simp⟩
  rcases IsReduced.eq_or_eq_neg i j hdep with hij | hij
  · exact P.root.injective hij
  · obtain rfl := (P.root_eq_neg_iff).mp hij
    rw [hc, root_reflectionPerm, reflection_apply_self, smul_neg, neg_eq_iff_add_eq_zero,
      ← two_smul K, smul_smul, smul_eq_zero] at h
    simp only [mul_eq_zero, Units.ne_zero, or_false, P.ne_zero] at h
    exact absurd h two_ne_zero

end RootPairing
