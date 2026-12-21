/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.TotallyComplex
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm

/-!
# Relative norms of narrow ideal classes

The norm preserves total positivity. At a real place of the base, each real place above it
contributes a positive factor and each complex place contributes a squared absolute value.
Thus the fractional ideal norm descends to narrow classes.

For a totally complex source, `ClassGroup.relNormToNarrow` takes ordinary ideal classes to
narrow classes of the base. This includes the norm from a CM field to its totally real
subfield in Andreatta, Goren, Howard and Madapusi Pera, *Faltings heights of abelian
varieties with complex multiplication*, (9.5.4).
-/

public section

open scoped NumberField nonZeroDivisors
open NumberField

noncomputable section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

namespace NumberField

open InfinitePlace InfinitePlace.Completion
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- The relative norm of a nonzero totally positive element is totally positive.
Nonvanishing matters when the top field has no real places. -/
theorem IsTotallyPositive.norm (K : Type*) [Field K] [Algebra K L] {x : L}
    (hx : IsTotallyPositive x) (hx₀ : x ≠ 0) : IsTotallyPositive (Algebra.norm K x) := by
  classical
  refine isTotallyPositive_iff.mpr fun v hv ↦ ?_
  rw [← extensionEmbeddingOfIsReal_algebraMap,
    TauCeti.GlobalNumberFields.algebraMap_norm_eq_prod_norm_infiniteCompletion L v, map_prod]
  refine Finset.prod_pos fun w _ ↦ ?_
  have : w.val.LiesOver v := w.property
  by_cases hw : w.val.IsReal
  · rw [extensionEmbeddingOfIsReal_norm_of_isReal hv hw, extensionEmbeddingOfIsReal_algebraMap]
    exact isTotallyPositive_iff.mp hx _ hw
  · have hr : w.val.IsRamified K := isRamified_iff.mpr
      ⟨not_isReal_iff_isComplex.mp hw, (LiesOver.comap_eq w.val v).symm ▸ hv⟩
    rw [extensionEmbeddingOfIsReal_norm_of_isRamified hr hv]
    exact Complex.normSq_pos.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr hx₀))

namespace NarrowClassGroup

variable (K) [NumberField K]

/-- The relative ideal norm on narrow classes. -/
def relNorm : NarrowClassGroup L →* NarrowClassGroup K :=
  lift (mk.comp (FractionalIdeal.relNorm (𝓞 K) K)) <| by
    intro I hI
    obtain ⟨x, hx, rfl⟩ := mem_narrowPrincipalSubgroup.mp hI
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, FractionalIdeal.relNorm_toPrincipalIdeal,
      mk_eq_one_iff, mem_narrowPrincipalSubgroup]
    exact ⟨_, hx.norm K x.ne_zero, rfl⟩

@[simp]
theorem relNorm_mk (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    relNorm K (mk I) = mk (FractionalIdeal.relNorm (𝓞 K) K I) :=
  lift_mk _ _ I

@[simp]
theorem relNorm_mk0 (I : (Ideal (𝓞 L))⁰) :
    relNorm K (mk0 I) = mk0 (Ideal.relNorm0 (𝓞 K) I) := by
  rw [← mk_mk0, relNorm_mk, FractionalIdeal.relNorm_mk0, mk_mk0]

/-- Forgetting positivity commutes with the relative norm. -/
theorem toClassGroup_relNorm (c : NarrowClassGroup L) :
    toClassGroup (relNorm K c) = ClassGroup.relNorm (𝓞 K) (toClassGroup c) := by
  obtain ⟨I, rfl⟩ := mk_surjective c
  rw [relNorm_mk, toClassGroup_mk, toClassGroup_mk, ClassGroup.relNorm_mk (K := K)]

end NarrowClassGroup
end NumberField

namespace ClassGroup

variable (K) [NumberField K] [IsTotallyComplex L]

/-- The norm from ordinary ideal classes of a totally complex field to narrow classes. -/
def relNormToNarrow : ClassGroup (𝓞 L) →* NarrowClassGroup K :=
  (NarrowClassGroup.relNorm K).comp NarrowClassGroup.toClassGroupEquiv.symm.toMonoidHom

@[simp]
theorem relNormToNarrow_mk (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    relNormToNarrow K (mk L I) = NarrowClassGroup.mk (FractionalIdeal.relNorm (𝓞 K) K I) := by
  rw [relNormToNarrow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← NarrowClassGroup.toClassGroup_mk, ← NarrowClassGroup.toClassGroupEquiv_apply,
    MulEquiv.symm_apply_apply, NarrowClassGroup.relNorm_mk]

@[simp]
theorem relNormToNarrow_mk0 (I : (Ideal (𝓞 L))⁰) :
    relNormToNarrow K (mk0 I) = NarrowClassGroup.mk0 (Ideal.relNorm0 (𝓞 K) I) := by
  rw [← mk_mk0 L, relNormToNarrow_mk, FractionalIdeal.relNorm_mk0, NarrowClassGroup.mk_mk0]

/-- Ordinary and narrow classes give the same norm image for a totally complex source. -/
@[simp]
theorem range_relNormToNarrow :
    (relNormToNarrow K (L := L)).range = (NarrowClassGroup.relNorm K (L := L)).range := by
  rw [relNormToNarrow, MonoidHom.range_comp_of_surjective _ _
    NarrowClassGroup.toClassGroupEquiv.symm.surjective]

end ClassGroup
