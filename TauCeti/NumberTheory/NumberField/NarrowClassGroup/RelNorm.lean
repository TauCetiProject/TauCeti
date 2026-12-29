/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.TotallyComplex
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.DegreeOne

/-!
# Relative norms of narrow ideal classes

Relative norms preserve total positivity of nonzero elements. At a real place of the base,
each real place above it contributes a positive factor and each complex place contributes
a squared absolute value.
Thus the fractional ideal norm descends to narrow classes.

For a totally complex source, `ClassGroup.relNormToNarrow` takes ordinary ideal classes to
narrow classes of the base. This includes the norm from a CM field to its totally real
subfield in Andreatta, Goren, Howard and Madapusi Pera, *Faltings heights of abelian
varieties with complex multiplication*, (9.5.4). Over `ℚ` the target is trivial, so this norm
is surjective for every totally complex source (`ClassGroup.relNormToNarrow_rat_surjective`).
-/

public section

open scoped NumberField nonZeroDivisors
open NumberField

noncomputable section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

namespace NumberField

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

@[simp]
theorem relNorm_mkPrincipal (x : Lˣ) :
    relNorm K (mkPrincipal x) = mkPrincipal (Units.map (Algebra.norm K : L →* K) x) := by
  rw [mkPrincipal_apply, relNorm_mk, FractionalIdeal.relNorm_toPrincipalIdeal, mkPrincipal_apply]

/-- Narrow class norms are transitive in a tower of number fields. -/
@[simp]
theorem relNorm_relNorm (M : Type*) [Field M] [NumberField M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] (c : NarrowClassGroup L) :
    relNorm K (relNorm M c) = relNorm K c := by
  obtain ⟨I, rfl⟩ := mk_surjective c
  rw [relNorm_mk, relNorm_mk, FractionalIdeal.relNorm_relNorm, relNorm_mk]

/-- Forgetting positivity commutes with the relative norm. -/
@[simp]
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
theorem relNormToNarrow_toClassGroup (c : NarrowClassGroup L) :
    relNormToNarrow K (NarrowClassGroup.toClassGroup c) = NarrowClassGroup.relNorm K c := by
  rw [relNormToNarrow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← NarrowClassGroup.toClassGroupEquiv_apply, MulEquiv.symm_apply_apply]

@[simp]
theorem toClassGroup_relNormToNarrow (c : ClassGroup (𝓞 L)) :
    NarrowClassGroup.toClassGroup (relNormToNarrow K c) = ClassGroup.relNorm (𝓞 K) c := by
  obtain ⟨d, rfl⟩ := NarrowClassGroup.toClassGroup_surjective c
  rw [relNormToNarrow_toClassGroup, NarrowClassGroup.toClassGroup_relNorm]

variable (M : Type*) [Field M] [NumberField M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

/-- A narrow norm after an ordinary-to-narrow norm is the direct norm. -/
@[simp]
theorem relNorm_relNormToNarrow (c : ClassGroup (𝓞 L)) :
    NarrowClassGroup.relNorm K (relNormToNarrow M c) = relNormToNarrow K c := by
  obtain ⟨d, rfl⟩ := NarrowClassGroup.toClassGroup_surjective c
  rw [relNormToNarrow_toClassGroup, NarrowClassGroup.relNorm_relNorm,
    relNormToNarrow_toClassGroup]

omit [IsTotallyComplex L] in
/-- When the intermediate field is totally complex, the first norm can use ordinary classes. -/
@[simp]
theorem relNormToNarrow_relNorm [IsTotallyComplex M] (c : ClassGroup (𝓞 L)) :
    letI := isTotallyComplex_of_algebra M L
    relNormToNarrow K (relNorm (𝓞 M) c) = relNormToNarrow K c := by
  have := isTotallyComplex_of_algebra M L
  rw [← toClassGroup_relNormToNarrow M, relNormToNarrow_toClassGroup, relNorm_relNormToNarrow]

@[simp]
theorem relNormToNarrow_mk (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    relNormToNarrow K (mk L I) = NarrowClassGroup.mk (FractionalIdeal.relNorm (𝓞 K) K I) := by
  rw [← NarrowClassGroup.toClassGroup_mk, relNormToNarrow_toClassGroup,
    NarrowClassGroup.relNorm_mk]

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

variable (L) in
/-- For every totally complex number field, in particular every imaginary quadratic field,
the norm on ideal classes surjects onto the narrow class group of the rationals. -/
theorem relNormToNarrow_rat_surjective : Function.Surjective (relNormToNarrow ℚ (L := L)) :=
  Function.surjective_to_subsingleton _

end ClassGroup
