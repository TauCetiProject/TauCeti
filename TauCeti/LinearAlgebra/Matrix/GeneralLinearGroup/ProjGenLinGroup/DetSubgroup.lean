/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Matrices with determinant in a subgroup, as a central extension of `PGL`

For a commutative ring `R`, a finite index type `ι` with `r = |ι|` and a subgroup `D ⊆ Rˣ`, let
`G_D = {A ∈ GL_ι(R) | det A ∈ D}` (`TauCeti.detSubgroup ι D`). The projection
`G_D → PGL_ι(R)` (`TauCeti.detSubgroupToPGL`) has kernel the scalar matrices `ζ` with
`ζ ^ r ∈ D`, the group `μ_D` (`TauCeti.detSubgroupKernel ι D`), and `μ_D` is central in `G_D`.
Two lifts of a homomorphism `G →* PGL_ι(R)` to `G_D` therefore differ by multiplication by a
unique homomorphism `G →* μ_D` (`TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`).
When every unit of `R` has an `n`-th root for each `n ≠ 0` (`RootableBy Rˣ ℕ`, for instance over
an algebraically closed field) the projection is surjective, since every matrix can be rescaled to
determinant one. So, for `ι` nonempty, `1 → μ_D → G_D → PGL_ι(R) → 1` is a central extension
(`TauCeti.detSubgroupExtension ι D`). When `R` is a domain (for instance a field such as `ℂ`) and
`D` is finite, the kernel `μ_D` is finite, since each `ζ ^ r = d` has at most `r` solutions, so
this is a finite central isogeny onto `PGL_ι(R)`.

## Main definitions

* `TauCeti.detSubgroup ι D`: the matrices whose determinant lies in `D`.
* `TauCeti.detSubgroupKernel ι D`: the units `ζ` with `ζ ^ |ι| ∈ D`.
* `TauCeti.detSubgroupToPGL ι D`: the projection `G_D →* PGL_ι(R)`.
* `TauCeti.detSubgroupExtension ι D`: the central extension `1 → μ_D → G_D → PGL_ι(R) → 1`.

## Main results

* `TauCeti.detSubgroupToPGL_surjective`: the projection is surjective when the units of `R` have
  all roots.
* `TauCeti.ker_detSubgroupToPGL`: its kernel consists of the scalar matrices in `μ_D`.
* `TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`: two lifts differ by a unique
  homomorphism to `μ_D`.
-/

public section

namespace TauCeti

open Matrix
open scoped MatrixGroups

section Subgroups

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (D : Subgroup Rˣ)

/-- The group `G_D` of invertible matrices whose determinant lies in `D`. -/
def detSubgroup : Subgroup (GL ι R) :=
  D.comap GeneralLinearGroup.det

@[simp]
theorem mem_detSubgroup {A : GL ι R} : A ∈ detSubgroup ι D ↔ GeneralLinearGroup.det A ∈ D :=
  Iff.rfl

/-- The group `μ_D` of units `ζ` with `ζ ^ |ι| ∈ D`: the scalars in `detSubgroup ι D`. -/
def detSubgroupKernel : Subgroup Rˣ :=
  D.comap (powMonoidHom (Fintype.card ι))

omit [DecidableEq ι] in
@[simp]
theorem mem_detSubgroupKernel {ζ : Rˣ} : ζ ∈ detSubgroupKernel ι D ↔ ζ ^ Fintype.card ι ∈ D :=
  Iff.rfl

/-- The inclusion of `μ_D` into `G_D` as scalar matrices. -/
def detSubgroupKernelToDetSubgroup : detSubgroupKernel ι D →* detSubgroup ι D :=
  ((GeneralLinearGroup.scalar ι).comp (detSubgroupKernel ι D).subtype).codRestrict _ fun ζ => by
    rw [MonoidHom.comp_apply, mem_detSubgroup, GeneralLinearGroup.det_scalar]
    exact ζ.property

@[simp]
theorem coe_detSubgroupKernelToDetSubgroup (ζ : detSubgroupKernel ι D) :
    (detSubgroupKernelToDetSubgroup ι D ζ : GL ι R) = GeneralLinearGroup.scalar ι (ζ : Rˣ) :=
  (rfl)

theorem detSubgroupKernelToDetSubgroup_injective [Nonempty ι] :
    Function.Injective (detSubgroupKernelToDetSubgroup ι D) := fun _ _ h =>
  Subtype.ext (GeneralLinearGroup.scalar_injective
    (congrArg (fun A : detSubgroup ι D => (A : GL ι R)) h))

/-- The projection `G_D →* PGL_ι(R)`. -/
def detSubgroupToPGL : detSubgroup ι D →* PGL(ι, R) :=
  ProjGenLinGroup.mk.comp (detSubgroup ι D).subtype

@[simp]
theorem detSubgroupToPGL_apply (A : detSubgroup ι D) :
    detSubgroupToPGL ι D A = ProjGenLinGroup.mk (A : GL ι R) :=
  (rfl)

/-- **The kernel of `G_D → PGL_ι(R)` is `μ_D`**, embedded as scalar matrices. -/
theorem ker_detSubgroupToPGL :
    (detSubgroupToPGL ι D).ker = (detSubgroupKernelToDetSubgroup ι D).range := by
  ext A
  rw [MonoidHom.mem_ker, detSubgroupToPGL_apply, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨ζ, hζ⟩
    refine ⟨⟨ζ, ?_⟩, Subtype.ext hζ⟩
    have := (mem_detSubgroup ι D).1 A.property
    rwa [← hζ, GeneralLinearGroup.det_scalar] at this
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ, rfl⟩

/-- `μ_D` is central in `G_D`. -/
theorem range_detSubgroupKernelToDetSubgroup_le_center :
    (detSubgroupKernelToDetSubgroup ι D).range ≤ Subgroup.center (detSubgroup ι D) := by
  rintro _ ⟨ζ, rfl⟩
  refine Subgroup.mem_center_iff.2 fun A => Subtype.ext ?_
  exact (GeneralLinearGroup.scalar_commute (ζ : Rˣ) (A : GL ι R)).symm

/-- **Two lifts of `q : G →* PGL_ι(R)` to `G_D` differ by a unique homomorphism to `μ_D`**: if
`ρ₁` and `ρ₂` both lift `q`, there is exactly one `χ : G →* μ_D` with `ρ₂ g = χ g · ρ₁ g`. -/
theorem existsUnique_monoidHom_of_lifts_detSubgroupToPGL [Nonempty ι] {G : Type*} [Group G]
    {q : G →* PGL(ι, R)} {ρ₁ ρ₂ : G →* detSubgroup ι D}
    (h₁ : (detSubgroupToPGL ι D).comp ρ₁ = q) (h₂ : (detSubgroupToPGL ι D).comp ρ₂ = q) :
    ∃! χ : G →* detSubgroupKernel ι D,
      ∀ g, (ρ₂ g : GL ι R) = GeneralLinearGroup.scalar ι (χ g : Rˣ) * ρ₁ g := by
  obtain ⟨χ, hχ, huniq⟩ := MonoidHom.existsUnique_eq_mul_of_comp_eq
    (detSubgroupKernelToDetSubgroup_injective ι D)
    (range_detSubgroupKernelToDetSubgroup_le_center ι D) (ker_detSubgroupToPGL ι D)
    (h₁.trans h₂.symm)
  refine ⟨χ, fun g => congrArg Subtype.val (hχ g), fun χ' hχ' => huniq χ' fun g => ?_⟩
  exact Subtype.ext (hχ' g)

end Subgroups

section Rootable

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [RootableBy Rˣ ℕ]
  (D : Subgroup Rˣ)

/-- **The projection `G_D → PGL_ι(R)` is surjective** when every unit of `R` has all roots, for
instance over an algebraically closed field. -/
theorem detSubgroupToPGL_surjective :
    Function.Surjective (detSubgroupToPGL ι D) := by
  intro x
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have : Subsingleton PGL(ι, R) := ProjGenLinGroup.mk_surjective.subsingleton
    exact ⟨1, Subsingleton.elim _ _⟩
  | inr _ =>
    -- Every unit of `R` has a `|ι|`-th root, so `PSL → PGL` is onto: every class has a
    -- representative of determinant one.
    obtain ⟨y, rfl⟩ := ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
      (RootableBy.surjective_pow Rˣ ℕ Fintype.card_ne_zero) x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨⟨SpecialLinearGroup.toGL g, by simp [D.one_mem]⟩, ?_⟩
    rw [detSubgroupToPGL_apply, ProjectiveSpecialLinearGroup.toPGL_mk]

/-- **The central extension `1 → μ_D → G_D → PGL_ι(R) → 1`**, when every unit of `R` has all
roots and `ι` is nonempty. When `R` is a domain and `D` is finite it is a finite central
isogeny. -/
noncomputable def detSubgroupExtension [Nonempty ι] :
    GroupExtension (detSubgroupKernel ι D) (detSubgroup ι D) PGL(ι, R) where
  inl := detSubgroupKernelToDetSubgroup ι D
  rightHom := detSubgroupToPGL ι D
  inl_injective := detSubgroupKernelToDetSubgroup_injective ι D
  range_inl_eq_ker_rightHom := (ker_detSubgroupToPGL ι D).symm
  rightHom_surjective := detSubgroupToPGL_surjective ι D

@[simp]
theorem detSubgroupExtension_inl [Nonempty ι] :
    (detSubgroupExtension ι D).inl = detSubgroupKernelToDetSubgroup ι D :=
  (rfl)

@[simp]
theorem detSubgroupExtension_rightHom [Nonempty ι] :
    (detSubgroupExtension ι D).rightHom = detSubgroupToPGL ι D :=
  (rfl)

theorem range_detSubgroupExtension_inl_le_center [Nonempty ι] :
    (detSubgroupExtension ι D).inl.range ≤ Subgroup.center (detSubgroup ι D) :=
  range_detSubgroupKernelToDetSubgroup_le_center ι D

end Rootable

end TauCeti
