/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
public import TauCeti.RepresentationTheory.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Basic

/-!
# The Hecke modules of automorphic forms of a given level

Let `G` be a real Lie group and `D` a topological group, for instance the archimedean and the finite
adelic points of a reductive group, and let `Γ` be a subgroup of `G × D`, for instance the rational
points. Let `J` be a subgroup of `D` and `Δ` a submonoid of `D` such that `(J, Δ)` is a Hecke pair.
The Hecke ring `𝕋 Δ J ℂ` acts on the smooth functions of level `J` on `G × D`: a double coset
`J g J = ⊔ᵢ tᵢ J` sends `f` to `(x, s) ↦ ∑ᵢ f (x, s tᵢ)`. This file proves that the automorphic
forms, the cusp forms and the smooth automorphic forms of level `J` are submodules, so each of these
spaces is a module over the Hecke ring. Eigenvectors in them are the Hecke eigenforms of level `J`.

The conditions on the height are that it is at least `1` and that its right translates by the
elements of `Δ` have moderate growth in the height. Every `TauCeti.GroupHeight` satisfies them, by
`TauCeti.GroupHeight.one_le` and `TauCeti.GroupHeight.isBigO_rpow_comp_mul_right`.

Under these conditions the operators `HeckeCosetModule.invariantsActionLinearMap` from level `J₂` to
level `J₁` preserve these spaces too, if `J₁ ≤ Δ`.

## Main definitions

* `TauCeti.adelicSmoothFunctions.automorphicFormsHeckeSubmodule`,
  `TauCeti.adelicSmoothFunctions.cuspFormsHeckeSubmodule`,
  `TauCeti.adelicSmoothFunctions.smoothAutomorphicFormsHeckeSubmodule`: the forms of level `J` as
  submodules of the smooth functions of level `J` over the Hecke ring.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2–4.6.
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.4.
-/

public section

noncomputable section

open Representation
open scoped ContDiff HeckeCosetModule Manifold Pointwise TensorProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ} {h : ∀ x, 1 ≤ height x}
  {Δ : Submonoid D} {J J₁ J₂ : Subgroup D}

section General

variable [ContinuousConstSMul (ConjAct D) D]

/-- If `J₁ ≤ Δ`, the height is at least `1` and its right translates by `Δ` have moderate growth in
it, the operators of `HeckeCosetModule Δ J₁ J₂ ℂ` preserve automorphic forms. -/
theorem invariantsActionLinearMap_mem_automorphicForms (hJ : J₁.toSubmonoid ≤ Δ)
    (hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t)))
    (T : HeckeCosetModule Δ J₁ J₂ ℂ)
    {f : invariants ((finiteRightTranslate I G D).comp J₂.subtype)}
    (hf : f.val ∈ automorphicForms I Γ K h) :
    (HeckeCosetModule.invariantsActionLinearMap (finiteRightTranslate I G D) T f :
      adelicSmoothFunctions I G D) ∈ automorphicForms I Γ K h :=
  HeckeCosetModule.coe_invariantsActionLinearMap_mem hJ
    (fun t ht _ ↦ finiteRightTranslate_mem_automorphicForms (hΔ t ht)) T hf

/-- If `J₁ ≤ Δ`, the height is at least `1` and its right translates by `Δ` have moderate growth in
it, the operators of `HeckeCosetModule Δ J₁ J₂ ℂ` preserve smooth automorphic forms. -/
theorem invariantsActionLinearMap_mem_smoothAutomorphicForms (hJ : J₁.toSubmonoid ≤ Δ)
    (h : ∀ x, 1 ≤ height x) (hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t)))
    (T : HeckeCosetModule Δ J₁ J₂ ℂ)
    {f : invariants ((finiteRightTranslate I G D).comp J₂.subtype)}
    (hf : f.val ∈ smoothAutomorphicForms I height Γ) :
    (HeckeCosetModule.invariantsActionLinearMap (finiteRightTranslate I G D) T f :
      adelicSmoothFunctions I G D) ∈ smoothAutomorphicForms I height Γ :=
  HeckeCosetModule.coe_invariantsActionLinearMap_mem hJ
    (fun t ht _ ↦ finiteRightTranslate_mem_smoothAutomorphicForms h (hΔ t ht)) T hf

variable [IsHeckeTriple Δ J J]

variable (I Γ K J) in
/-- **The Hecke module of automorphic forms of level `J`**, as a submodule of the smooth functions
of level `J` over the Hecke ring `𝕋 Δ J ℂ`. The height is assumed to be at least `1` and to dominate
its right translates by `Δ`, up to a power. -/
def automorphicFormsHeckeSubmodule (h : ∀ x, 1 ≤ height x)
    (hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t))) :
    Submodule (𝕋 Δ J ℂ) (invariants ((finiteRightTranslate I G D).comp J.subtype)) :=
  HeckeCosetModule.invariantsSubmodule _ J (automorphicForms I Γ K h) fun t ht _ ↦
    finiteRightTranslate_mem_automorphicForms (hΔ t ht)

variable (I Γ J) in
/-- **The Hecke module of smooth automorphic forms of level `J`**, as a submodule of the smooth
functions of level `J` over the Hecke ring `𝕋 Δ J ℂ`. The height is assumed to be at least `1` and
to dominate its right translates by `Δ`, up to a power. -/
def smoothAutomorphicFormsHeckeSubmodule (h : ∀ x, 1 ≤ height x)
    (hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t))) :
    Submodule (𝕋 Δ J ℂ) (invariants ((finiteRightTranslate I G D).comp J.subtype)) :=
  HeckeCosetModule.invariantsSubmodule _ J (smoothAutomorphicForms I height Γ) fun t ht _ ↦
    finiteRightTranslate_mem_smoothAutomorphicForms h (hΔ t ht)

variable {hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t))}
  {f : invariants ((finiteRightTranslate I G D).comp J.subtype)}

@[simp]
theorem mem_automorphicFormsHeckeSubmodule :
    f ∈ automorphicFormsHeckeSubmodule I Γ K J h hΔ ↔ IsAutomorphicForm Γ K height f.val :=
  HeckeCosetModule.mem_invariantsSubmodule.trans mem_automorphicForms

@[simp]
theorem mem_smoothAutomorphicFormsHeckeSubmodule :
    f ∈ smoothAutomorphicFormsHeckeSubmodule I Γ J h hΔ ↔
      f.val ∈ smoothAutomorphicForms I height Γ :=
  HeckeCosetModule.mem_invariantsSubmodule

end General

section CuspForm

variable [IsTopologicalGroup G] [IsTopologicalGroup D]
  {ι : Type*} {N : ι → Subgroup (G × D)}
  [∀ i, LocallyCompactSpace (N i)] [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

/-- If `J₁ ≤ Δ`, the height is at least `1` and its right translates by `Δ` have moderate growth in
it, the operators of `HeckeCosetModule Δ J₁ J₂ ℂ` preserve cusp forms. -/
theorem invariantsActionLinearMap_mem_cuspForms (hJ : J₁.toSubmonoid ≤ Δ)
    (hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t)))
    (T : HeckeCosetModule Δ J₁ J₂ ℂ)
    {f : invariants ((finiteRightTranslate I G D).comp J₂.subtype)}
    (hf : f.val ∈ cuspForms I Γ K N h) :
    (HeckeCosetModule.invariantsActionLinearMap (finiteRightTranslate I G D) T f :
      adelicSmoothFunctions I G D) ∈ cuspForms I Γ K N h :=
  HeckeCosetModule.coe_invariantsActionLinearMap_mem hJ
    (fun t ht _ ↦ finiteRightTranslate_mem_cuspForms (hΔ t ht)) T hf

variable [IsHeckeTriple Δ J J]

variable (I Γ K J N) in
/-- **The Hecke module of cusp forms of level `J`** for a family `N` of subgroups, as a submodule of
the smooth functions of level `J` over the Hecke ring `𝕋 Δ J ℂ`. The height is assumed to be at
least `1` and to dominate its right translates by `Δ`, up to a power. -/
def cuspFormsHeckeSubmodule (h : ∀ x, 1 ≤ height x)
    (hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t))) :
    Submodule (𝕋 Δ J ℂ) (invariants ((finiteRightTranslate I G D).comp J.subtype)) :=
  HeckeCosetModule.invariantsSubmodule _ J (cuspForms I Γ K N h) fun t ht _ ↦
    finiteRightTranslate_mem_cuspForms (hΔ t ht)

variable {hΔ : ∀ t ∈ Δ, HasModerateGrowth height fun x ↦ height (x * (1, t))}
  {f : invariants ((finiteRightTranslate I G D).comp J.subtype)}

@[simp]
theorem mem_cuspFormsHeckeSubmodule :
    f ∈ cuspFormsHeckeSubmodule I Γ K J N h hΔ ↔ f.val ∈ cuspForms I Γ K N h :=
  HeckeCosetModule.mem_invariantsSubmodule

theorem cuspFormsHeckeSubmodule_le_automorphicFormsHeckeSubmodule :
    cuspFormsHeckeSubmodule I Γ K J N h hΔ ≤ automorphicFormsHeckeSubmodule I Γ K J h hΔ :=
  fun _ hf ↦
    mem_automorphicFormsHeckeSubmodule.2 (mem_cuspForms.1 (mem_cuspFormsHeckeSubmodule.1 hf)).1

end CuspForm

end TauCeti.adelicSmoothFunctions
