/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.NumberTheory.HeckeRing.Basic

import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Spans of double cosets

Let `K` be a subgroup of a group `G` and `A` a semiring. For a set `X ⊆ G`, this file defines the
submodule `Subgroup.doubleCosetSpan K A X` of the free `A`-module on the double cosets `K \ G / K`
that is spanned by the double cosets `K x K` with `x ∈ X`. If `(G, K)` is a Hecke pair, the ambient
module is the Hecke ring of `(G, K)` over `A`; its multiplication is used in
`TauCeti.NumberTheory.HeckeRing.DoubleCosetSpan.Mul`.

## Main definitions

* `Subgroup.doubleCosetSpan K A X`: the span of the double cosets `[K x K]` with `x ∈ X`.

## Main results

* `Subgroup.doubleCosetSpan_le_iff`: the span lies in a submodule exactly when the basis elements
  `[K x K]`, `x ∈ X`, do.
* `Subgroup.mem_doubleCosetSpan_iff`: the span consists of the elements supported on the double
  cosets of `X`.
* `Subgroup.fg_doubleCosetSpan_subgroup`: the double cosets of the elements of a subgroup `K₀` span
  a finitely generated module if `K ∩ K₀` has finite index in `K₀`.
-/

public section

open DoubleCoset HeckeCosetModule
open scoped HeckeCosetModule

namespace Subgroup

variable {G : Type*} [Group G] (K : Subgroup G) (A : Type*) [Semiring A]

/-- The span of the basis elements `[K x K]` with `x ∈ X`, in the free `A`-module on the double
cosets `K \ G / K`. -/
noncomputable def doubleCosetSpan (X : Set G) : Submodule A (𝕋 (⊤ : Submonoid G) K A) :=
  Submodule.span A ((fun x ↦ single A (HeckeCoset.mk K K ⟨x, Submonoid.mem_top x⟩) 1) '' X)

/-- Unfolds `Subgroup.doubleCosetSpan` to a span. -/
theorem doubleCosetSpan_def (X : Set G) : doubleCosetSpan K A X = Submodule.span A
    ((fun x ↦ single A (HeckeCoset.mk K K ⟨x, Submonoid.mem_top x⟩) 1) '' X) :=
  (rfl)

variable {K A}

/-- The basis element of `x ∈ X` lies in the span of the double cosets of `X`. -/
theorem single_mem_doubleCosetSpan {X : Set G} {x : G} (hx : x ∈ X) :
    single A (HeckeCoset.mk K K ⟨x, Submonoid.mem_top x⟩) 1 ∈ doubleCosetSpan K A X :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- The span of the double cosets of `X` lies in a submodule exactly when their basis elements
do. -/
theorem doubleCosetSpan_le_iff {X : Set G} {M : Submodule A (𝕋 (⊤ : Submonoid G) K A)} :
    doubleCosetSpan K A X ≤ M ↔
      ∀ x ∈ X, single A (HeckeCoset.mk K K ⟨x, Submonoid.mem_top x⟩) 1 ∈ M := by
  simp only [doubleCosetSpan_def, Submodule.span_le, Set.subset_def, Set.forall_mem_image,
    SetLike.mem_coe]

/-- An element of the Hecke ring lies in the span of the double cosets of `X` exactly when it is
supported on the double cosets `K x K` with `x ∈ X`. -/
theorem mem_doubleCosetSpan_iff {X : Set G} {F : 𝕋 (⊤ : Submonoid G) K A} :
    F ∈ doubleCosetSpan K A X ↔ (F.support : Set (HeckeCoset (⊤ : Submonoid G) K K)) ⊆
      (fun x ↦ HeckeCoset.mk K K ⟨x, Submonoid.mem_top x⟩) '' X := by
  classical
  -- `HeckeCosetModule` is a type synonym of `Finsupp`, so Mathlib's description of the span of a
  -- set of basis elements applies to it.
  have hs : (fun D : HeckeCoset (⊤ : Submonoid G) K K ↦ single A D 1) =
      fun D ↦ Finsupp.single D 1 :=
    funext fun D ↦ Finsupp.ext fun E ↦
      (single_apply A).trans (by simp only [Finsupp.single_apply, eq_comm])
  rw [doubleCosetSpan_def, ← Set.image_image (single A · 1), hs]
  exact (SetLike.ext_iff.mp (Finsupp.supported_eq_span_single A
    ((fun x ↦ HeckeCoset.mk K K ⟨x, Submonoid.mem_top x⟩) '' X)) F).symm.trans
      (Finsupp.mem_supported A F)

/-- The span of the double cosets of `X` lies in that of the double cosets of `Y` if every element
of `X` lies in the double coset of an element of `Y`. -/
theorem doubleCosetSpan_le_of_forall_exists {X Y : Set G}
    (h : ∀ x ∈ X, ∃ y ∈ Y, x ∈ doubleCoset y K K) :
    doubleCosetSpan K A X ≤ doubleCosetSpan K A Y := by
  refine doubleCosetSpan_le_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := h x hx
  rw [HeckeCoset.mk_eq_mk_of_mem (g₂ := ⟨y, Submonoid.mem_top y⟩) hxy]
  exact single_mem_doubleCosetSpan hy

/-- The span of the double cosets of `X` grows with `X`. -/
@[gcongr]
theorem doubleCosetSpan_mono {X Y : Set G} (h : X ⊆ Y) :
    doubleCosetSpan K A X ≤ doubleCosetSpan K A Y :=
  doubleCosetSpan_le_iff.mpr fun _ hx ↦ single_mem_doubleCosetSpan (h hx)

/-- The double cosets of all elements of `G` span the Hecke ring. -/
@[simp]
theorem doubleCosetSpan_univ : doubleCosetSpan K A (Set.univ : Set G) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun F ↦ mem_doubleCosetSpan_iff.mpr fun D _ ↦ ?_
  exact ⟨(D.rep : G), Set.mem_univ _, D.mk_rep⟩

/-- Finitely many double cosets span a finitely generated submodule. -/
theorem fg_doubleCosetSpan_of_finite {X : Set G} (hX : X.Finite) : (doubleCosetSpan K A X).FG :=
  Submodule.fg_span (hX.image _)

variable (K A) in
/-- If `K ∩ K₀` has finite index in a subgroup `K₀`, the double cosets of the elements of `K₀` span
a finitely generated submodule. -/
theorem fg_doubleCosetSpan_subgroup (K₀ : Subgroup G) [K.IsFiniteRelIndex K₀] :
    (doubleCosetSpan K A (K₀ : Set G)).FG := by
  -- `[K x K]` depends only on the coset of `x` in the finite quotient `K₀ / (K ∩ K₀)`.
  refine Submodule.fg_span ((Set.finite_range fun q : K₀ ⧸ K.subgroupOf K₀ ↦
    single A (HeckeCoset.mk K K ⟨(q.out : G), Submonoid.mem_top _⟩) 1).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf K₀) ⟨x, hx⟩
  refine ⟨((⟨x, hx⟩ : K₀) : K₀ ⧸ K.subgroupOf K₀), congrArg (single A · 1) ?_⟩
  exact HeckeCoset.mk_eq_mk_of_mem (mem_doubleCoset.mpr
    ⟨1, one_mem K, (k : K₀), mem_subgroupOf.mp k.property, by simp [hk]⟩)

end Subgroup
