/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Topologically irreducible representations

A representation is topologically irreducible when its carrier is nonzero and each closed
invariant subspace is either zero or the whole space. Algebraic irreducibility tests every
invariant subspace. The definition applies to monoid actions by continuous linear maps.

Every nonzero vector is cyclic precisely when a representation on a nonzero space is
topologically irreducible. Algebraic irreducibility implies topological irreducibility; the
converse holds for Hausdorff finite-dimensional spaces over a complete nontrivially normed field.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Definition A.1.7.
-/

public section

namespace ContRepresentation

section Basic

variable {R G V W : Type*} [Ring R] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module R W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}

/-- Topological irreducibility in the sense of Bekka--de la Harpe--Valette, Definition A.1.7:
the carrier is nonzero and every closed invariant subspace is zero or the whole space. -/
def IsTopologicallyIrreducible (π : ContRepresentation R G V) : Prop :=
  Nontrivial V ∧ ∀ S : Subrepresentation π.toRepresentation,
    IsClosed (S : Set V) → S = ⊥ ∨ S = ⊤

/-- The defining characterization in terms of the native subrepresentation lattice. -/
theorem isTopologicallyIrreducible_iff (π : ContRepresentation R G V) :
    π.IsTopologicallyIrreducible ↔ Nontrivial V ∧
      ∀ S : Subrepresentation π.toRepresentation, IsClosed (S : Set V) → S = ⊥ ∨ S = ⊤ :=
  Iff.rfl

/-- Construct topological irreducibility from the closed invariant subspace criterion. -/
theorem IsTopologicallyIrreducible.mk [Nontrivial V]
    (h : ∀ S : Subrepresentation π.toRepresentation, IsClosed (S : Set V) → S = ⊥ ∨ S = ⊤) :
    π.IsTopologicallyIrreducible :=
  ⟨inferInstance, h⟩

/-- A topologically irreducible representation has a nonzero carrier. -/
theorem IsTopologicallyIrreducible.nontrivial (h : π.IsTopologicallyIrreducible) :
    Nontrivial V :=
  (π.isTopologicallyIrreducible_iff.mp h).1

/-- Every closed subrepresentation of a topologically irreducible representation is trivial. -/
theorem IsTopologicallyIrreducible.eq_bot_or_eq_top (h : π.IsTopologicallyIrreducible)
    (S : Subrepresentation π.toRepresentation) (hS : IsClosed (S : Set V)) : S = ⊥ ∨ S = ⊤ :=
  (π.isTopologicallyIrreducible_iff.mp h).2 S hS

/-- Topological irreducibility expressed directly using invariant scalar submodules. -/
theorem isTopologicallyIrreducible_iff_forall_closed_invariant (π : ContRepresentation R G V) :
    π.IsTopologicallyIrreducible ↔ Nontrivial V ∧ ∀ S : Submodule R V,
      IsClosed (S : Set V) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  rw [isTopologicallyIrreducible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h S hS hinv ↦ ?_, fun h S hS ↦ ?_⟩
  · exact (h ⟨S, fun g _ hv ↦ hinv g _ hv⟩ hS).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  · exact (h S.toSubmodule hS fun g _ hv ↦ S.apply_mem_toSubmodule g hv).imp
      (fun h ↦ Subrepresentation.toSubmodule_injective h)
      (fun h ↦ Subrepresentation.toSubmodule_injective h)

/-- A continuous equivalence of representations preserves topological irreducibility. -/
theorem Equiv.isTopologicallyIrreducible (e : π.Equiv ρ) (h : π.IsTopologicallyIrreducible) :
    ρ.IsTopologicallyIrreducible := by
  have := h.nontrivial
  have : Nontrivial W := e.toContinuousLinearEquiv.symm.toEquiv.nontrivial
  refine IsTopologicallyIrreducible.mk fun S hS ↦ ?_
  let T : Subrepresentation π.toRepresentation :=
    { toSubmodule := S.toSubmodule.comap e.toContinuousLinearEquiv.toLinearMap
      apply_mem_toSubmodule g v hv := by
        have he : e.toContinuousLinearEquiv.toLinearMap (π g v) =
            ρ g (e.toContinuousLinearEquiv.toLinearMap v) :=
          DFunLike.congr_fun (e.isIntertwining g) v
        simpa only [Submodule.mem_comap, toRepresentation_apply, he] using
          S.apply_mem_toSubmodule g hv }
  have hT : IsClosed (T : Set V) := hS.preimage e.toContinuousLinearEquiv.continuous
  have hmap : T.toSubmodule.map e.toContinuousLinearEquiv.toLinearMap = S.toSubmodule :=
    Submodule.map_comap_eq_of_surjective e.toContinuousLinearEquiv.surjective _
  refine (h.eq_bot_or_eq_top T hT).imp (fun hT ↦ ?_) fun hT ↦ ?_
  · apply Subrepresentation.toSubmodule_injective
    rw [← hmap, hT, Subrepresentation.toSubmodule_bot, Submodule.map_bot]
    exact Subrepresentation.toSubmodule_bot.symm
  · apply Subrepresentation.toSubmodule_injective
    rw [← hmap, hT, Subrepresentation.toSubmodule_top, Submodule.map_top,
      LinearEquiv.range]
    exact Subrepresentation.toSubmodule_top.symm

end Basic

section Orbit

variable {R G V : Type*} [CommRing R] [TopologicalSpace R] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  [ContinuousSMul R V] {π : ContRepresentation R G V}

/-- Topological irreducibility means that the carrier is nonzero and the scalar span of every
nonzero vector's orbit is dense. The explicit nonzero-carrier clause excludes the zero space. -/
theorem isTopologicallyIrreducible_iff_dense_span (π : ContRepresentation R G V) :
    π.IsTopologicallyIrreducible ↔ Nontrivial V ∧ ∀ v : V, v ≠ 0 →
      Dense (Submodule.span R (Set.range fun g ↦ π g v) : Set V) := by
  have orbitSpan (v : V) :
      (π.toRepresentation.cyclicSubrepresentation v).toSubmodule =
        Submodule.span R (Set.range fun g ↦ π g v) := by
    simp only [Representation.toSubmodule_cyclicSubrepresentation, toRepresentation_apply]
  simp only [← orbitSpan, isTopologicallyIrreducible_iff,
    Submodule.dense_iff_topologicalClosure_eq_top]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h S hS ↦ ?_⟩
  · let C := π.toRepresentation.cyclicSubrepresentation v
    let S : Subrepresentation π.toRepresentation :=
      ⟨C.toSubmodule.topologicalClosure, fun g ↦
        Submodule.topologicalClosure_mem_invtSubmodule (f := π g) (C.apply_mem_toSubmodule g)⟩
    have hC : v ∈ C.toSubmodule := Subrepresentation.mem_toSubmodule.mpr
      (π.toRepresentation.mem_cyclicSubrepresentation_self v)
    have hmem : v ∈ S :=
      Subrepresentation.mem_toSubmodule.mp (C.toSubmodule.le_topologicalClosure hC)
    rcases h S C.toSubmodule.isClosed_topologicalClosure with hbot | htop
    · exact (hv (by simpa only [hbot, Subrepresentation.mem_bot] using hmem)).elim
    · simpa only [Subrepresentation.toSubmodule_top] using
        congrArg Subrepresentation.toSubmodule htop
  · by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · have hne : S.toSubmodule ≠ ⊥ := fun hb ↦
        hbot (Subrepresentation.toSubmodule_injective
          (hb.trans Subrepresentation.toSubmodule_bot.symm))
      obtain ⟨v, hv, hv0⟩ := S.toSubmodule.ne_bot_iff.mp hne
      have hle := π.toRepresentation.cyclicSubrepresentation_le_iff.mpr
        (Subrepresentation.mem_toSubmodule.mp hv)
      have hclosure := Submodule.topologicalClosure_minimal _
        (Subrepresentation.toSubmodule_le_toSubmodule.mpr hle) hS
      rw [h v hv0] at hclosure
      exact Or.inr (Subrepresentation.toSubmodule_injective
        ((top_le_iff.mp hclosure).trans Subrepresentation.toSubmodule_top.symm))

/-- Every nonzero vector of a topologically irreducible representation is cyclic. -/
theorem IsTopologicallyIrreducible.dense_span (h : π.IsTopologicallyIrreducible)
    {v : V} (hv : v ≠ 0) : Dense (Submodule.span R (Set.range fun g ↦ π g v) : Set V) :=
  (π.isTopologicallyIrreducible_iff_dense_span.mp h).2 v hv

end Orbit

section Algebraic

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module k V] {π : ContRepresentation k G V}

/-- Algebraic irreducibility implies topological irreducibility without additional hypotheses. -/
theorem isTopologicallyIrreducible_of_isIrreducible (h : π.toRepresentation.IsIrreducible) :
    π.IsTopologicallyIrreducible := by
  have := h.nontrivial
  have := h
  exact IsTopologicallyIrreducible.mk fun _ _ ↦ eq_bot_or_eq_top _

/-- The trivial representation on the scalar field is topologically irreducible. -/
theorem isTopologicallyIrreducible_trivial_self [TopologicalSpace k] [IsTopologicalAddGroup k] :
    (trivial k G k).IsTopologicallyIrreducible :=
  isTopologicallyIrreducible_of_isIrreducible Representation.isIrreducible_trivial_self

end Algebraic

section FiniteDimensional

variable {k G V : Type*} [NontriviallyNormedField k] [CompleteSpace k] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module k V]
  [ContinuousSMul k V] [T2Space V] [FiniteDimensional k V]
  {π : ContRepresentation k G V}

/-- Topological and algebraic irreducibility agree on a Hausdorff finite-dimensional
space over a complete nontrivially normed field. -/
theorem isTopologicallyIrreducible_iff_isIrreducible :
    π.IsTopologicallyIrreducible ↔ π.toRepresentation.IsIrreducible := by
  refine ⟨fun h ↦ ?_, isTopologicallyIrreducible_of_isIrreducible⟩
  have := h.nontrivial
  exact ⟨fun S ↦ h.eq_bot_or_eq_top S S.toSubmodule.isClosed_of_finiteDimensional⟩

end FiniteDimensional

end ContRepresentation
