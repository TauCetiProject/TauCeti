/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Invariants
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.InvariantSubmodule

/-!
# Topologically irreducible representations

A representation is topologically irreducible when its carrier is nonzero and each closed
invariant subspace is either zero or the whole space. Algebraic irreducibility tests every
invariant subspace. The definition applies to monoid actions by continuous linear maps.

On a nonzero space, a representation is topologically irreducible precisely when every nonzero
vector has dense scalar orbit span. The closed span of the orbit of a vector is the smallest closed
invariant subspace containing it (`ContRepresentation.topologicalClosure_span_range_le`), so a
closed invariant subspace containing a cyclic vector is the whole space. A continuous intertwining
map out of a topologically irreducible representation is determined by its value at one nonzero
vector (`ContRepresentation.IsTopologicallyIrreducible.eq_of_apply_eq`). Restriction along a
surjective homomorphism preserves and reflects topological irreducibility
(`ContRepresentation.isTopologicallyIrreducible_restrict_iff`). On a `T₁` space, an idempotent
operator commuting with a topologically irreducible representation is `0` or `1`, since its range is
a closed invariant subspace. A normal subgroup that fixes a nonzero vector acts trivially
(`ContRepresentation.IsTopologicallyIrreducible.invariants_restrict_eq_top`), since the vectors it
fixes form a closed invariant subspace. Algebraic irreducibility implies topological
irreducibility. The converse holds for Hausdorff finite-dimensional spaces over a complete
nontrivially normed field.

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

/-- Continuously equivalent representations are topologically irreducible simultaneously. -/
theorem Equiv.isTopologicallyIrreducible_iff (e : π.Equiv ρ) :
    π.IsTopologicallyIrreducible ↔ ρ.IsTopologicallyIrreducible :=
  ⟨e.isTopologicallyIrreducible, e.symm.isTopologicallyIrreducible⟩

/-- The restriction of a representation along a surjective homomorphism has the same invariant
subspaces, so it is topologically irreducible exactly when the representation is. -/
theorem isTopologicallyIrreducible_restrict_iff {H : Type*} [Monoid H]
    (π : ContRepresentation R G V) {φ : H →* G} (hφ : Function.Surjective φ) :
    (π.restrict φ).IsTopologicallyIrreducible ↔ π.IsTopologicallyIrreducible := by
  simp only [isTopologicallyIrreducible_iff_forall_closed_invariant, restrict_apply_apply,
    hφ.forall]

end Basic

section Invariants

/-- A normal subgroup that fixes a nonzero vector of a topologically irreducible representation acts
trivially. -/
theorem IsTopologicallyIrreducible.invariants_restrict_eq_top {R G V : Type*} [Ring R] [Group G]
    [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
    {π : ContRepresentation R G V} (hirr : π.IsTopologicallyIrreducible) {N : Subgroup G}
    [N.Normal] {v : V} (hv : v ≠ 0)
    (hvN : v ∈ (π.restrict N.subtype).invariants) : (π.restrict N.subtype).invariants = ⊤ :=
  ((π.isTopologicallyIrreducible_iff_forall_closed_invariant.1 hirr).2 _
    (isClosed_invariants _) (π.apply_mem_invariants_restrict N)).resolve_left
      fun h ↦ hv ((Submodule.mem_bot R).1 (h ▸ hvN))

end Invariants

section Idempotent

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] [T1Space V] {π : ContRepresentation R G V}

/-- An idempotent operator commuting with a topologically irreducible representation is `0` or
`1`: its range is a closed invariant subspace. -/
theorem IsTopologicallyIrreducible.eq_zero_or_eq_one_of_isIdempotentElem
    (hirr : π.IsTopologicallyIrreducible) {p : V →L[R] V} (hp : IsIdempotentElem p)
    (hcomm : ∀ g, π g * p = p * π g) : p = 0 ∨ p = 1 :=
  ContinuousLinearMap.IsIdempotentElem.eq_zero_or_eq_one_of_forall_commute hp
    (π.isTopologicallyIrreducible_iff_forall_closed_invariant.1 hirr).2 hcomm

end Idempotent

section Orbit

variable {R G V : Type*} [Ring R] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  [ContinuousConstSMul R V] {π : ContRepresentation R G V}

/-- The closed span of the orbit of a vector is the smallest closed invariant subspace containing
it: it is contained in every other one. -/
theorem topologicalClosure_span_range_le {v : V} {W : Submodule R V} (hW : IsClosed (W : Set V))
    (hinv : ∀ g, ∀ v ∈ W, π g v ∈ W) (hv : v ∈ W) :
    (Submodule.span R (Set.range fun g ↦ π g v)).topologicalClosure ≤ W :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun g ↦ hinv g v hv)) hW

/-- A closed invariant subspace containing a cyclic vector is the whole space. -/
theorem eq_top_of_cyclic_mem {ξ : V}
    (hcyc : (Submodule.span R (Set.range fun g ↦ π g ξ)).topologicalClosure = ⊤)
    {W : Submodule R V} (hW : IsClosed (W : Set V)) (hinv : ∀ g, ∀ v ∈ W, π g v ∈ W)
    (hξ : ξ ∈ W) : W = ⊤ :=
  eq_top_iff.2 (hcyc.ge.trans (topologicalClosure_span_range_le hW hinv hξ))

/-- The closed span of the orbit of a vector is invariant. -/
theorem apply_mem_topologicalClosure_span_range (π : ContRepresentation R G V) (v : V) (g : G)
    {w : V} (hw : w ∈ (Submodule.span R (Set.range fun g ↦ π g v)).topologicalClosure) :
    π g w ∈ (Submodule.span R (Set.range fun g ↦ π g v)).topologicalClosure :=
  map_mem_closure (π g).continuous hw fun _ hu ↦
    π.toRepresentation.apply_mem_span_range_apply v g hu

/-- Topological irreducibility means that the carrier is nonzero and the scalar span of every
nonzero vector's orbit is dense. The explicit nonzero-carrier clause excludes the zero space. -/
theorem isTopologicallyIrreducible_iff_dense_span (π : ContRepresentation R G V) :
    π.IsTopologicallyIrreducible ↔ Nontrivial V ∧ ∀ v : V, v ≠ 0 →
      Dense (Submodule.span R (Set.range fun g ↦ π g v) : Set V) := by
  simp only [isTopologicallyIrreducible_iff_forall_closed_invariant,
    Submodule.dense_iff_topologicalClosure_eq_top]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h S hS hinv ↦ ?_⟩
  · let C := Submodule.span R (Set.range fun g ↦ π g v)
    have hvC : v ∈ C := Submodule.subset_span ⟨1, by simp only [map_one, one_apply_eq_self]⟩
    rcases h C.topologicalClosure C.isClosed_topologicalClosure
        fun g _ ↦ π.apply_mem_topologicalClosure_span_range v g with hbot | htop
    · have hmem := C.le_topologicalClosure hvC
      exact (hv (by simpa only [hbot, Submodule.mem_bot] using hmem)).elim
    · exact htop
  · by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · obtain ⟨v, hv, hv0⟩ := S.ne_bot_iff.mp hbot
      exact Or.inr (eq_top_of_cyclic_mem (h v hv0) hS hinv hv)

/-- Every nonzero vector of a topologically irreducible representation has dense scalar orbit
span. -/
theorem IsTopologicallyIrreducible.dense_span (h : π.IsTopologicallyIrreducible)
    {v : V} (hv : v ≠ 0) : Dense (Submodule.span R (Set.range fun g ↦ π g v) : Set V) :=
  (π.isTopologicallyIrreducible_iff_dense_span.mp h).2 v hv

/-- The closure of the scalar orbit span of a nonzero vector in a topologically irreducible
representation is the whole space. -/
theorem IsTopologicallyIrreducible.topologicalClosure_span_eq_top
    (h : π.IsTopologicallyIrreducible) {v : V} (hv : v ≠ 0) :
    (Submodule.span R (Set.range fun g ↦ π g v)).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (h.dense_span hv)

/-- A continuous intertwining map out of a topologically irreducible representation is determined by
its value at one nonzero vector. -/
theorem IsTopologicallyIrreducible.eq_of_apply_eq {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [T2Space W] [Module R W] {ρ : ContRepresentation R G W}
    (h : π.IsTopologicallyIrreducible) {A B : ContIntertwiningMap π ρ} {v : V} (hv : v ≠ 0)
    (hAB : A v = B v) : A = B := by
  refine ContIntertwiningMap.ext (ContinuousLinearMap.ext_on (h.dense_span hv) ?_)
  rintro _ ⟨g, rfl⟩
  simp [ContIntertwiningMap.isIntertwining, hAB]

end Orbit

section Algebraic

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module k V] {π : ContRepresentation k G V}

/-- Algebraic irreducibility implies topological irreducibility without additional hypotheses. -/
theorem isTopologicallyIrreducible_of_isIrreducible [h : π.toRepresentation.IsIrreducible] :
    π.IsTopologicallyIrreducible := by
  have := h.nontrivial
  exact IsTopologicallyIrreducible.mk fun _ _ ↦ eq_bot_or_eq_top _

/-- The trivial representation on the scalar field is topologically irreducible. -/
theorem isTopologicallyIrreducible_trivial_self [TopologicalSpace k] [IsTopologicalAddGroup k] :
    (trivial k G k).IsTopologicallyIrreducible :=
  isTopologicallyIrreducible_of_isIrreducible (h := Representation.isIrreducible_trivial_self)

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
  refine ⟨fun h ↦ ?_, fun h ↦ isTopologicallyIrreducible_of_isIrreducible (h := h)⟩
  have := h.nontrivial
  exact ⟨fun S ↦ h.eq_bot_or_eq_top S S.toSubmodule.isClosed_of_finiteDimensional⟩

end FiniteDimensional

end ContRepresentation
