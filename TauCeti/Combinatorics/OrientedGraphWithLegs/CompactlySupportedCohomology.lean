/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Combinatorics.OrientedGraphWithLegs.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Finsupp.Pi
import TauCeti.LinearAlgebra.Finsupp.Option

/-!
# Compactly supported cohomology of oriented graphs with legs

For an `OrientedGraphWithLegs`, `compactlySupportedCoboundary` takes the difference of endpoint
values, with missing endpoints contributing zero. The `LocallyFiniteNonLoop` condition ensures
finite support; the kernel is `H0c` and the cokernel is `H1c`.

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.2.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

variable (G : OrientedGraphWithLegs)

/-- A nonzero endpoint difference can occur only on a non-loop edge incident to a vertex
in the support of the given function, with missing endpoints evaluated at zero. -/
theorem support_sub_subset_incident {M : Type*} [AddGroup M]
    (c : G.Vertex → M) :
    Function.support (fun e ↦ (G.tgt? e).elim 0 c - (G.src? e).elim 0 c) ⊆
      ⋃ v ∈ Function.support c,
        {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)} := by
  intro e he
  have hne : (G.tgt? e).elim 0 c ≠ (G.src? e).elim 0 c := sub_ne_zero.mp he
  have hends : G.src? e ≠ G.tgt? e := fun heq ↦ hne (congrArg (fun o ↦ o.elim 0 c) heq.symm)
  rcases hne.ne_or_ne 0 with ht | hs
  · obtain ⟨v, hv, ht'⟩ := Option.exists_mem_support_of_elim_ne_zero ht
    exact Set.mem_iUnion₂.mpr ⟨v, hv, hends, Or.inr ht'⟩
  · obtain ⟨v, hv, hs'⟩ := Option.exists_mem_support_of_elim_ne_zero hs
    exact Set.mem_iUnion₂.mpr ⟨v, hv, hends, Or.inl hs'⟩

section
variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The compactly supported coboundary sends a finitely supported vertex cochain to the end value
minus the origin value on each edge. Missing endpoints contribute zero. Only non-loop edges
incident to a vertex must be finite in number. -/
noncomputable def compactlySupportedCoboundary (h : G.LocallyFiniteNonLoop) :
    (G.Vertex →₀ M) →ₗ[R] (G.Edge →₀ M) :=
  let d : (G.Vertex →₀ M) →ₗ[R] (G.Edge → M) :=
    LinearMap.pi (fun e ↦ (G.tgt? e).finsuppLapply) -
      LinearMap.pi (fun e ↦ (G.src? e).finsuppLapply)
  let i : (G.Edge →₀ M) →ₗ[R] (G.Edge → M) := Finsupp.lcoeFun
  have hr (c : G.Vertex →₀ M) : d c ∈ i.range := by
    have hs : (Function.support (d c)).Finite := by
      simp only [d, LinearMap.sub_apply, Pi.sub_def, LinearMap.pi_apply, Option.finsuppLapply_apply]
      exact (c.hasFiniteSupport.biUnion fun v _ ↦ (G.LocallyFiniteNonLoop_iff.mp h) v).subset
        (G.support_sub_subset_incident c)
    exact ⟨Finsupp.ofSupportFinite (d c) hs, rfl⟩
  have hi : Function.Injective i := fun _ _ heq ↦ DFunLike.coe_injective heq
  (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ d.codRestrict i.range hr

variable (h : G.LocallyFiniteNonLoop)

/-- The coboundary is the end value minus the origin value, using zero if absent. -/
@[simp]
theorem compactlySupportedCoboundary_apply (c : G.Vertex →₀ M) (e : G.Edge) :
    G.compactlySupportedCoboundary R M h c e =
      (G.tgt? e).elim 0 c - (G.src? e).elim 0 c := by
  rw [← Finsupp.lcoeFun_apply (R := R) (G.compactlySupportedCoboundary R M h c)]
  rw [compactlySupportedCoboundary, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine (congrFun (LinearEquiv.ofInjective_symm_apply _ _) e).trans ?_
  refine (congrFun (LinearMap.codRestrict_apply _ _ _) e).trans ?_
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.pi_apply, Option.finsuppLapply_apply]

/-- Degree-zero compactly supported cohomology `H0c` is the kernel of the coboundary. -/
noncomputable abbrev H0c := (G.compactlySupportedCoboundary R M h).ker

/-- A finitely supported vertex cochain belongs to `H0c` exactly when it agrees at the endpoints
of every relatively compact edge and vanishes at the marked endpoint of each leg. -/
@[simp high]
theorem mem_H0c_iff {c : G.Vertex →₀ M} :
    c ∈ G.H0c R M h ↔
      (∀ e : G.compactEdges, c (G.tgt e) = c (G.src e)) ∧
        ∀ e : (↑G.compactEdgesᶜ : Type _), (G.legEndpoint e).elim c c = 0 := by
  have ker : c ∈ G.H0c R M h ↔
      ∀ e : G.Edge, (G.tgt? e).elim 0 c = (G.src? e).elim 0 c := by
    simp only [LinearMap.mem_ker, DFunLike.ext_iff, compactlySupportedCoboundary_apply,
      Finsupp.zero_apply, sub_eq_zero]
  have leg (e : (↑G.compactEdgesᶜ : Type _)) :
      (G.tgt? e).elim 0 c = (G.src? e).elim 0 c ↔ (G.legEndpoint e).elim c c = 0 := by
    rw [tgt?_leg, src?_leg]
    cases G.legEndpoint e <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none, eq_comm]
  rw [ker]
  constructor
  · intro hc
    exact ⟨fun e ↦ by simpa only [tgt?_compact, src?_compact, Option.elim_some] using hc e,
      fun e ↦ (leg e).mp (hc e)⟩
  · rintro ⟨hc, hl⟩ e
    by_cases he : e ∈ G.compactEdges
    · simpa only [tgt?_compact G ⟨e, he⟩, src?_compact G ⟨e, he⟩, Option.elim_some] using
        hc ⟨e, he⟩
    · exact (leg ⟨e, he⟩).mpr (hl ⟨e, he⟩)

/-- A finitely supported edge cochain is in the range of the coboundary exactly when it is
the endpoint difference of a finitely supported vertex cochain. -/
@[simp high]
theorem mem_range_compactlySupportedCoboundary_iff {c : G.Edge →₀ M} :
    c ∈ (G.compactlySupportedCoboundary R M h).range ↔
      ∃ φ : G.Vertex →₀ M, ∀ e : G.Edge,
        (G.tgt? e).elim 0 φ - (G.src? e).elim 0 φ = c e := by
  simp only [LinearMap.mem_range, DFunLike.ext_iff, compactlySupportedCoboundary_apply]

end

section
variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
variable (h : G.LocallyFiniteNonLoop)

/-- Degree-one compactly supported cohomology `H1c` is the quotient of finitely supported edge
cochains by the range of the coboundary. -/
noncomputable abbrev H1c : Type _ :=
  (G.Edge →₀ M) ⧸ (G.compactlySupportedCoboundary R M h).range

/-- A finitely supported edge cochain represents zero in `H1c` exactly when it is the endpoint
difference of a finitely supported vertex cochain, with missing endpoints contributing zero. -/
theorem H1c_mk_eq_zero_iff {c : G.Edge →₀ M} :
    Submodule.Quotient.mk c = (0 : G.H1c R M h) ↔
      ∃ φ : G.Vertex →₀ M, ∀ e : G.Edge,
        (G.tgt? e).elim 0 φ - (G.src? e).elim 0 φ = c e :=
  (Submodule.Quotient.mk_eq_zero _).trans (G.mem_range_compactlySupportedCoboundary_iff R M h)

end

end TauCeti.OrientedGraphWithLegs
