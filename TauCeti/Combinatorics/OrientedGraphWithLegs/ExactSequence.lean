/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Combinatorics.OrientedGraphWithLegs.CompactlySupportedCohomology
public import TauCeti.Combinatorics.OrientedGraphWithLegs.OrdinaryCohomology
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# The exact sequence of a graph with legs

For an `OrientedGraphWithLegs` with finitely many vertices and coefficients in a module `M`, the
compactly supported and the ordinary cohomology are related by the exact sequence
`0 → H0c → H0 → M^{legs} → H1c → H1`, where `M^{legs}` is the module of functions on the legs. When
there are also finitely many relatively compact edges, the sequence continues exactly to `→ 0`.
The four maps are:

* `OrientedGraphWithLegs.H0cToH0`, the inclusion of finitely supported vertex cochains;
* `OrientedGraphWithLegs.H0ToLegs`, sending a locally constant vertex cochain to its value at the
  end of each leg minus its value at the origin, a missing endpoint contributing zero, so that a
  leg with marked origin `v` receives `-φ v` and a leg with marked end `v` receives `φ v`;
* `OrientedGraphWithLegs.legsToH1c`, sending a cochain on the legs to the class of its extension
  by zero to all edges;
* `OrientedGraphWithLegs.H1cToH1`, restricting a finitely supported edge cochain to the relatively
  compact edges.

The legs carry the difference between the two theories: `H0` drops the condition that a cochain
vanish at the marked endpoints of the legs, and `H1` drops the edge cochains supported on the legs.
In the absence of legs, `H1c` and `H1` agree (`H1cEquivH1`) for a graph with finitely many edges.

## Main results

* `OrientedGraphWithLegs.H0cToH0_injective`: exactness at `H0c`.
* `OrientedGraphWithLegs.exact_H0cToH0_H0ToLegs`: exactness at `H0`.
* `OrientedGraphWithLegs.exact_H0ToLegs_legsToH1c`: exactness at `M^{legs}`.
* `OrientedGraphWithLegs.exact_legsToH1c_H1cToH1`: exactness at `H1c`.
* `OrientedGraphWithLegs.H1cToH1_surjective`: exactness at `H1`, when there are finitely many
  relatively compact edges.

Finiteness of the vertices is needed at `H0` and `H1c`: on the line with vertices `ℤ` and an edge
from each `n` to `n + 1` there are no legs, `H0c` vanishes while the constants lie in `H0`, and
`H1c` is `M` (by summing the values) while `H1` vanishes. It also leaves only finitely many legs,
so that `legsToH1c` can extend a cochain on the legs by zero to a finitely supported edge cochain.
Finiteness of the relatively compact edges is needed at `H1`: one vertex with infinitely many loops
has `H1c` the finitely supported and `H1` all functions on the loops.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Cohomologie des courbes analytiques p-adiques*,
  Remarque 1.2.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

variable (G : OrientedGraphWithLegs)

section Semiring

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (h : G.LocallyFiniteNonLoop)

/-- On a relatively compact edge the compactly supported coboundary agrees with the ordinary
coboundary. -/
theorem compactlySupportedCoboundary_apply_coe (c : G.Vertex →₀ M) (e : G.compactEdges) :
    G.compactlySupportedCoboundary R M h c e = G.coboundary R M c e := by
  simp

/-- On a relatively compact edge, the endpoint difference with missing endpoints contributing zero
is the difference of the values at the end and at the origin. -/
private theorem elim_tgt?_sub_elim_src?_of_mem {e : G.Edge} (he : e ∈ G.compactEdges)
    (φ : G.Vertex → M) :
    (G.tgt? e).elim 0 φ - (G.src? e).elim 0 φ = φ (G.tgt ⟨e, he⟩) - φ (G.src ⟨e, he⟩) := by
  rw [G.tgt?_of_mem he, G.src?_of_mem he, Option.elim_some, Option.elim_some]

/-- A vertex cochain lies in `H0` exactly when its endpoint difference, with missing endpoints
contributing zero, vanishes on every relatively compact edge. -/
private theorem mem_H0_iff_elim_tgt?_sub_elim_src? {φ : G.Vertex → M} :
    φ ∈ G.H0 R M ↔ ∀ e : G.compactEdges, (G.tgt? e).elim 0 φ - (G.src? e).elim 0 φ = 0 := by
  simp only [mem_H0_iff, G.elim_tgt?_sub_elim_src?_of_mem M (Subtype.property _), sub_eq_zero]

/-- The extension by zero of a function on a finite set of edges agrees with it on the set. -/
private theorem mapDomain_val_apply_of_mem {s : Set G.Edge} [Finite s] (x : s → M) {e : G.Edge}
    (he : e ∈ s) : Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm x) e = x ⟨e, he⟩ :=
  by rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨e, he⟩,
    Finsupp.coe_equivFunOnFinite_symm]

/-- The extension by zero of a function on a finite set of edges vanishes off the set. -/
private theorem mapDomain_val_apply_of_notMem {s : Set G.Edge} [Finite s] (x : s → M)
    {e : G.Edge} (he : e ∉ s) :
    Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm x) e = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simpa using he)

/-! ### Degree zero -/

/-- The inclusion of degree-zero compactly supported cohomology into degree-zero cohomology: a
finitely supported vertex cochain in `H0c` is in particular a vertex cochain in `H0`. -/
noncomputable def H0cToH0 : G.H0c R M h →ₗ[R] G.H0 R M :=
  (Finsupp.lcoeFun ∘ₗ (G.H0c R M h).subtype).codRestrict _ fun c ↦
    (G.mem_H0_iff R M).mpr ((G.mem_H0c_iff R M h).mp c.property).1

/-- The inclusion `H0cToH0` forgets finiteness of the support. -/
@[simp]
theorem coe_H0cToH0_apply (c : G.H0c R M h) :
    (G.H0cToH0 R M h c : G.Vertex → M) = ⇑(c : G.Vertex →₀ M) :=
  (rfl)

/-- Exactness at `H0c`: the inclusion of `H0c` into `H0` is injective. -/
theorem H0cToH0_injective : Function.Injective (G.H0cToH0 R M h) := fun _ _ hc ↦
  Subtype.ext (DFunLike.coe_injective (by simpa using congrArg Subtype.val hc))

/-- The map from degree-zero cohomology to the cochains on the legs. A vertex cochain `φ` is sent
to `φ` at the end of each leg minus `φ` at its origin, a missing endpoint contributing zero; this is
the value on the legs of the compactly supported coboundary. -/
noncomputable def H0ToLegs : G.H0 R M →ₗ[R] ((↑G.compactEdgesᶜ : Type _) → M) :=
  (LinearMap.pi fun e : (↑G.compactEdgesᶜ : Type _) ↦
      (G.tgt? e).elim 0 (LinearMap.proj (R := R) (φ := fun _ : G.Vertex ↦ M)) -
        (G.src? e).elim 0 (LinearMap.proj (R := R) (φ := fun _ : G.Vertex ↦ M))) ∘ₗ
    (G.H0 R M).subtype

/-- The value of `H0ToLegs φ` on a leg is the value of `φ` at its end minus the value at its
origin, a missing endpoint contributing zero. -/
@[simp]
theorem H0ToLegs_apply (φ : G.H0 R M) (e : (↑G.compactEdgesᶜ : Type _)) :
    G.H0ToLegs R M φ e = (G.tgt? e).elim 0 (φ : G.Vertex → M) - (G.src? e).elim 0 φ := by
  simp only [H0ToLegs, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.pi_apply, LinearMap.sub_apply]
  cases G.tgt? e <;> cases G.src? e <;> rfl

/-- The compactly supported coboundary of a cochain in `H0`, for finitely many vertices, vanishes
on the relatively compact edges. -/
private theorem compactlySupportedCoboundary_equivFunOnFinite_symm_of_mem [Finite G.Vertex]
    (φ : G.H0 R M) {e : G.Edge} (he : e ∈ G.compactEdges) :
    G.compactlySupportedCoboundary R M h (Finsupp.equivFunOnFinite.symm φ) e = 0 := by
  rw [compactlySupportedCoboundary_apply, Finsupp.coe_equivFunOnFinite_symm]
  exact (G.mem_H0_iff_elim_tgt?_sub_elim_src? R M).mp φ.property ⟨e, he⟩

/-- The compactly supported coboundary of a cochain in `H0`, for finitely many vertices, is given
by `H0ToLegs` on the legs. -/
private theorem compactlySupportedCoboundary_equivFunOnFinite_symm_of_notMem [Finite G.Vertex]
    (φ : G.H0 R M) {e : G.Edge} (he : e ∉ G.compactEdges) :
    G.compactlySupportedCoboundary R M h (Finsupp.equivFunOnFinite.symm φ) e =
      G.H0ToLegs R M φ ⟨e, he⟩ := by
  rw [compactlySupportedCoboundary_apply, H0ToLegs_apply, Finsupp.coe_equivFunOnFinite_symm]

/-- Exactness at `H0`: for finitely many vertices, a cochain in `H0` vanishes under `H0ToLegs`
exactly when it lies in `H0c`. -/
theorem exact_H0cToH0_H0ToLegs [Finite G.Vertex] :
    Function.Exact (G.H0cToH0 R M h) (G.H0ToLegs R M) := by
  intro φ
  constructor
  · intro hφ
    refine ⟨⟨Finsupp.equivFunOnFinite.symm φ, LinearMap.mem_ker.mpr (Finsupp.ext fun e ↦ ?_)⟩,
      Subtype.ext ((G.coe_H0cToH0_apply R M h _).trans (Finsupp.coe_equivFunOnFinite_symm _))⟩
    by_cases he : e ∈ G.compactEdges
    · exact G.compactlySupportedCoboundary_equivFunOnFinite_symm_of_mem R M h φ he
    · exact (G.compactlySupportedCoboundary_equivFunOnFinite_symm_of_notMem R M h φ he).trans
        (congrFun hφ ⟨e, he⟩)
  · rintro ⟨c, rfl⟩
    funext e
    rw [H0ToLegs_apply, coe_H0cToH0_apply, ← compactlySupportedCoboundary_apply G R M h]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp c.property) (e : G.Edge)

end Semiring

section Ring

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (h : G.LocallyFiniteNonLoop)

/-! ### Degree one -/

/-- The map from the cochains on the legs to degree-one compactly supported cohomology: a cochain
on the legs is sent to the class of its extension by zero to all edges. The legs are finite in
number, by `LocallyFiniteNonLoop.finite_compactEdges_compl`, so the extension is finitely
supported. -/
noncomputable def legsToH1c [Finite G.Vertex] :
    ((↑G.compactEdgesᶜ : Type _) → M) →ₗ[R] G.H1c R M h :=
  have := h.finite_compactEdges_compl.to_subtype
  (G.compactlySupportedCoboundary R M h).range.mkQ ∘ₗ Finsupp.lmapDomain M R Subtype.val ∘ₗ
    (Finsupp.linearEquivFunOnFinite R M _).symm.toLinearMap

/-- `legsToH1c x` is the class of any finitely supported edge cochain that vanishes on the
relatively compact edges and agrees with `x` on the legs. -/
theorem legsToH1c_eq_mk [Finite G.Vertex] {x : (↑G.compactEdgesᶜ : Type _) → M}
    {y : G.Edge →₀ M} (hc : ∀ e : G.compactEdges, y e = 0)
    (hl : ∀ e : (↑G.compactEdgesᶜ : Type _), y e = x e) :
    G.legsToH1c R M h x = Submodule.Quotient.mk y := by
  have := h.finite_compactEdges_compl.to_subtype
  simp only [legsToH1c, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.lmapDomain_apply]
  congr 1
  ext e
  by_cases he : e ∈ G.compactEdges
  · exact (G.mapDomain_val_apply_of_notMem M x (not_not_intro he)).trans (hc ⟨e, he⟩).symm
  · exact (G.mapDomain_val_apply_of_mem M x (s := G.compactEdgesᶜ) he).trans (hl ⟨e, he⟩).symm

include h in
/-- Every cochain on the legs extends by zero to a finitely supported edge cochain. -/
private theorem exists_extension [Finite G.Vertex] (x : (↑G.compactEdgesᶜ : Type _) → M) :
    ∃ y : G.Edge →₀ M, (∀ e : G.compactEdges, y e = 0) ∧
      ∀ e : (↑G.compactEdgesᶜ : Type _), y e = x e := by
  have := h.finite_compactEdges_compl.to_subtype
  exact ⟨Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm x),
    fun e ↦ G.mapDomain_val_apply_of_notMem M x (not_not_intro e.property),
    fun e ↦ G.mapDomain_val_apply_of_mem M x e.property⟩

/-- The restriction map from degree-one compactly supported cohomology to degree-one cohomology:
the class of a finitely supported edge cochain is sent to the class of its restriction to the
relatively compact edges. -/
noncomputable def H1cToH1 : G.H1c R M h →ₗ[R] G.H1 R M :=
  (G.compactlySupportedCoboundary R M h).range.mapQ (G.coboundary R M).range
    (LinearMap.funLeft R M Subtype.val ∘ₗ Finsupp.lcoeFun) <| by
      rintro _ ⟨c, rfl⟩
      exact ⟨c, funext fun e ↦ by simp⟩

/-- `H1cToH1` sends the class of `y` to the class of its restriction to the relatively compact
edges. -/
@[simp]
theorem H1cToH1_mk (y : G.Edge →₀ M) :
    G.H1cToH1 R M h (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk fun e : G.compactEdges ↦ y e := by
  rw [H1cToH1, Submodule.mapQ_apply]
  exact congrArg _ (funext fun e ↦ by simp)

/-! ### Exactness at the legs, at `H1c` and at `H1` -/

/-- Exactness at the cochains on the legs: for finitely many vertices, a cochain on the legs
extends by zero to a compactly supported coboundary exactly when it comes from `H0`. -/
theorem exact_H0ToLegs_legsToH1c [Finite G.Vertex] :
    Function.Exact (G.H0ToLegs R M) (G.legsToH1c R M h) := by
  intro x
  obtain ⟨y, hc, hl⟩ := exists_extension G M h x
  rw [legsToH1c_eq_mk G R M h hc hl, H1c_mk_eq_zero_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ, (G.mem_H0_iff_elim_tgt?_sub_elim_src? R M).mpr fun e ↦ (hψ e).trans (hc e)⟩,
      funext fun e ↦ ?_⟩
    rw [H0ToLegs_apply, ← hl]
    exact hψ e
  · rintro ⟨φ, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm φ, fun e ↦ ?_⟩
    rw [← compactlySupportedCoboundary_apply G R M h]
    by_cases he : e ∈ G.compactEdges
    · rw [G.compactlySupportedCoboundary_equivFunOnFinite_symm_of_mem R M h φ he, hc ⟨e, he⟩]
    · rw [G.compactlySupportedCoboundary_equivFunOnFinite_symm_of_notMem R M h φ he, hl ⟨e, he⟩]

/-- Exactness at `H1c`: for finitely many vertices, a class in `H1c` restricts to zero in `H1`
exactly when it is represented by a cochain supported on the legs. -/
theorem exact_legsToH1c_H1cToH1 [Finite G.Vertex] :
    Function.Exact (G.legsToH1c R M h) (G.H1cToH1 R M h) := by
  intro z
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [H1cToH1_mk, mk_eq_zero_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    -- Subtracting the coboundary of `φ` leaves a representative supported on the legs.
    let ψ : G.Vertex →₀ M := Finsupp.equivFunOnFinite.symm φ
    refine ⟨fun e ↦ (y - G.compactlySupportedCoboundary R M h ψ) e, ?_⟩
    rw [legsToH1c_eq_mk G R M h (y := y - G.compactlySupportedCoboundary R M h ψ) (fun e ↦ ?_)
      fun _ ↦ rfl, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
    · exact LinearMap.mem_range_self _ ψ
    · simp [ψ, hφ e]
  · rintro ⟨x, hx⟩
    obtain ⟨y', hc, hl⟩ := exists_extension G M h x
    rw [legsToH1c_eq_mk G R M h hc hl, Submodule.Quotient.eq] at hx
    obtain ⟨ψ, hψ⟩ := hx
    refine ⟨fun v ↦ -ψ v, fun e ↦ ?_⟩
    have := DFunLike.congr_fun hψ (e : G.Edge)
    simp only [compactlySupportedCoboundary_apply_coe, coboundary_apply, sub_apply, hc] at this
    grind

/-- Exactness at `H1`: when there are finitely many relatively compact edges, every class in `H1`
is the restriction of a class in `H1c`. -/
theorem H1cToH1_surjective [Finite G.compactEdges] : Function.Surjective (G.H1cToH1 R M h) := by
  intro z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine ⟨Submodule.Quotient.mk (Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm c)),
    ?_⟩
  rw [H1cToH1_mk]
  exact congrArg _ (funext fun e ↦ G.mapDomain_val_apply_of_mem M c e.property)

/-! ### Graphs without legs -/

/-- For a graph with finitely many edges and no legs, the restriction map from `H1c` to `H1` is
bijective. -/
theorem H1cToH1_bijective [Finite G.Edge] (hleg : ∀ e, e ∈ G.compactEdges) :
    Function.Bijective (G.H1cToH1 R M h) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, G.H1cToH1_surjective R M h⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨φ, hφ⟩ := (G.mk_eq_zero_iff R M).mp ((G.H1cToH1_mk R M h y).symm.trans hz)
  -- Only the values of `φ` at the finitely many endpoints of edges matter.
  have hS : (Set.range G.src ∪ Set.range G.tgt).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  refine (G.H1c_mk_eq_zero_iff R M h).mpr
    ⟨Finsupp.ofSupportFinite _ (hS.subset (Set.support_indicator_subset (f := φ))), fun e ↦ ?_⟩
  simpa [G.elim_tgt?_sub_elim_src?_of_mem M (hleg e)] using hφ ⟨e, hleg e⟩

/-- For a graph with finitely many edges and no legs, compactly supported and ordinary first
cohomology coincide. -/
noncomputable def H1cEquivH1 [Finite G.Edge] (hleg : ∀ e, e ∈ G.compactEdges) :
    G.H1c R M h ≃ₗ[R] G.H1 R M :=
  .ofBijective (G.H1cToH1 R M h) (G.H1cToH1_bijective R M h hleg)

/-- The identification `H1cEquivH1` is the restriction map. -/
@[simp]
theorem H1cEquivH1_apply [Finite G.Edge] (hleg : ∀ e, e ∈ G.compactEdges)
    (z : G.H1c R M h) : G.H1cEquivH1 R M h hleg z = G.H1cToH1 R M h z :=
  (rfl)

end Ring

end TauCeti.OrientedGraphWithLegs
