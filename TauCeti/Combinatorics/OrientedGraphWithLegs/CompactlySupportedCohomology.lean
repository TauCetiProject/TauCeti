/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Combinatorics.OrientedGraphWithLegs.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Finsupp.Option

/-!
# Compactly supported cohomology of oriented graphs with legs

For an `OrientedGraphWithLegs`, `compactlySupportedCoboundary` takes the difference of endpoint
values, with missing endpoints contributing zero. The `LocallyFiniteNonLoop` condition ensures
finite support; the kernel is `H0c` and the cokernel is `H1c`.

The `dualCoboundary` sends an edge cochain to its divergence at each vertex: the sum over the
edges leaving the vertex minus the sum over the edges entering it. Its kernel `H1cDual` is the
dual of `H1c`: the coboundary and the dual coboundary are adjoint up to sign
(`linearCombination_comp_compactlySupportedCoboundary`), and for a commutative ring `R`,
`H1cDualEquivLinearMap` identifies `H1cDual R M h` with the `R`-linear maps from `H1c R R h`
to `M`. Any abelian group `M` is a `ℤ`-module, so taking `R = ℤ` identifies the kernel with the
`ℤ`-linear maps from `H1c ℤ ℤ h` to `M`. The dual coboundary commutes with additive maps of
coefficients (`dualCoboundary_map`), so such a map carries `H1cDual` with coefficients `M` into
`H1cDual` with coefficients `N` (`comp_mem_H1cDual`).

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.2.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

variable (G : OrientedGraphWithLegs)

/-- A nonzero endpoint difference can occur only on a non-loop edge incident to a vertex
in the support of the given function, with missing endpoints evaluated at zero. -/
private theorem support_sub_subset_incident {M : Type*} [AddGroup M]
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
  have hs (c : G.Vertex →₀ M) : (Function.support (d c)).Finite := by
    simp only [d, LinearMap.sub_apply, Pi.sub_def, LinearMap.pi_apply, Option.finsuppLapply_apply]
    exact (c.hasFiniteSupport.biUnion fun v _ ↦ (G.locallyFiniteNonLoop_iff.mp h) v).subset
      (G.support_sub_subset_incident c)
  { toFun := fun c ↦ Finsupp.ofSupportFinite (d c) (hs c)
    map_add' := by
      intro c c'
      ext e
      simp only [Finsupp.ofSupportFinite_coe, Finsupp.add_apply, map_add, Pi.add_apply]
    map_smul' := by
      intro a c
      ext e
      simp only [Finsupp.ofSupportFinite_coe, Finsupp.smul_apply, map_smul, Pi.smul_apply,
        RingHom.id_apply] }

variable (h : G.LocallyFiniteNonLoop)

/-- The coboundary is the end value minus the origin value, using zero if absent. -/
@[simp]
theorem compactlySupportedCoboundary_apply (c : G.Vertex →₀ M) (e : G.Edge) :
    G.compactlySupportedCoboundary R M h c e =
      (G.tgt? e).elim 0 c - (G.src? e).elim 0 c := by
  rw [compactlySupportedCoboundary]
  simp only [LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.ofSupportFinite_coe, LinearMap.sub_apply, Pi.sub_apply, LinearMap.pi_apply,
    Option.finsuppLapply_apply]

/-- The coboundary of a cochain supported at the single vertex `v` is supported on the non-loop
edges at `v`. -/
theorem support_compactlySupportedCoboundary_single_subset (v : G.Vertex) (m : M) :
    (G.compactlySupportedCoboundary R M h (Finsupp.single v m)).support ⊆
      (G.locallyFiniteNonLoop_iff.mp h v).toFinset := by
  classical
  intro e he
  rw [Finsupp.mem_support_iff, compactlySupportedCoboundary_apply, Option.elim_finsuppSingle,
    Option.elim_finsuppSingle] at he
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_cases hs : G.src? e = some v <;> by_cases ht : G.tgt? e = some v <;>
    simp_all [eq_comm]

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
    exact ⟨fun e ↦ by
      simpa only [G.tgt?_of_mem e.property, G.src?_of_mem e.property, Option.elim_some] using hc e,
      fun e ↦ (leg e).mp (hc e)⟩
  · rintro ⟨hc, hl⟩ e
    by_cases he : e ∈ G.compactEdges
    · simpa only [G.tgt?_of_mem he, G.src?_of_mem he, Option.elim_some] using hc ⟨e, he⟩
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

section DualCoboundary

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]
variable (h : G.LocallyFiniteNonLoop)

open Classical in
/-- The dual coboundary sends an edge cochain `φ` to the vertex cochain whose value at `v` is the
sum of `φ` over the edges with origin `v` minus its sum over the edges with end `v`. Legs count
through their marked endpoint and loops contribute zero, so only the finitely many non-loop edges
at `v` enter the sum. -/
noncomputable def dualCoboundary : (G.Edge → M) →ₗ[R] (G.Vertex → M) :=
  LinearMap.pi fun v ↦ ∑ e ∈ (G.locallyFiniteNonLoop_iff.mp h v).toFinset,
    ((if G.src? e = some v then LinearMap.proj e else 0) -
      if G.tgt? e = some v then LinearMap.proj e else 0)

open Classical in
/-- The value of the dual coboundary at `v` is the outflow minus the inflow of `φ` at `v`, summed
over the non-loop edges at `v`. -/
@[simp]
theorem dualCoboundary_apply (φ : G.Edge → M) (v : G.Vertex) :
    G.dualCoboundary R M h φ v =
      ∑ e ∈ (G.locallyFiniteNonLoop_iff.mp h v).toFinset,
        ((if G.src? e = some v then φ e else 0) - if G.tgt? e = some v then φ e else 0) := by
  simp only [dualCoboundary, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    apply_ite (fun f : (G.Edge → M) →ₗ[R] M ↦ f φ), LinearMap.proj_apply, LinearMap.zero_apply]

open Classical in
/-- The outflow minus the inflow at `v` may be summed over any finite set of edges that contains
the non-loop edges at `v`. -/
theorem dualCoboundary_apply_eq_sum_of_subset (φ : G.Edge → M) (v : G.Vertex)
    (s : Finset G.Edge)
    (hs : {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)} ⊆ s) :
    G.dualCoboundary R M h φ v =
      ∑ e ∈ s, ((if G.src? e = some v then φ e else 0) - if G.tgt? e = some v then φ e else 0) := by
  rw [dualCoboundary_apply]
  refine Finset.sum_subset (fun e he ↦ hs (by simpa using he)) fun e _ he ↦ ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and, not_or] at he
  by_cases hst : G.src? e = G.tgt? e
  · simp [hst]
  · simp [(he hst).1, (he hst).2]

open Classical in
/-- On a graph with finitely many edges, the dual coboundary at `v` is the outflow minus the inflow
at `v`, summed over all edges. -/
theorem dualCoboundary_apply_eq_sum [Fintype G.Edge] (φ : G.Edge → M) (v : G.Vertex) :
    G.dualCoboundary R M h φ v =
      ∑ e, ((if G.src? e = some v then φ e else 0) - if G.tgt? e = some v then φ e else 0) :=
  G.dualCoboundary_apply_eq_sum_of_subset R M h φ v _ (by simp)

/-- The dual coboundary does not depend on the scalars: it agrees with the dual coboundary over
`ℤ`. -/
theorem dualCoboundary_eq_int (φ : G.Edge → M) :
    G.dualCoboundary R M h φ = G.dualCoboundary ℤ M h φ := by
  ext v
  simp

/-- The dual `H1cDual` of compactly supported first cohomology is the kernel of the dual
coboundary: the edge cochains with zero divergence at every vertex. For a commutative ring `R`,
`H1cDualEquivLinearMap` identifies it with the `R`-linear maps from `H1c R R h` to `M`. -/
noncomputable abbrev H1cDual := (G.dualCoboundary R M h).ker

open Classical in
/-- An edge cochain lies in `H1cDual` exactly when, at every vertex, its sum over the edges
leaving the vertex equals its sum over the edges entering it, ignoring loops. -/
@[simp high]
theorem mem_H1cDual_iff {φ : G.Edge → M} :
    φ ∈ G.H1cDual R M h ↔ ∀ v,
      ∑ e ∈ (G.locallyFiniteNonLoop_iff.mp h v).toFinset, (if G.src? e = some v then φ e else 0) =
        ∑ e ∈ (G.locallyFiniteNonLoop_iff.mp h v).toFinset,
          (if G.tgt? e = some v then φ e else 0) := by
  simp only [LinearMap.mem_ker, funext_iff, dualCoboundary_apply, Finset.sum_sub_distrib,
    Pi.zero_apply, sub_eq_zero]

/-- The dual coboundary commutes with additive maps of coefficients. -/
theorem dualCoboundary_map {N F : Type*} [AddCommGroup N] [Module R N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (φ : G.Edge → M) :
    G.dualCoboundary R N h (f ∘ φ) = f ∘ G.dualCoboundary R M h φ := by
  classical
  ext v
  simp [map_sum, apply_ite f]

/-- Edge cochains with zero divergence are carried to edge cochains with zero divergence by
additive maps of coefficients. -/
theorem comp_mem_H1cDual {N F : Type*} [AddCommGroup N] [Module R N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) {φ : G.Edge → M} (hφ : φ ∈ G.H1cDual R M h) :
    f ∘ φ ∈ G.H1cDual R N h := by
  rw [LinearMap.mem_ker, dualCoboundary_map, LinearMap.mem_ker.mp hφ]
  ext v
  simp

end DualCoboundary

section Duality

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {h : G.LocallyFiniteNonLoop}

variable (R M h) in
/-- The dual coboundary is minus the transpose of the compactly supported coboundary with
coefficients in `R`: pairing an edge cochain `φ` with the coboundary of a finitely supported
vertex cochain `c` gives minus the pairing of `c` with the dual coboundary of `φ`. -/
theorem linearCombination_comp_compactlySupportedCoboundary (φ : G.Edge → M) :
    Finsupp.linearCombination R φ ∘ₗ G.compactlySupportedCoboundary R R h =
      -Finsupp.linearCombination R (G.dualCoboundary R M h φ) := by
  classical
  refine Finsupp.lhom_ext fun v r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, Finsupp.linearCombination_single,
    dualCoboundary_apply]
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _
      (G.support_compactlySupportedCoboundary_single_subset R R h v r) _
      (fun e _ ↦ zero_smul R (φ e)), Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [compactlySupportedCoboundary_apply, Option.elim_finsuppSingle, sub_smul, ite_smul,
    zero_smul, smul_sub, smul_ite, smul_zero, neg_sub]

variable (R h) in
/-- Pointwise form of `linearCombination_comp_compactlySupportedCoboundary`: pairing `φ` with the
coboundary of `c` is minus pairing the dual coboundary of `φ` with `c`. -/
theorem linearCombination_compactlySupportedCoboundary (φ : G.Edge → M) (c : G.Vertex →₀ R) :
    Finsupp.linearCombination R φ (G.compactlySupportedCoboundary R R h c) =
      -Finsupp.linearCombination R (G.dualCoboundary R M h φ) c :=
  LinearMap.congr_fun (G.linearCombination_comp_compactlySupportedCoboundary R M h φ) c

variable (R h) in
/-- The value of the dual coboundary of `φ` at `v` is minus the pairing of `φ` with the coboundary
of the basis vertex cochain at `v`. -/
theorem dualCoboundary_apply_eq_neg_linearCombination (φ : G.Edge → M) (v : G.Vertex) :
    G.dualCoboundary R M h φ v =
      -Finsupp.linearCombination R φ
        (G.compactlySupportedCoboundary R R h (Finsupp.single v 1)) := by
  rw [linearCombination_compactlySupportedCoboundary, Finsupp.linearCombination_single, one_smul,
    neg_neg]

end Duality

section LinearDual

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {h : G.LocallyFiniteNonLoop}

/-- An edge cochain with zero dual coboundary pairs to zero with every coboundary. -/
private theorem range_le_ker_linearCombination (φ : G.H1cDual R M h) :
    (G.compactlySupportedCoboundary R R h).range ≤
      (Finsupp.linearCombination R (φ : G.Edge → M)).ker := by
  rw [LinearMap.range_le_ker_iff, linearCombination_comp_compactlySupportedCoboundary,
    LinearMap.mem_ker.mp φ.property, Finsupp.linearCombination_zero, neg_zero]

/-- Pairing with the values of a linear map on `H1c R R h` at the classes of the basis cochains
recovers the linear map on representatives. -/
private theorem linearCombination_eval_single (f : G.H1c R R h →ₗ[R] M) :
    Finsupp.linearCombination R (fun e ↦ f (Submodule.Quotient.mk (Finsupp.single e 1))) =
      f ∘ₗ (G.compactlySupportedCoboundary R R h).range.mkQ := by
  refine Finsupp.lhom_ext fun e r ↦ ?_
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.linearCombination_single, ← map_smul,
    ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]

/-- A linear map on `H1c R R h` determines an edge cochain by evaluation on the classes of the
basis cochains, and this cochain has zero dual coboundary. -/
private theorem dualCoboundary_eval_single (f : G.H1c R R h →ₗ[R] M) :
    G.dualCoboundary R M h (fun e ↦ f (Submodule.Quotient.mk (Finsupp.single e 1))) = 0 := by
  -- The cochain pairs to zero with every coboundary, since `mkQ` kills the range, so by the
  -- transpose identity it pairs to zero with every basis vertex cochain.
  have hpair := G.linearCombination_comp_compactlySupportedCoboundary R M h
    (fun e ↦ f (Submodule.Quotient.mk (Finsupp.single e 1)))
  rw [G.linearCombination_eval_single, LinearMap.comp_assoc, LinearMap.range_mkQ_comp,
    LinearMap.comp_zero, eq_comm, neg_eq_zero] at hpair
  ext v
  simpa only [Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply, Pi.zero_apply] using
    LinearMap.congr_fun hpair (Finsupp.single v 1)

variable (R M h) in
/-- For a commutative ring `R`, the dual `H1cDual R M h` of compactly supported first cohomology is
the module of `R`-linear maps from `H1c R R h` to `M`: an edge cochain with zero divergence acts on
a class by pairing with a representative. For `M = R` this is `Module.Dual R (G.H1c R R h)`. -/
noncomputable def H1cDualEquivLinearMap : G.H1cDual R M h ≃ₗ[R] (G.H1c R R h →ₗ[R] M) where
  toFun φ := (G.compactlySupportedCoboundary R R h).range.liftQ
    (Finsupp.linearCombination R (φ : G.Edge → M)) (G.range_le_ker_linearCombination φ)
  map_add' φ ψ := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun e r ↦ ?_)
    simp
  map_smul' a φ := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun e r ↦ ?_)
    simp [smul_comm r a]
  invFun f := ⟨fun e ↦ f (Submodule.Quotient.mk (Finsupp.single e 1)),
    G.dualCoboundary_eval_single f⟩
  left_inv φ := by
    ext e
    simp
  right_inv f :=
    Submodule.linearMap_qext _ (by rw [Submodule.liftQ_mkQ, G.linearCombination_eval_single])

/-- The linear map attached to `φ ∈ H1cDual R M h` pairs `φ` with a representative. -/
@[simp]
theorem H1cDualEquivLinearMap_apply_mk (φ : G.H1cDual R M h) (c : G.Edge →₀ R) :
    G.H1cDualEquivLinearMap R M h φ (Submodule.Quotient.mk c) =
      Finsupp.linearCombination R (φ : G.Edge → M) c := by
  simp [H1cDualEquivLinearMap]

/-- The edge cochain attached to a linear map on `H1c R R h` is its value on the classes of the
basis cochains. -/
@[simp]
theorem H1cDualEquivLinearMap_symm_apply_coe (f : G.H1c R R h →ₗ[R] M) (e : G.Edge) :
    ((G.H1cDualEquivLinearMap R M h).symm f : G.Edge → M) e =
      f (Submodule.Quotient.mk (Finsupp.single e 1)) := by
  simp [H1cDualEquivLinearMap]

end LinearDual

end TauCeti.OrientedGraphWithLegs
