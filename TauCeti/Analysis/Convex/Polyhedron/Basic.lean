/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Topology.Order.Interval.Basic

/-!
# Convex polyhedra

A *convex polyhedron* in a real topological vector space is the solution set of finitely many
non-strict affine inequalities `g i x ≤ 0`, the `g i` being continuous affine functionals. This
file introduces that predicate and the three closure properties a piecewise-linear calculus needs:
a convex polyhedron is closed and convex, a finite intersection of convex polyhedra is one, and
the preimage of one under a continuous affine map is one.

Those last two are exactly what makes the cells of a piecewise-affine decomposition composable:
composing two piecewise-affine maps refines the source decomposition by pulling the target cells
back along the affine pieces, and both operations must stay inside the class of cells.

Near each of its points a convex polyhedron is a translate of a polyhedral cone, cut out by the
inequalities that are equalities at the point. This is what makes the germ of a piecewise-affine
map at a point conical.

The name is deliberately *not* `IsPolyhedron`. In piecewise-linear topology a polyhedron is a
much weaker notion — a subset that is locally a cone, so a locally finite union of simplices,
which need not be convex. The convex sets defined here are the *cells* out of which such a
polyhedron is assembled.

## Main definitions

* `TauCeti.IsConvexPolyhedron`: the solution set of finitely many non-strict affine inequalities.

## Main results

* `TauCeti.isConvexPolyhedron_setOf_forall`: the defining form, with the inequalities indexed by
  an arbitrary finite type rather than by `Fin n`.
* `TauCeti.convex_setOf_mem_and_forall_le` and `TauCeti.convex_setOf_forall_le`: the points of an
  affine subspace, or of the whole space, that satisfy a family of affine inequalities form a
  convex set, also for an infinite family.
* `TauCeti.isConvexPolyhedron_setOf_apply_eq`: the level set of a continuous affine functional
  is a convex polyhedron.
* `TauCeti.IsConvexPolyhedron.isClosed` and `TauCeti.IsConvexPolyhedron.convex`: a convex
  polyhedron is closed and convex, which is what its name claims.
* `TauCeti.IsConvexPolyhedron.inter`: an intersection of two convex polyhedra is one.
* `TauCeti.IsConvexPolyhedron.preimage`: the preimage of a convex polyhedron under a continuous
  affine map is one.
* `TauCeti.IsConvexPolyhedron.exists_cone`: near each of its points, a convex polyhedron is the
  translate of a polyhedral cone.
-/

public section

open Set Topology

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {s t : Set E}

/-- A *convex polyhedron* is the solution set of finitely many non-strict affine inequalities,
the inequalities being given by continuous affine functionals. -/
def IsConvexPolyhedron (s : Set E) : Prop :=
  ∃ (n : ℕ) (g : Fin n → (E →ᴬ[ℝ] ℝ)), s = {x | ∀ i, g i x ≤ 0}

/-- The finite affine inequalities characterizing a convex polyhedron. -/
theorem isConvexPolyhedron_iff :
    IsConvexPolyhedron s ↔
      ∃ (n : ℕ) (g : Fin n → (E →ᴬ[ℝ] ℝ)), s = {x | ∀ i, g i x ≤ 0} := Iff.rfl

/-- The solution set of a finite family of non-strict affine inequalities, indexed by an arbitrary
finite type, is a convex polyhedron. This is the form in which the definition is used: the
constructions below produce their inequalities indexed by sums and products of index types. -/
theorem isConvexPolyhedron_setOf_forall {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) :
    IsConvexPolyhedron {x : E | ∀ i, g i x ≤ 0} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, g ∘ e.symm, by simp [e.symm.forall_congr_left]⟩

/-- A single non-strict affine inequality cuts out a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_le (g : E →ᴬ[ℝ] ℝ) : IsConvexPolyhedron {x : E | g x ≤ 0} :=
  ⟨1, fun _ => g, by ext x; simp⟩

/-- A non-strict inequality `g x ≤ h x` between two continuous affine functionals cuts out a
convex polyhedron. -/
theorem isConvexPolyhedron_setOf_apply_le_apply (g h : E →ᴬ[ℝ] ℝ) :
    IsConvexPolyhedron {x : E | g x ≤ h x} :=
  ⟨1, fun _ => g - h, by ext x; simp [ContinuousAffineMap.sub_apply]⟩

/-- The whole space is a convex polyhedron: it is cut out by the empty family of inequalities. -/
theorem isConvexPolyhedron_univ : IsConvexPolyhedron (univ : Set E) :=
  ⟨0, Fin.elim0, by ext x; simp⟩

/-- A convex polyhedron is closed, being an intersection of preimages of `Set.Iic 0` under
continuous maps. -/
theorem IsConvexPolyhedron.isClosed (h : IsConvexPolyhedron s) : IsClosed s := by
  obtain ⟨n, g, rfl⟩ := h
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (g i).continuous continuous_const

/-- The points of an affine subspace `A` that satisfy a family of affine inequalities `g j x ≤ 0`
form a convex set. -/
theorem convex_setOf_mem_and_forall_le {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (A : AffineSubspace ℝ V) (g : ι → (V →ᵃ[ℝ] ℝ)) :
    Convex ℝ {x | x ∈ A ∧ ∀ j, g j x ≤ 0} := by
  rw [ofPred_and, SetLike.setOfPred_mem_eq, ofPred_forall]
  exact A.convex.inter (convex_iInter fun j => (convex_Iic (0 : ℝ)).affine_preimage (g j))

/-- The solution set of a family of affine inequalities `g j x ≤ 0` is convex. -/
theorem convex_setOf_forall_le {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (g : ι → (V →ᵃ[ℝ] ℝ)) :
    Convex ℝ {x | ∀ j, g j x ≤ 0} := by
  simpa using convex_setOf_mem_and_forall_le ⊤ g

/-- A convex polyhedron is convex, being the solution set of a family of affine inequalities. -/
theorem IsConvexPolyhedron.convex (h : IsConvexPolyhedron s) : Convex ℝ s := by
  obtain ⟨n, g, rfl⟩ := h
  exact convex_setOf_forall_le fun i => (g i).toAffineMap

/-- An intersection of two convex polyhedra is a convex polyhedron: concatenate the two families
of defining inequalities. -/
theorem IsConvexPolyhedron.inter (hs : IsConvexPolyhedron s) (ht : IsConvexPolyhedron t) :
    IsConvexPolyhedron (s ∩ t) := by
  obtain ⟨n, g, rfl⟩ := hs
  obtain ⟨m, h, rfl⟩ := ht
  simpa [Sum.forall, ofPred_and] using isConvexPolyhedron_setOf_forall (Sum.elim g h)

/-- A level set `{x | g x = c}` of a continuous affine functional is a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_apply_eq (g : E →ᴬ[ℝ] ℝ) (c : ℝ) :
    IsConvexPolyhedron {x : E | g x = c} := by
  have h₁ : IsConvexPolyhedron {x : E | g x ≤ c} := by
    convert isConvexPolyhedron_setOf_apply_le_apply g (ContinuousAffineMap.const ℝ E c) using 1
    ext x
    simp
  have h₂ : IsConvexPolyhedron {x : E | c ≤ g x} := by
    convert isConvexPolyhedron_setOf_apply_le_apply (ContinuousAffineMap.const ℝ E c) g using 1
    ext x
    simp
  have heq : {x : E | g x = c} = {x | g x ≤ c} ∩ {x | c ≤ g x} := by
    ext x
    simp [le_antisymm_iff]
  rw [heq]
  exact h₁.inter h₂

/-- A closed lower half-line in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_Iic (a : ℝ) : IsConvexPolyhedron (Iic a) := by
  simpa [Iic_def] using
    isConvexPolyhedron_setOf_apply_le_apply (.id ℝ ℝ) (.const ℝ ℝ a)

/-- A closed upper half-line in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_Ici (a : ℝ) : IsConvexPolyhedron (Ici a) := by
  simpa [Ici_def] using
    isConvexPolyhedron_setOf_apply_le_apply (.const ℝ ℝ a) (.id ℝ ℝ)

/-- A closed bounded interval in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_Icc (a b : ℝ) : IsConvexPolyhedron (Icc a b) :=
  (isConvexPolyhedron_Ici a).inter (isConvexPolyhedron_Iic b)

/-- A subset of the real line is a convex polyhedron exactly when it is closed and
order-connected. -/
theorem isConvexPolyhedron_real_iff {s : Set ℝ} :
    IsConvexPolyhedron s ↔ IsClosed s ∧ s.OrdConnected := by
  refine ⟨fun h ↦ ⟨h.isClosed, convex_iff_ordConnected.mp h.convex⟩, ?_⟩
  rintro ⟨hs, hconn⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [← Icc_eq_empty_of_lt (by norm_num : (0 : ℝ) < 1)]
    exact isConvexPolyhedron_Icc 1 0
  by_cases hb : BddBelow s ∧ BddAbove s
  · rw [eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨hne, hconn.isPreconnected⟩ hb.1 hb.2 hs]
    exact isConvexPolyhedron_Icc _ _
  · rcases hconn.eq_Ici_or_eq_Iic_or_eq_univ hs hb with ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
    · exact isConvexPolyhedron_Ici a
    · exact isConvexPolyhedron_Iic b
    · exact isConvexPolyhedron_univ

/-- The preimage of a convex polyhedron under a continuous affine map is a convex polyhedron:
precompose each defining inequality with the map. -/
theorem IsConvexPolyhedron.preimage {u : Set F} (hu : IsConvexPolyhedron u) (A : E →ᴬ[ℝ] F) :
    IsConvexPolyhedron (A ⁻¹' u) := by
  obtain ⟨n, g, rfl⟩ := hu
  exact ⟨n, fun i => (g i).comp A, by ext x; simp⟩

/-- **A convex polyhedron is a cone near each of its points.** For a point `x` of a convex
polyhedron `s` there is a convex polyhedron `K` which is a cone (closed under multiplication by
nonnegative scalars) such that `s` lies in the translate `x + K`, and agrees with it near `x`.
The cone is cut out by the linear parts of the inequalities of `s` that are equalities at `x`;
the other inequalities are strict at `x`, so they still hold near `x`. -/
theorem IsConvexPolyhedron.exists_cone [IsTopologicalAddGroup E] {x : E}
    (hs : IsConvexPolyhedron s) (hx : x ∈ s) :
    ∃ K : Set E, IsConvexPolyhedron K ∧ (∀ c : ℝ, 0 ≤ c → ∀ v ∈ K, c • v ∈ K) ∧
      (∀ y ∈ s, y - x ∈ K) ∧ ∀ᶠ y in 𝓝 x, y - x ∈ K → y ∈ s := by
  obtain ⟨n, g, rfl⟩ := hs
  -- The inequalities that are equalities at `x`, read through their linear parts.
  let ℓ (i : {i // g i x = 0}) : E →ᴬ[ℝ] ℝ := (g i).contLinear.toContinuousAffineMap
  have hℓ (i : {i // g i x = 0}) (y : E) : ℓ i (y - x) = g i y := by
    simpa [ℓ, i.property] using (g i).contLinear_apply_vsub y x
  refine ⟨{v | ∀ i, ℓ i v ≤ 0}, isConvexPolyhedron_setOf_forall ℓ, fun c hc v hv i => ?_,
    fun y hy i => (hℓ i y).symm ▸ hy i, ?_⟩
  · simpa [ℓ] using mul_nonpos_of_nonneg_of_nonpos hc (hv i)
  -- The remaining inequalities are strict at `x`, hence near `x`.
  have hstrict : ∀ᶠ y in 𝓝 x, ∀ i, g i x ≠ 0 → g i y < 0 :=
    Filter.eventually_all.2 fun i => Filter.eventually_imp_distrib_left.2 fun hi =>
      (g i).continuous.continuousAt.eventually_lt continuousAt_const ((hx i).lt_of_ne hi)
  filter_upwards [hstrict] with y hy hyK i
  by_cases hi : g i x = 0
  · exact hℓ ⟨i, hi⟩ y ▸ hyK ⟨i, hi⟩
  · exact (hy i hi).le

end TauCeti
