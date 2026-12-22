/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.LinearAlgebra.LinearPMap

/-!
# The graph of the class map of a complex of modules

For a complex `K` of modules, the pairs `(x, h)` of a cycle `x` of degree `n` and its homology class
`h` form a submodule `K.moduleCatClassGraph n` of `K.X n × Hₙ(K)`: the graph of the class map
`HomologicalComplex.moduleCatKerHomologyClass`, a partial linear map from `K.X n`. It is useful
when a relation between homology modules is described by elements of complexes: that `x` is a cycle
of class `h` is one membership, and such pairs may be added and scaled.

## Main definitions

* `HomologicalComplex.moduleCatClassGraph`: the submodule of the pairs of a cycle and its class.

## Main results

* `CochainComplex.mem_moduleCatClassGraph_succ_zero_iff`,
  `CochainComplex.mem_moduleCatClassGraph_zero_zero_iff`: the cycles of class zero.
* `CategoryTheory.ShortComplex.ShortExact.δ_eq_of_mem_moduleCatClassGraph`: the connecting map of a
  short exact sequence of complexes, on these pairs.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 1.3.
-/

public section

open CategoryTheory

variable {R : Type*} [Ring R]

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat R) c)

/-- The submodule of `K.X n × Hₙ(K)` of the pairs `(x, h)` where `x` is a cycle of class `h`: the
graph of the class map `HomologicalComplex.moduleCatKerHomologyClass`, defined on the kernel of the
differential. -/
noncomputable def moduleCatClassGraph (n : ι) : Submodule R (K.X n × K.homology n) :=
  (LinearPMap.mk _ (K.moduleCatKerHomologyClass (n := n) rfl)).graph

variable {K} {n : ι}

/-- Membership in `HomologicalComplex.moduleCatClassGraph`. -/
lemma mem_moduleCatClassGraph_iff {m : ι} (hm : c.next n = m) {x : K.X n} {h : K.homology n} :
    (x, h) ∈ K.moduleCatClassGraph n ↔ ∃ z : LinearMap.ker (K.d n m).hom,
      (z : K.X n) = x ∧ K.moduleCatKerHomologyClass hm z = h := by
  subst hm
  exact LinearPMap.mem_graph_iff _

/-- Every homology class is the class of a cycle. -/
lemma exists_mem_moduleCatClassGraph (h : K.homology n) :
    ∃ x, (x, h) ∈ K.moduleCatClassGraph n :=
  LinearPMap.mem_range_iff.1 (K.moduleCatKerHomologyClass_surjective rfl h)

/-- An element killed by the differential out of degree `n` has a homology class. -/
lemma exists_mem_moduleCatClassGraph_of_d_eq_zero {x : K.X n} (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : ∃ h, (x, h) ∈ K.moduleCatClassGraph n :=
  ⟨_, (mem_moduleCatClassGraph_iff hm).2 ⟨⟨x, LinearMap.mem_ker.2 hx⟩, rfl, rfl⟩⟩

/-- An element with a homology class is a cycle. -/
lemma d_eq_zero_of_mem_moduleCatClassGraph {x : K.X n} {h : K.homology n}
    (hx : (x, h) ∈ K.moduleCatClassGraph n) (m : ι) : K.d n m x = 0 := by
  by_cases hm : c.Rel n m
  · obtain ⟨z, rfl, -⟩ := (mem_moduleCatClassGraph_iff (c.next_eq' hm)).1 hx
    exact LinearMap.mem_ker.1 z.property
  · rw [K.shape _ _ hm]
    -- The zero morphism vanishes on elements by definition.
    rfl

/-- A cycle has only one homology class. -/
lemma eq_of_mem_moduleCatClassGraph {x : K.X n} {h h' : K.homology n}
    (hx : (x, h) ∈ K.moduleCatClassGraph n) (hx' : (x, h') ∈ K.moduleCatClassGraph n) :
    h = h' :=
  LinearPMap.mem_graph_snd_inj _ hx hx' rfl

/-- A chain map sends a cycle to a cycle, of the image class. -/
lemma map_mem_moduleCatClassGraph {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L) {x : K.X n}
    {h : K.homology n} (hx : (x, h) ∈ K.moduleCatClassGraph n) :
    (φ.f n x, homologyMap φ n h) ∈ L.moduleCatClassGraph n := by
  obtain ⟨z, rfl, rfl⟩ := (mem_moduleCatClassGraph_iff rfl).1 hx
  exact (mem_moduleCatClassGraph_iff rfl).2
    ⟨_, rfl, (homologyMap_moduleCatKerHomologyClass rfl φ z).symm⟩

/-- An element has class zero exactly when it is a boundary. -/
lemma mem_moduleCatClassGraph_zero_iff {m : ι} (hm : c.prev n = m) {x : K.X n} :
    (x, 0) ∈ K.moduleCatClassGraph n ↔ ∃ y, K.d m n y = x := by
  rw [mem_moduleCatClassGraph_iff rfl]
  constructor
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨⟨_, y, rfl⟩, rfl⟩ := (K.exact_inclusion_moduleCatKerHomologyClass rfl hm z).1 hz
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl, (K.exact_inclusion_moduleCatKerHomologyClass rfl hm _).2 ⟨⟨_, y, rfl⟩, rfl⟩⟩

/-- A complex of modules is exact in degree `n` exactly when every cycle of degree `n` has class
zero. -/
lemma exactAt_iff_forall_mem_moduleCatClassGraph {m : ι} (hm : c.next n = m) :
    K.ExactAt n ↔ ∀ x, K.d n m x = 0 → (x, 0) ∈ K.moduleCatClassGraph n := by
  simp only [mem_moduleCatClassGraph_zero_iff rfl]
  rw [K.exactAt_iff_range_eq_ker rfl hm]
  exact ⟨fun h x hx ↦ h.ge hx, fun h ↦ (K.range_d_le_ker_d _ _ _).antisymm h⟩

end HomologicalComplex

namespace CochainComplex

variable {K : CochainComplex (ModuleCat R) ℕ}

/-- A cochain of positive degree has class zero exactly when it is a coboundary. -/
lemma mem_moduleCatClassGraph_succ_zero_iff {n : ℕ} {x : K.X (n + 1)} :
    (x, 0) ∈ K.moduleCatClassGraph (n + 1) ↔ ∃ y, K.d n (n + 1) y = x :=
  HomologicalComplex.mem_moduleCatClassGraph_zero_iff (by simp)

/-- A cochain of degree zero has class zero exactly when it vanishes. -/
lemma mem_moduleCatClassGraph_zero_zero_iff {x : K.X 0} :
    (x, 0) ∈ K.moduleCatClassGraph 0 ↔ x = 0 := by
  rw [HomologicalComplex.mem_moduleCatClassGraph_zero_iff rfl]
  refine ⟨?_, fun h ↦ ⟨0, by rw [h, map_zero]⟩⟩
  rintro ⟨y, rfl⟩
  rw [K.shape _ _ (by simp)]
  -- The zero morphism vanishes on elements by definition.
  rfl

end CochainComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {ι : Type*} {c : ComplexShape ι} {S : ShortComplex (HomologicalComplex (ModuleCat R) c)}

/-- **The connecting map, on cycles and their classes.** If `x₂` lifts a cycle of `S.X₃` of class
`h₃`, and its differential is the image of a cycle of `S.X₁` of class `h₁`, then the connecting map
sends `h₃` to `h₁`. -/
theorem δ_eq_of_mem_moduleCatClassGraph (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j)
    {x₂ : S.X₂.X i} {h₃ : S.X₃.homology i}
    (hx₂ : (S.g.f i x₂, h₃) ∈ S.X₃.moduleCatClassGraph i) {x₁ : S.X₁.X j}
    (h : S.f.f j x₁ = S.X₂.d i j x₂) {h₁ : S.X₁.homology j}
    (hx₁ : (x₁, h₁) ∈ S.X₁.moduleCatClassGraph j) : hS.δ i j hij h₃ = h₁ := by
  obtain ⟨z₃, hz₃, rfl⟩ := (HomologicalComplex.mem_moduleCatClassGraph_iff rfl).1 hx₂
  obtain ⟨z₁, rfl, rfl⟩ := (HomologicalComplex.mem_moduleCatClassGraph_iff rfl).1 hx₁
  rw [HomologicalComplex.moduleCatKerHomologyClass_apply,
    HomologicalComplex.moduleCatKerHomologyClass_apply]
  exact hS.moduleCat_δ_homologyπ i j hij _ x₂
    ((HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans hz₃).symm _
      (h ▸ congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _))

end CategoryTheory.ShortComplex.ShortExact
