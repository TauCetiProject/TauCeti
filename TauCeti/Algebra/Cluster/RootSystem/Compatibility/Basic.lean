/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Component

/-!
# The compatibility degree on almost-positive roots

Given a base `b` of a finite crystallographic reduced root system over a field of characteristic
zero, the compatibility degree `(α || β)` is the unique `ℕ`-valued function on pairs of
almost-positive roots `b.almostPosRoots` satisfying:
* `(-α_i || β) = max [β : α_i] 0` for every simple root `α_i` and `β ∈ b.almostPosRoots`;
* invariance under the bipartite almost-positive reflections `τ_x` (`x : Bool`).

Every almost-positive root lies in the `⟨τ_true, τ_false⟩`-orbit of a negative simple root, which
forces uniqueness; existence holds because an element of `⟨τ_true, τ_false⟩` sending `-α_i` to
`-α_j` matches the `i`-th coefficients with the `j`-th ones
(`RootPairing.Base.rootCoefficients_apply_eq_of_mem_closure`). The construction does not depend on
the chosen two-colouring of the Dynkin diagram.

## Main definitions

* `RootPairing.Base.compatibilityDegree`: the canonical compatibility degree `(α || β) : ℕ` on
  `b.almostPosRoots`.

## Main results

* `RootPairing.Base.existsUnique_compatibilityDegree`: existence and uniqueness of the
  compatibility degree on `b.almostPosRoots` for any two-colouring of the Dynkin diagram.
* `RootPairing.Base.compatibilityDegree_almostPosNegativeSimple`,
  `RootPairing.Base.compatibilityDegree_bipartiteAlmostPosReflection`: the defining axioms.
* `RootPairing.Base.compatibilityDegree_componentBase`: restriction to irreducible components.

## References

* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*,
  Annals of Mathematics 158 (2003), §3.1, equations (3.1) and (3.2).
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), Theorem 3.1(2), for the `⟨τ_true, τ_false⟩`-orbits.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

/-! ### Existence, uniqueness, and colouring independence of the compatibility degree -/

section CompatibilityDegree

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- Auxiliary compatibility degree constructed from a fixed two-colouring of the Dynkin diagram. -/
private def compatibilityDegreeOfColoring [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (α β : b.almostPosRoots) : ℕ :=
  let h := b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  let i := h.choose
  let g := h.choose_spec.choose
  (b.rootCoefficients (g⁻¹ β : ι) i).toNat

private theorem compatibilityDegreeOfColoring_eq_of_mem_closure [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {i : b.support}
    {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    {α : b.almostPosRoots} (hα : g (b.almostPosNegativeSimple i) = α) (β : b.almostPosRoots) :
    b.compatibilityDegreeOfColoring c α β = (b.rootCoefficients (g⁻¹ β : ι) i).toNat := by
  let hex := b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  let i₀ := hex.choose
  let g₀ := hex.choose_spec.choose
  have hg₀ : g₀ ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)) := hex.choose_spec.choose_spec.1
  have hα₀ : g₀ (b.almostPosNegativeSimple i₀) = α := hex.choose_spec.choose_spec.2
  have hdiff : (g₀⁻¹ * g) (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple i₀ := by
    rw [Equiv.Perm.mul_apply, hα, ← hα₀, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hmem : g₀⁻¹ * g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₀) hg
  have hcoeff := b.rootCoefficients_apply_eq_of_mem_closure c i i₀ hmem hdiff (g⁻¹ β)
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel_right] at hcoeff
  -- The degree is the truncated `i₀`-th coefficient of `g₀⁻¹ β` for the chosen `i₀` and `g₀`.
  rw [compatibilityDegreeOfColoring]
  exact congrArg Int.toNat hcoeff

private theorem compatibilityDegreeOfColoring_almostPosNegativeSimple [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (β : b.almostPosRoots) :
    b.compatibilityDegreeOfColoring c (b.almostPosNegativeSimple i) β =
      (b.rootCoefficients (β : ι) i).toNat := by
  simpa using b.compatibilityDegreeOfColoring_eq_of_mem_closure c (Subgroup.one_mem _)
    (Equiv.Perm.one_apply _) β

private theorem compatibilityDegreeOfColoring_bipartiteAlmostPosReflection [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (α β : b.almostPosRoots) :
    b.compatibilityDegreeOfColoring c
        (b.bipartiteAlmostPosReflection c x α) (b.bipartiteAlmostPosReflection c x β) =
      b.compatibilityDegreeOfColoring c α β := by
  obtain ⟨i, g, hg, hα⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  have hτ : b.bipartiteAlmostPosReflection c x ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)) :=
    Subgroup.subset_closure (by cases x <;> simp)
  have hα' : (b.bipartiteAlmostPosReflection c x * g) (b.almostPosNegativeSimple i) =
      b.bipartiteAlmostPosReflection c x α := by
    rw [Equiv.Perm.mul_apply, hα]
  rw [b.compatibilityDegreeOfColoring_eq_of_mem_closure c (Subgroup.mul_mem _ hτ hg) hα',
    b.compatibilityDegreeOfColoring_eq_of_mem_closure c hg hα]
  simp [mul_inv_rev]

private theorem compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {α β : b.almostPosRoots}
    (h : P.componentOf (α : ι) ≠ P.componentOf (β : ι)) :
    b.compatibilityDegreeOfColoring c α β = 0 := by
  obtain ⟨i, g, hg, hα⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  rw [b.compatibilityDegreeOfColoring_eq_of_mem_closure c hg hα]
  have hi : P.componentOf (i : ι) = P.componentOf (α : ι) := by
    have hcomp := b.componentOf_apply_of_mem_closure_bipartiteAlmostPosReflection c hg
      (b.almostPosNegativeSimple i)
    rw [hα, coe_almostPosNegativeSimple, P.componentOf_reflectionPerm] at hcomp
    exact hcomp.symm
  have hginv : P.componentOf ((g⁻¹ β : b.almostPosRoots) : ι) = P.componentOf (β : ι) :=
    b.componentOf_apply_of_mem_closure_bipartiteAlmostPosReflection c (Subgroup.inv_mem _ hg) β
  rw [b.rootCoefficients_eq_zero_of_componentOf_ne (by rw [hginv, hi]; exact h.symm)]
  rfl

private theorem existsUnique_compatibilityDegreeOfColoring [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    ∃! f : b.almostPosRoots → b.almostPosRoots → ℕ,
      (∀ i β, f (b.almostPosNegativeSimple i) β = (b.rootCoefficients (β : ι) i).toNat) ∧
      ∀ x α β, f (b.bipartiteAlmostPosReflection c x α) (b.bipartiteAlmostPosReflection c x β) =
        f α β := by
  refine ⟨b.compatibilityDegreeOfColoring c,
    ⟨b.compatibilityDegreeOfColoring_almostPosNegativeSimple c,
      b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection c⟩,
    fun f ⟨hneg, hτ⟩ ↦ ?_⟩
  funext α β
  have hclosure : ∀ g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)),
      ∀ u v, f (g u) (g v) = f u v := by
    intro g hg u v
    exact b.apply_eq_of_mem_closure_bipartiteAlmostPosReflection c
      (f := fun p : b.almostPosRoots × b.almostPosRoots ↦ f p.1 p.2)
      (fun x p ↦ hτ x p.1 p.2) hg (u, v)
  obtain ⟨i, g, hg, hα⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  rw [b.compatibilityDegreeOfColoring_eq_of_mem_closure c hg hα, ← hneg i (g⁻¹ β),
    ← hclosure g hg (b.almostPosNegativeSimple i) (g⁻¹ β), hα]
  simp

/-- Any two two-colourings of the Dynkin diagram produce the exact same compatibility degree. -/
private theorem compatibilityDegreeOfColoring_eq [DecidableEq ι]
    (c₁ c₂ : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    b.compatibilityDegreeOfColoring c₁ = b.compatibilityDegreeOfColoring c₂ := by
  refine (b.existsUnique_compatibilityDegreeOfColoring c₂).unique ?_
    ⟨b.compatibilityDegreeOfColoring_almostPosNegativeSimple c₂,
      b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection c₂⟩
  refine ⟨b.compatibilityDegreeOfColoring_almostPosNegativeSimple c₁, fun x α β ↦ ?_⟩
  by_cases hcomp : P.componentOf (α : ι) = P.componentOf (β : ι)
  · let C := P.componentOf (α : ι)
    let αC := b.almostPosComponentEquiv C ⟨α, rfl⟩
    let βC := b.almostPosComponentEquiv C ⟨β, hcomp.symm⟩
    have hα : α = (b.almostPosComponentEquiv C).symm αC := by simp [αC]
    have hβ : β = (b.almostPosComponentEquiv C).symm βC := by simp [βC]
    have hpre := RootPairing.preconnected_graph_coxeterMatrixOfBase
      (P.componentPairing C) (b.componentBase C)
    obtain ⟨y, hy⟩ : ∃ y, (b.componentBase C).bipartiteAlmostPosReflection
        (b.coloringComponent c₂ C) x =
      (b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c₁ C) y := by
      rcases (b.coloringComponent c₁ C).eq_or_eq_recolorOfEquiv_boolNot hpre
          (b.coloringComponent c₂ C) with he | he
      · exact ⟨x, by rw [he]⟩
      · exact ⟨!x, by rw [he, bipartiteAlmostPosReflection_recolorOfEquiv_boolNot]⟩
    rw [hα, hβ, b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
      b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm, hy,
      ← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
      ← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
      b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection]
  · rw [b.compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne c₁ hcomp,
      b.compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne c₁ (by simpa using hcomp)]

/-- The **compatibility degree** `(α || β)` on `b.almostPosRoots`, uniquely characterized by
`(-α_i || β) = max [β : α_i] 0` and invariance under the bipartite reflections `τ_x`. -/
def compatibilityDegree (α β : b.almostPosRoots) : ℕ :=
  open scoped Classical in
  b.compatibilityDegreeOfColoring
    (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some α β

/-- `b.compatibilityDegree` is the auxiliary degree of any colouring `c`, for any instance of
`DecidableEq ι`: the definition uses the classical instance, and any two instances of
`DecidableEq ι` are equal (`Subsingleton.elim`). -/
private theorem compatibilityDegree_eq_compatibilityDegreeOfColoring [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    b.compatibilityDegree = b.compatibilityDegreeOfColoring c := by
  obtain rfl : ‹DecidableEq ι› = Classical.decEq ι := Subsingleton.elim _ _
  classical
  exact b.compatibilityDegreeOfColoring_eq _ c

/-- Compatibility degree from a negative simple root: `(-α_i || β) = max [β : α_i] 0`. -/
theorem compatibilityDegree_almostPosNegativeSimple (i : b.support) (β : b.almostPosRoots) :
    b.compatibilityDegree (b.almostPosNegativeSimple i) β =
      (b.rootCoefficients (β : ι) i).toNat := by
  classical
  exact b.compatibilityDegreeOfColoring_almostPosNegativeSimple _ i β

/-- Compatibility degree is invariant under every bipartite reflection `τ_x`. -/
@[simp]
theorem compatibilityDegree_bipartiteAlmostPosReflection [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (α β : b.almostPosRoots) :
    b.compatibilityDegree (b.bipartiteAlmostPosReflection c x α)
        (b.bipartiteAlmostPosReflection c x β) =
      b.compatibilityDegree α β := by
  rw [b.compatibilityDegree_eq_compatibilityDegreeOfColoring c]
  exact b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection c x α β

/-- Compatibility degree is invariant under the subgroup generated by `τ_true` and `τ_false`. -/
theorem compatibilityDegree_eq_of_mem_closure [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (α β : b.almostPosRoots) :
    b.compatibilityDegree (g α) (g β) = b.compatibilityDegree α β := by
  exact b.apply_eq_of_mem_closure_bipartiteAlmostPosReflection c
    (f := fun p : b.almostPosRoots × b.almostPosRoots ↦ b.compatibilityDegree p.1 p.2)
    (fun x p ↦ b.compatibilityDegree_bipartiteAlmostPosReflection c x p.1 p.2) hg (α, β)

/-- **Existence and uniqueness of the compatibility degree** (Fomin–Zelevinsky, *Y-systems and
generalized associahedra*, §3.1, equations (3.1) and (3.2)): for any two-colouring `c` of the
Dynkin diagram, `b.compatibilityDegree` is the unique function
`b.almostPosRoots → b.almostPosRoots → ℕ` satisfying `(-α_i || β) = max [β : α_i] 0` and
`τ_x`-invariance. Uniqueness uses that every `⟨τ_true, τ_false⟩`-orbit meets the negative simple
roots (*Cluster algebras II*, Theorem 3.1(2)). -/
theorem existsUnique_compatibilityDegree [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    ∃! f : b.almostPosRoots → b.almostPosRoots → ℕ,
      (∀ i β, f (b.almostPosNegativeSimple i) β = (b.rootCoefficients (β : ι) i).toNat) ∧
      ∀ x α β, f (b.bipartiteAlmostPosReflection c x α) (b.bipartiteAlmostPosReflection c x β) =
        f α β := by
  obtain ⟨_, _, hunique⟩ := b.existsUnique_compatibilityDegreeOfColoring c
  refine ⟨b.compatibilityDegree, ⟨b.compatibilityDegree_almostPosNegativeSimple,
    b.compatibilityDegree_bipartiteAlmostPosReflection c⟩, fun f hf ↦ ?_⟩
  exact (hunique f hf).trans (hunique _ ⟨b.compatibilityDegree_almostPosNegativeSimple,
    b.compatibilityDegree_bipartiteAlmostPosReflection c⟩).symm

/-- Two negative simple roots have compatibility degree zero. -/
@[simp]
theorem compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple (i j : b.support) :
    b.compatibilityDegree (b.almostPosNegativeSimple i) (b.almostPosNegativeSimple j) = 0 := by
  classical
  rw [compatibilityDegree_almostPosNegativeSimple, coe_almostPosNegativeSimple,
    b.rootCoefficients_reflectionPerm_self, b.rootCoefficients_coe, Pi.neg_apply, Pi.single_apply]
  split_ifs <;> decide

/-- The compatibility degree of `-α_i` with a simple root `α_j` is `1` when `i = j` and `0`
otherwise. -/
@[simp]
theorem compatibilityDegree_almostPosNegativeSimple_almostPosSimple [DecidableEq ι]
    (i j : b.support) :
    b.compatibilityDegree (b.almostPosNegativeSimple i) (b.almostPosSimple j) =
      if i = j then 1 else 0 := by
  rw [compatibilityDegree_almostPosNegativeSimple, coe_almostPosSimple, b.rootCoefficients_coe,
    Pi.single_apply, eq_comm]
  split_ifs <;> decide

/-- Every almost-positive root has compatibility degree zero with itself. -/
@[simp]
theorem compatibilityDegree_self (α : b.almostPosRoots) :
    b.compatibilityDegree α α = 0 := by
  classical
  let c := (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some
  obtain ⟨i, g, hg, rfl⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  rw [b.compatibilityDegree_eq_of_mem_closure c hg,
    compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple]

/-- Almost-positive roots in distinct irreducible components have compatibility degree zero. -/
theorem compatibilityDegree_eq_zero_of_componentOf_ne {α β : b.almostPosRoots}
    (h : P.componentOf (α : ι) ≠ P.componentOf (β : ι)) :
    b.compatibilityDegree α β = 0 := by
  classical
  exact b.compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne _ h

/-- Restricting to an irreducible component preserves the compatibility degree. -/
theorem compatibilityDegree_componentBase (C : P.Component)
    (α β : (b.componentBase C).almostPosRoots) :
    (b.componentBase C).compatibilityDegree α β =
      b.compatibilityDegree ((b.almostPosComponentEquiv C).symm α)
        ((b.almostPosComponentEquiv C).symm β) := by
  classical
  let c := (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some
  let f : (b.componentBase C).almostPosRoots → (b.componentBase C).almostPosRoots → ℕ :=
    fun x y ↦ b.compatibilityDegree ((b.almostPosComponentEquiv C).symm x)
      ((b.almostPosComponentEquiv C).symm y)
  have hf : f = (b.componentBase C).compatibilityDegree :=
    ((b.componentBase C).existsUnique_compatibilityDegree (b.coloringComponent c C)).unique
      ⟨fun i y ↦ by
        dsimp only [f]
        rw [b.almostPosComponentEquiv_symm_almostPosNegativeSimple,
          b.compatibilityDegree_almostPosNegativeSimple, b.coe_almostPosComponentEquiv_symm,
          b.rootCoefficients_componentBase C y.val i],
        fun x u v ↦ by
          dsimp only [f]
          rw [← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
            ← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
            b.compatibilityDegree_bipartiteAlmostPosReflection]⟩
      ⟨(b.componentBase C).compatibilityDegree_almostPosNegativeSimple,
        (b.componentBase C).compatibilityDegree_bipartiteAlmostPosReflection
          (b.coloringComponent c C)⟩
  exact congrFun (congrFun hf.symm α) β

end CompatibilityDegree

end RootPairing.Base
