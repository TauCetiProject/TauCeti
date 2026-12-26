/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.BaseChange.DefinedOver
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Matrix.StdBasis
import TauCeti.RepresentationTheory.BaseChange.Descent
import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Irreducible

/-!
# Irreducible representations defined over a finite extension

Let `K` be an algebraically closed field, `E` a subfield of `K`, and `ρ` a finite-dimensional
irreducible representation of a monoid `G` over `K`. Then `ρ` is defined over a finite extension of
`E` in `K` if and only if the operators `ρ g` span a finite-dimensional `E`-subspace of `End_K(V)`,
that is, if and only if `G` acts through a finite-dimensional `E`-algebra
(`Representation.isDefinedOverFiniteExtension_iff_finiteDimensional_span`).

For the proof, let `Ē` be the algebraic closure of `E` in `K`. The orbits of `G` span
finite-dimensional `Ē`-subspaces, so `V` contains an irreducible `Ē`-subrepresentation `S`. By
Burnside's theorem `S` is absolutely irreducible, so `K ⊗ S → V` is bijective. Finitely many `ρ g`
span the others over `E`, and their matrix coefficients in a basis of `S` lie in a finite extension
of `E`.

The hypotheses are needed.
* The field `K` must be algebraically closed. Let `D` be a quaternion division algebra over `E`,
  and let `K` be the function field of the conic attached to `D`. The group `Dˣ` acts irreducibly
  on `K²`, and its operators span the algebra `D`. But `E` is algebraically closed in `K`, and `D`
  is not split by `E`.
* The condition on the span excludes the character of `ℤ` sending `1` to a transcendental element.
* If `ρ` is not irreducible, then the span can be finite-dimensional without `ρ` being defined over
  a finite extension of `E`: for `t` transcendental, let `(a, b) ∈ ℤ²` act on `K²` by the unipotent
  matrix with upper right entry `a + b t`.

The condition on the span passes to subrepresentations and quotients, and it implies that all the
eigenvalues of the `ρ g` are algebraic over `E`.

## Main results

* `Representation.isDefinedOverFiniteExtension_iff_finiteDimensional_span`: the criterion.
* `Representation.IsDefinedOverFiniteExtension.finiteDimensional_span_range`: one implication, for
  every finite-dimensional representation over any field `K`.
* `Representation.IntertwiningMap.finiteDimensional_span_range_of_injective`,
  `Representation.IntertwiningMap.finiteDimensional_span_range_of_surjective`: the condition on the
  span passes to subrepresentations and quotients.
* `Representation.isAlgebraic_of_hasEigenvalue`: the eigenvalues are algebraic over `E`.

## References

* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  §29.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §9.1, Lemma 9.2, where the argument is applied to modules
  over a Hecke algebra.
-/

public section

open Module

namespace Representation

variable {E K G V : Type*} [Field E] [Field K] [Algebra E K] [Monoid G] [AddCommGroup V]
  [Module K V] [Module E V] [IsScalarTower E K V] {ρ : Representation K G V}

section SpanRange

/-! ### The `E`-span of the operators -/

variable {W : Type*} [AddCommGroup W] [Module K W] [Module E W] [IsScalarTower E K W]
  {σ : Representation K G W}

/-- If every `E`-linear relation between the operators `ρ g` holds between the operators `σ g`, and
the `ρ g` span a finite-dimensional `E`-space, then so do the `σ g`. -/
private theorem finiteDimensional_span_range_of_forall_linearCombination
    (h : ∀ c : G →₀ E, Finsupp.linearCombination E ρ c = 0 → Finsupp.linearCombination E σ c = 0)
    [FiniteDimensional E (Submodule.span E (Set.range ρ))] :
    FiniteDimensional E (Submodule.span E (Set.range σ)) := by
  rw [← Finsupp.range_linearCombination] at *
  let e := (Finsupp.linearCombination E ρ).quotKerEquivRange
  have := e.symm.finiteDimensional
  exact .of_surjective (Submodule.liftQ (Finsupp.linearCombination E ρ).ker
    (Finsupp.linearCombination E σ).rangeRestrict fun c hc ↦ Subtype.ext (h c hc))
      fun ⟨_, c, hc⟩ ↦ ⟨Submodule.Quotient.mk c, Subtype.ext hc⟩

private theorem apply_linearCombination (f : ρ.IntertwiningMap σ) (c : G →₀ E) (v : V) :
    f (Finsupp.linearCombination E ρ c v) = Finsupp.linearCombination E σ c (f v) := by
  have hsmul (a : E) (x : V) : f (a • x) = a • f x :=
    (f.toLinearMap.restrictScalars E).map_smul a x
  simp [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, hsmul,
    f.isIntertwining]

/-- If the operators of `ρ` span a finite-dimensional `E`-space, so do those of a quotient. -/
theorem IntertwiningMap.finiteDimensional_span_range_of_surjective (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) [FiniteDimensional E (Submodule.span E (Set.range ρ))] :
    FiniteDimensional E (Submodule.span E (Set.range σ)) :=
  finiteDimensional_span_range_of_forall_linearCombination (ρ := ρ) fun c hc ↦
    LinearMap.ext <| hf.forall.2 fun v ↦ by
      rw [← apply_linearCombination f, hc]
      simp

/-- If the operators of `σ` span a finite-dimensional `E`-space, so do those of a
subrepresentation. -/
theorem IntertwiningMap.finiteDimensional_span_range_of_injective (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) [FiniteDimensional E (Submodule.span E (Set.range σ))] :
    FiniteDimensional E (Submodule.span E (Set.range ρ)) :=
  finiteDimensional_span_range_of_forall_linearCombination (ρ := σ) fun c hc ↦
    LinearMap.ext fun v ↦ hf <| by
      rw [apply_linearCombination f, hc]
      simp

/-- If the operators `ρ g` span a finite-dimensional `E`-space, their eigenvalues are algebraic over
`E`. -/
theorem isAlgebraic_of_hasEigenvalue [FiniteDimensional E (Submodule.span E (Set.range ρ))] {g : G}
    {μ : K} (hμ : End.HasEigenvalue (ρ g) μ) : IsAlgebraic E μ := by
  have hint : IsIntegral E (ρ g) := by
    refine .of_mem_of_fg (Algebra.adjoin E (Set.range ρ)) ?_ _ (Algebra.subset_adjoin ⟨g, rfl⟩)
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq,
      MonoidHom.coe_mrange]
    exact (Submodule.fg_top _).1 Module.Finite.fg_top
  refine ⟨minpoly E (ρ g), minpoly.ne_zero hint, ?_⟩
  rw [← Polynomial.eval_map_algebraMap]
  exact (End.isRoot_of_hasEigenvalue hμ).dvd (minpoly.dvd_map_of_isScalarTower E K (ρ g))

end SpanRange

/-! ### Finite-dimensional irreducible representations -/

/-- The operators of a finite-dimensional representation defined over a finite extension of `E`
span a finite-dimensional `E`-space. -/
theorem IsDefinedOverFiniteExtension.finiteDimensional_span_range [FiniteDimensional K V]
    (h : ρ.IsDefinedOverFiniteExtension E) :
    FiniteDimensional E (Submodule.span E (Set.range ρ)) := by
  obtain ⟨F, _, hF⟩ := isDefinedOverFiniteExtension_iff.1 h
  obtain ⟨ι, b, hb⟩ := isDefinedOver_iff_exists_basis.1 hF
  have : Finite ι := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  classical
  -- The operators lie in the `F`-span of the matrix units of `b`, which is finite over `E`.
  let M := Submodule.span F (Set.range (b.linearMap b))
  have : FiniteDimensional F M := .span_of_finite F (Set.finite_range _)
  have : FiniteDimensional E (M.restrictScalars E) := FiniteDimensional.trans E F M
  refine Submodule.finiteDimensional_of_le (S₂ := M.restrictScalars E) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  refine ((b.linearMap b).mem_span_range_iff_forall_repr_mem (A := F) _).2 fun p ↦ ?_
  simpa [LinearMap.toMatrix_apply] using hb g p.2 p.1

/-- An irreducible representation over an algebraically closed field `K` is defined over the
algebraic closure in `K` of a subfield `E`, when its operators span a finite-dimensional
`E`-space. -/
private theorem isDefinedOver_algebraicClosure [IsAlgClosed K] [hρ : ρ.IsIrreducible]
    (h : FiniteDimensional E (Submodule.span E (Set.range ρ))) :
    ρ.IsDefinedOver (algebraicClosure E K) := by
  have := IsAlgClosure.isAlgClosed E (K := algebraicClosure E K)
  have : IsScalarTower E (algebraicClosure E K) V :=
    .of_algebraMap_smul fun r x ↦ algebraMap_smul K r x
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- Every orbit spans a finite-dimensional space over the algebraic closure of `E`.
  have hfin (v : V) : (ρ.restrictScalars (algebraicClosure E K)).IsGFinite v := by
    obtain ⟨T, -, hTspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
      ((Submodule.fg_top _).1 h.fg_top)
    let O := Submodule.span (algebraicClosure E K) (LinearMap.applyₗ' E v '' (T : Set (End K V)))
    have : FiniteDimensional (algebraicClosure E K) O := .span_of_finite _ (T.finite_toSet.image _)
    refine .of_forall_apply_mem (W := O) fun g ↦ ?_
    have hg : ρ g ∈ Submodule.span E (T : Set (End K V)) :=
      hTspan ▸ Submodule.subset_span ⟨g, rfl⟩
    have hgv := Submodule.mem_map_of_mem (f := LinearMap.applyₗ' E v) hg
    rw [Submodule.map_span] at hgv
    simpa [O] using Submodule.span_le_restrictScalars E (algebraicClosure E K) _ hgv
  obtain ⟨S, -, hS⟩ := exists_isIrreducible_subrepresentation_of_isGFinite (hfin v) hv
  have : FiniteDimensional (algebraicClosure E K) S.toSubmodule := by
    have := hS.nontrivial
    obtain ⟨s, hs⟩ := exists_ne (0 : S.toSubmodule)
    exact hS.finiteDimensional_of_isGFinite
      ((S.isGFinite_toRepresentation_iff s).2 (hfin s)) hs
  exact isDefinedOver_iff.2
    ⟨S, isBaseChange_subtype_of_isAbsolutelyIrreducible hS.isAbsolutelyIrreducible⟩

/-- **Rationality of an irreducible representation over a finite extension.** Let `ρ` be a
finite-dimensional irreducible representation over an algebraically closed field `K`, and let `E`
be a subfield of `K`. Then `ρ` is defined over a finite extension of `E` in `K` if and only if its
operators span a finite-dimensional `E`-space. -/
theorem isDefinedOverFiniteExtension_iff_finiteDimensional_span [IsAlgClosed K]
    [FiniteDimensional K V] [ρ.IsIrreducible] :
    ρ.IsDefinedOverFiniteExtension E ↔
      FiniteDimensional E (Submodule.span E (Set.range ρ)) := by
  refine ⟨fun h ↦ h.finiteDimensional_span_range, fun h ↦ ?_⟩
  -- In some basis `b`, the matrix coefficients of all the `ρ g` are algebraic over `E`.
  obtain ⟨ι, b, hb⟩ := isDefinedOver_iff_exists_basis.1 (isDefinedOver_algebraicClosure h)
  have : Finite ι := Module.Finite.finite_basis b
  -- Finitely many operators `ρ g` span the others, and `F` contains their matrix coefficients.
  obtain ⟨T, hT, hTspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    ((Submodule.fg_top _).1 h.fg_top)
  let C : Set K := ⋃ f ∈ T, Set.range fun p : ι × ι ↦ b.repr (f (b p.1)) p.2
  have : Finite C := T.finite_toSet.biUnion fun _ _ ↦ Set.finite_range _
  refine isDefinedOverFiniteExtension_iff.2 ⟨IntermediateField.adjoin E C,
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_,
    isDefinedOver_of_basis b fun g i j ↦ ?_⟩
  · obtain ⟨f, hf, ⟨i, j⟩, hx⟩ := by simpa only [C, Set.mem_iUnion₂] using hx
    obtain ⟨g, rfl⟩ := hT hf
    obtain ⟨a, ha⟩ := hb g i j
    exact ha.trans hx ▸ mem_algebraicClosure_iff'.1 a.property
  · let P : Submodule E (End K V) :=
      (Subalgebra.toSubmodule (IntermediateField.adjoin E C).toSubalgebra).comap
        ((b.coord j).restrictScalars E ∘ₗ LinearMap.applyₗ' E (b i))
    have hP : Submodule.span E (Set.range ρ) ≤ P := hTspan ▸ Submodule.span_le.2 fun f hf ↦
      IntermediateField.subset_adjoin E C (Set.mem_biUnion hf ⟨(i, j), rfl⟩)
    exact ⟨⟨_, hP (Submodule.subset_span ⟨g, rfl⟩)⟩, rfl⟩

end Representation
