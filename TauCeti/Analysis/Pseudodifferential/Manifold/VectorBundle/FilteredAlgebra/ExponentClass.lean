/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ExponentClass
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra.PrincipalSymbol
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# The grading of classical pseudodifferential operators by exponent class

Let `M` be a manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional fibres. Write `Ψ^m(E)` for the classical pseudodifferential operators of real
order `m` on the sections of `E`. Classical expansions descend in integer steps, so
`Ψ^m'(E) ⊆ Ψ^m(E)` is only available when `m - m'` is a natural number, and the operators of all
real orders are not filtered by `ℝ`. They are sorted by the class of the order in `ℝ/ℤ` instead, and
this file shows that the sorting is a grading modulo the operators of order `-∞`.

* **Exponent classes.** The operators `Ψ^[c](E)` which are classical of some order of class
  `c ∈ ℝ/ℤ` (`TauCeti.sectionExponentClassPseudodifferentialOperators`) form a graded monoid
  (`TauCeti.instGradedMonoidSectionExponentClassPseudodifferentialOperators`). The class `0`
  consists of the operators of integer order
  (`TauCeti.sectionExponentClassPseudodifferentialOperators_zero`).
* **The grading.** The full symbol algebra `Ψ^ℝ(E) / Ψ^{-∞}(E)` of the operators of all real
  orders is graded by `ℝ/ℤ`, with the classes of `Ψ^[c](E)` in degree `c`
  (`TauCeti.instGradedAlgebraSectionClassicalFullSymbolGrading`). On a σ-compact manifold an
  elliptic operator of real order `m` is a homogeneous unit of degree `m`, whose inverse has degree
  `-m` (`TauCeti.IsSectionClassicalElliptic.exists_units_sectionClassicalFullSymbol`).
* **The full symbols of order `m`.** The full symbols `S^m(E)` of the operators of order `m`
  (`TauCeti.sectionClassicalFullSymbolsOfOrder`) exhaust the piece of degree `c` as `m` runs
  through the class `c`
  (`TauCeti.mem_sectionClassicalFullSymbolGrading_iff_exists_fullSymbolsOfOrder`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {c : UnitAddCircle}

/-- The classical operators on a bundle, sorted by exponent class, form a graded monoid indexed by
`ℝ/ℤ`. The pieces are not independent: they all contain the operators of order `-∞`. -/
instance instGradedMonoidSectionExponentClassPseudodifferentialOperators :
    SetLike.GradedMonoid (sectionExponentClassPseudodifferentialOperators (n := n) (M := M)
      (V := V) (E := E) (W := V) (F := E)) where
  one_mem := mem_sectionExponentClassPseudodifferentialOperators_iff.2
    ⟨0, AddCircle.coe_zero 1, SetLike.GradedOne.one_mem⟩
  mul_mem _ _ _ _ hP hQ := by
    rw [Module.End.mul_eq_comp]
    exact comp_mem_sectionExponentClassPseudodifferentialOperators hP hQ

/-- **The operators of exponent class zero are the operators of integer order.** -/
@[simp]
theorem sectionExponentClassPseudodifferentialOperators_zero :
    sectionExponentClassPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) 0 = Subalgebra.toSubmodule (sectionClassicalPseudodifferentialAlgebra n M V E) := by
  ext P
  rw [Subalgebra.mem_toSubmodule, mem_sectionClassicalPseudodifferentialAlgebra_iff,
    mem_sectionExponentClassPseudodifferentialOperators_iff]
  constructor
  · rintro ⟨m, hm, hP⟩
    obtain ⟨k, rfl⟩ := UnitAddCircle.coe_eq_zero_iff.1 hm
    exact ⟨k, hP⟩
  · rintro ⟨k, hP⟩
    exact ⟨k, UnitAddCircle.coe_eq_zero_iff.2 ⟨k, rfl⟩, hP⟩

/-- **The operators of all real orders are the sums of operators of the exponent classes.** -/
theorem toSubmodule_sectionClassicalPseudodifferentialRealOrderAlgebra_eq_iSup_exponentClass :
    Subalgebra.toSubmodule (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E) =
      ⨆ c : UnitAddCircle, sectionExponentClassPseudodifferentialOperators c := by
  simp_rw [toSubmodule_sectionClassicalPseudodifferentialRealOrderAlgebra,
    sectionExponentClassPseudodifferentialOperators_eq_iSup]
  rw [iSup_comm]
  simp

/-- An operator of some exponent class on a bundle lies in `Ψ^ℝ(E)`. -/
theorem mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem_exponentClass
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionExponentClassPseudodifferentialOperators c) :
    P ∈ sectionClassicalPseudodifferentialRealOrderAlgebra n M V E :=
  let ⟨_, _, hP⟩ := mem_sectionExponentClassPseudodifferentialOperators_iff.1 hP
  mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem hP

/-! ### The grading of the full symbol algebra -/

variable (n M V E) in
/-- The **full symbols of exponent class `c`**: the classes modulo order `-∞` of the classical
operators of exponent class `c` on `E`. -/
def sectionClassicalFullSymbolGrading (c : UnitAddCircle) :
    Submodule ℂ (SectionClassicalFullSymbolAlgebra n M V E) :=
  ((sectionExponentClassPseudodifferentialOperators c).comap
    (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val.toLinearMap).map
      (sectionClassicalFullSymbol n M V E).toLinearMap

/-- **The full symbol detects the exponent class.** -/
@[simp]
theorem sectionClassicalFullSymbol_mem_grading_iff
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P ∈ sectionClassicalFullSymbolGrading n M V E c ↔
      P.val ∈ sectionExponentClassPseudodifferentialOperators c :=
  sectionClassicalFullSymbol_mem_map_comap_iff
    (sectionSmoothingPseudodifferentialOperators_le_exponentClass c)

theorem mem_sectionClassicalFullSymbolGrading_iff
    {a : SectionClassicalFullSymbolAlgebra n M V E} :
    a ∈ sectionClassicalFullSymbolGrading n M V E c ↔
      ∃ P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E,
        P.val ∈ sectionExponentClassPseudodifferentialOperators c ∧
          sectionClassicalFullSymbol n M V E P = a :=
  Iff.rfl

/-- Full symbols of exponent classes `c` and `c'` multiply to a full symbol of class `c + c'`. -/
instance instGradedMonoidSectionClassicalFullSymbolGrading :
    SetLike.GradedMonoid (sectionClassicalFullSymbolGrading n M V E) :=
  haveI := GradedAlgebra.gradedMonoid_comap (sectionExponentClassPseudodifferentialOperators
    (n := n) (M := M) (V := V) (E := E) (W := V) (F := E))
      (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val
  GradedAlgebra.gradedMonoid_map _ (sectionClassicalFullSymbol n M V E)

/-- **The full symbols of distinct exponent classes are linearly independent.** -/
theorem iSupIndep_sectionClassicalFullSymbolGrading :
    iSupIndep (sectionClassicalFullSymbolGrading n M V E) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s a ha h0 c hc
  choose! P hP hPa using ha
  rw [← hPa c hc]
  refine sectionClassicalFullSymbol_eq_zero_iff.2
    (mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem
      (c := id) (Set.injOn_id _) (P := fun c ↦ (P c).val) hP ?_ hc)
  rw [← AddSubmonoidClass.coe_finsetSum, ← sectionClassicalFullSymbol_eq_zero_iff, map_sum, ← h0]
  exact Finset.sum_congr rfl hPa

/-- **Every full symbol is a finite sum of full symbols of exponent classes.** -/
theorem iSup_sectionClassicalFullSymbolGrading_eq_top :
    ⨆ c, sectionClassicalFullSymbolGrading n M V E c = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbol_surjective a
  refine sectionClassicalPseudodifferentialRealOrderAlgebra_induction
    (p := fun P hP ↦ sectionClassicalFullSymbol n M V E ⟨P, hP⟩ ∈
      ⨆ c, sectionClassicalFullSymbolGrading n M V E c)
    (fun m P hP ↦ Submodule.mem_iSup_of_mem (m : UnitAddCircle)
      (sectionClassicalFullSymbol_mem_grading_iff.2
        (sectionClassicalPseudodifferentialOperators_le_exponentClass m hP)))
    (fun P Q hP hQ hP' hQ' ↦ ?_) P.property
  rw [← AddMemClass.mk_add_mk _ P Q hP hQ, map_add]
  exact add_mem hP' hQ'

/-- **The full symbol algebra is the direct sum of its exponent classes.** -/
theorem isInternal_sectionClassicalFullSymbolGrading [DecidableEq UnitAddCircle] :
    DirectSum.IsInternal (sectionClassicalFullSymbolGrading n M V E) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_sectionClassicalFullSymbolGrading iSup_sectionClassicalFullSymbolGrading_eq_top

/-- **The full symbol algebra is graded by `ℝ/ℤ`.** -/
instance instGradedAlgebraSectionClassicalFullSymbolGrading [DecidableEq UnitAddCircle] :
    GradedAlgebra (sectionClassicalFullSymbolGrading n M V E) :=
  DirectSum.IsInternal.gradedAlgebra (M := sectionClassicalFullSymbolGrading n M V E)
    isInternal_sectionClassicalFullSymbolGrading

/-- **The components of a full symbol.** The component of exponent class `c` of the full symbol of a
finite sum of operators `P c` of distinct exponent classes `c` is the full symbol of `P c`. -/
theorem coe_decompose_sectionClassicalFullSymbol_sum [DecidableEq UnitAddCircle]
    {s : Finset UnitAddCircle}
    {P : UnitAddCircle → sectionClassicalPseudodifferentialRealOrderAlgebra n M V E}
    (hP : ∀ c ∈ s, (P c).val ∈ sectionExponentClassPseudodifferentialOperators c)
    (hc : c ∈ s) :
    (DirectSum.decompose (sectionClassicalFullSymbolGrading n M V E)
      (sectionClassicalFullSymbol n M V E (∑ c ∈ s, P c)) c :
        SectionClassicalFullSymbolAlgebra n M V E) = sectionClassicalFullSymbol n M V E (P c) := by
  have hP' (d : UnitAddCircle) (hd : d ∈ s) : sectionClassicalFullSymbol n M V E (P d) ∈
      sectionClassicalFullSymbolGrading n M V E d :=
    sectionClassicalFullSymbol_mem_grading_iff.2 (hP d hd)
  rw [map_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single_of_mem c hc fun d hd hdc ↦ DirectSum.decompose_of_mem_ne
      (sectionClassicalFullSymbolGrading n M V E) (hP' d hd) hdc]
  exact DirectSum.decompose_of_mem_same (sectionClassicalFullSymbolGrading n M V E) (hP' c hc)

/-- **The degree-zero part of the full symbol algebra** consists of the full symbols of the
operators of integer order. -/
theorem sectionClassicalFullSymbol_mem_grading_zero_iff
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P ∈ sectionClassicalFullSymbolGrading n M V E 0 ↔
      P.val ∈ sectionClassicalPseudodifferentialAlgebra n M V E := by
  rw [sectionClassicalFullSymbol_mem_grading_iff,
    sectionExponentClassPseudodifferentialOperators_zero, Subalgebra.mem_toSubmodule]

/-- **Elliptic operators are homogeneous units of the full symbol algebra.** On a σ-compact
manifold, the full symbol of an elliptic operator of real order `m` is a unit of degree `m`, and
its inverse has degree `-m`. -/
theorem IsSectionClassicalElliptic.exists_units_sectionClassicalFullSymbol [SigmaCompactSpace M]
    {m : ℝ} {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E}
    (hP : P.val ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P.val) :
    ∃ u : (SectionClassicalFullSymbolAlgebra n M V E)ˣ,
      u.val = sectionClassicalFullSymbol n M V E P ∧
        u.val ∈ sectionClassicalFullSymbolGrading n M V E m ∧
          (u⁻¹).val ∈ sectionClassicalFullSymbolGrading n M V E (-m) := by
  obtain ⟨Q, hQ, hPQ, hQP⟩ := hPe.exists_sectionClassicalFullSymbol_mul_eq_one hP
  exact ⟨⟨_, _, hPQ, hQP⟩, rfl,
    sectionClassicalFullSymbol_mem_grading_iff.2
      (sectionClassicalPseudodifferentialOperators_le_exponentClass m hP),
    sectionClassicalFullSymbol_mem_grading_iff.2
      (AddCircle.coe_neg (1 : ℝ) (x := m) ▸
        sectionClassicalPseudodifferentialOperators_le_exponentClass (-m) hQ)⟩

/-- **The piece of exponent class `c` is the union of the full symbols of the orders of class
`c`.** -/
theorem mem_sectionClassicalFullSymbolGrading_iff_exists_fullSymbolsOfOrder
    {a : SectionClassicalFullSymbolAlgebra n M V E} :
    a ∈ sectionClassicalFullSymbolGrading n M V E c ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ a ∈ sectionClassicalFullSymbolsOfOrder n M V E m := by
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbol_surjective a
  simp only [sectionClassicalFullSymbol_mem_grading_iff,
    sectionClassicalFullSymbol_mem_fullSymbolsOfOrder_iff,
    mem_sectionExponentClassPseudodifferentialOperators_iff]

end TauCeti
