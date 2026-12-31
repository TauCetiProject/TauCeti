/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.FilteredAlgebra.TrivialLineBundle
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra.ExponentClass
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The grading of classical pseudodifferential operators on functions by exponent class

Let `M` be a manifold modelled on `ℝⁿ`, and write `Ψ^m` for the classical pseudodifferential
operators of real order `m` on the complex-valued smooth functions on `M`. Classical expansions
descend in integer steps, so `Ψ^m' ⊆ Ψ^m` is only available when `m - m'` is a natural number, and
the operators of all real orders are not filtered by `ℝ`. They are sorted by the class of the order
in `ℝ/ℤ` instead, and this file shows that the sorting is a grading modulo the operators of order
`-∞`.

* **Exponent classes.** The operators `Ψ^[c]` which are classical of some order of class `c ∈ ℝ/ℤ`
  (`TauCeti.exponentClassPseudodifferentialOperators`) form a graded monoid
  (`TauCeti.instGradedMonoidExponentClassPseudodifferentialOperators`), distinct classes meet in
  the operators of order `-∞`
  (`TauCeti.exponentClassPseudodifferentialOperators_inf_eq_smoothingPseudodifferentialOperators`),
  and finitely many distinct classes are independent modulo order `-∞`
  (`TauCeti.mem_smoothingPseudodifferentialOperators_of_sum_exponentClass_mem`). The class `0`
  consists of the operators of integer order
  (`TauCeti.exponentClassPseudodifferentialOperators_zero`).
* **The grading.** The full symbol algebra `Ψ^ℝ / Ψ^{-∞}` of the operators of all real orders is
  graded by `ℝ/ℤ`, with the classes of `Ψ^[c]` in degree `c`
  (`TauCeti.instGradedAlgebraClassicalFullSymbolGrading`); the component of degree `c` of the full
  symbol of a sum of operators of distinct classes is the full symbol of its summand of class `c`
  (`TauCeti.coe_decompose_classicalFullSymbol_sum`). On a σ-compact manifold an elliptic
  operator of real order `m` is a homogeneous unit of degree `m`, whose inverse has degree `-m`
  (`TauCeti.IsClassicalElliptic.exists_units_classicalFullSymbol`).
* **The full symbols of order `m`.** The full symbols `S^m` of the operators of order `m`
  (`TauCeti.classicalFullSymbolsOfOrder`) exhaust the piece of degree `c` as `m` runs through the
  class `c` (`TauCeti.mem_classicalFullSymbolGrading_iff_exists_fullSymbolsOfOrder`).

Operators on functions are operators on the trivial line bundle `M × ℂ`
(`TauCeti.trivialLineBundleAlgEquiv`), and the full symbol algebra of functions is that of `M × ℂ`
(`TauCeti.classicalFullSymbolAlgebraEquivTrivialLineBundle`). The gradings correspond to each other
under these isomorphisms, so the results follow from those on operators between sections of vector
bundles.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {c c' : UnitAddCircle} {m : ℝ}
  {P Q : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### Operators of a given exponent class -/

/-- The **classical pseudodifferential operators of exponent class `c ∈ ℝ/ℤ`** on the complex-valued
smooth functions on `M`: the operators which are classical of some real order `m` with class `c`
modulo `ℤ`. They form a submodule because two orders of the same class differ by an integer, so
the larger of them is an order of both operators. -/
def exponentClassPseudodifferentialOperators (c : UnitAddCircle) :
    Submodule ℂ (Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  ((sectionExponentClassPseudodifferentialOperators c).comap
    (trivialLineBundleAlgEquiv n M).toLinearMap).copy
      {P | ∃ m : ℝ, (m : UnitAddCircle) = c ∧ P ∈ classicalPseudodifferentialOperators m} <| by
    ext P
    simp [mem_sectionExponentClassPseudodifferentialOperators_iff]

theorem mem_exponentClassPseudodifferentialOperators_iff :
    P ∈ exponentClassPseudodifferentialOperators c ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ P ∈ classicalPseudodifferentialOperators m :=
  Iff.rfl

/-- **The trivial line bundle has the same operators of exponent class `c`.** -/
@[simp]
theorem trivialLineBundleAlgEquiv_mem_sectionExponentClassPseudodifferentialOperators_iff :
    trivialLineBundleAlgEquiv n M P ∈ sectionExponentClassPseudodifferentialOperators c ↔
      P ∈ exponentClassPseudodifferentialOperators c := by
  simp [mem_sectionExponentClassPseudodifferentialOperators_iff,
    mem_exponentClassPseudodifferentialOperators_iff]

/-- A classical operator of order `m` has the exponent class of `m`. -/
theorem classicalPseudodifferentialOperators_le_exponentClass (m : ℝ) :
    classicalPseudodifferentialOperators (n := n) (M := M) m ≤
      exponentClassPseudodifferentialOperators m :=
  fun _ hP ↦ ⟨m, rfl, hP⟩

/-- The operators whose exponent class is that of `m` are the operators of the orders `m + k`,
`k ∈ ℕ`. -/
theorem mem_exponentClassPseudodifferentialOperators_coe_iff :
    P ∈ exponentClassPseudodifferentialOperators (m : UnitAddCircle) ↔
      ∃ k : ℕ, P ∈ classicalPseudodifferentialOperators (m + k) := by
  simpa using mem_sectionExponentClassPseudodifferentialOperators_coe_iff
    (P := trivialLineBundleAlgEquiv n M P) (m := m)

/-- The operators of exponent class `c` are the union of the operators of the orders of class
`c`. -/
theorem exponentClassPseudodifferentialOperators_eq_iSup (c : UnitAddCircle) :
    exponentClassPseudodifferentialOperators (n := n) (M := M) c =
      ⨆ (m : ℝ) (_ : (m : UnitAddCircle) = c), classicalPseudodifferentialOperators m :=
  le_antisymm (fun _ ⟨m, hm, hP⟩ ↦ Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm hP))
    (iSup₂_le fun m hm ↦ hm ▸ classicalPseudodifferentialOperators_le_exponentClass m)

/-- Operators of order `-∞` have every exponent class. -/
theorem smoothingPseudodifferentialOperators_le_exponentClass (c : UnitAddCircle) :
    smoothingPseudodifferentialOperators (n := n) (M := M) ≤
      exponentClassPseudodifferentialOperators c := fun _ hP ↦
  trivialLineBundleAlgEquiv_mem_sectionExponentClassPseudodifferentialOperators_iff.1 <|
    sectionSmoothingPseudodifferentialOperators_le_exponentClass c <|
      trivialLineBundleAlgEquiv_mem_sectionSmoothingPseudodifferentialOperators_iff.2 hP

/-- **Distinct exponent classes only share the operators of order `-∞`.** -/
theorem exponentClassPseudodifferentialOperators_inf_eq_smoothingPseudodifferentialOperators
    (hc : c ≠ c') :
    exponentClassPseudodifferentialOperators (n := n) (M := M) c ⊓
      exponentClassPseudodifferentialOperators c' = smoothingPseudodifferentialOperators := by
  ext P
  have h := SetLike.ext_iff.1 (
sectionExponentClassPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators
      hc) (trivialLineBundleAlgEquiv n M P)
  simpa using h

/-- **A sum across two exponent classes is not classical.** If `P` and `Q` have distinct exponent
classes and `P + Q` is a classical operator of some exponent class, then `P` or `Q` has order
`-∞`. -/
theorem mem_smoothingPseudodifferentialOperators_or_of_add_mem_exponentClass
    {d : UnitAddCircle} (hc : c ≠ c') (hP : P ∈ exponentClassPseudodifferentialOperators c)
    (hQ : Q ∈ exponentClassPseudodifferentialOperators c')
    (h : P + Q ∈ exponentClassPseudodifferentialOperators d) :
    P ∈ smoothingPseudodifferentialOperators ∨ Q ∈ smoothingPseudodifferentialOperators := by
  simp only [← trivialLineBundleAlgEquiv_mem_sectionExponentClassPseudodifferentialOperators_iff,
    ← trivialLineBundleAlgEquiv_mem_sectionSmoothingPseudodifferentialOperators_iff,
    map_add] at hP hQ h ⊢
  exact mem_sectionSmoothingPseudodifferentialOperators_or_of_add_mem_exponentClass hc hP hQ h

/-- **The exponent classes are independent modulo order `-∞`.** If a finite sum of operators `P i`
of pairwise distinct exponent classes `c i` has order `-∞`, then so does every `P i`. -/
theorem mem_smoothingPseudodifferentialOperators_of_sum_exponentClass_mem
    {ι : Type*} {s : Finset ι} {c : ι → UnitAddCircle} (hc : Set.InjOn c s)
    {P : ι → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : ∀ i ∈ s, P i ∈ exponentClassPseudodifferentialOperators (c i))
    (h : ∑ i ∈ s, P i ∈ smoothingPseudodifferentialOperators) {i : ι} (hi : i ∈ s) :
    P i ∈ smoothingPseudodifferentialOperators := by
  simp only [← trivialLineBundleAlgEquiv_mem_sectionExponentClassPseudodifferentialOperators_iff,
    ← trivialLineBundleAlgEquiv_mem_sectionSmoothingPseudodifferentialOperators_iff,
    map_sum] at hP h ⊢
  exact mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem hc hP h hi

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- The classical operators on functions, sorted by exponent class, form a graded monoid indexed by
`ℝ/ℤ`: composition adds the exponent classes. The pieces are not independent: they all contain the
operators of order `-∞`. -/
instance instGradedMonoidExponentClassPseudodifferentialOperators :
    SetLike.GradedMonoid (exponentClassPseudodifferentialOperators (n := n) (M := M)) where
  one_mem := ⟨0, AddCircle.coe_zero 1, SetLike.GradedOne.one_mem⟩
  mul_mem := by
    rintro _ _ P Q ⟨m, rfl, hP⟩ ⟨m', rfl, hQ⟩
    exact ⟨m + m', AddCircle.coe_add 1 m m', SetLike.mul_mem_graded hP hQ⟩

/-- **The operators of exponent class zero are the operators of integer order.** So the degree-zero
part of the full symbol algebra consists of the full symbols of the operators of integer order. -/
@[simp]
theorem exponentClassPseudodifferentialOperators_zero :
    exponentClassPseudodifferentialOperators (n := n) (M := M) 0 =
      Subalgebra.toSubmodule (classicalPseudodifferentialAlgebra n M) := by
  ext P
  rw [← trivialLineBundleAlgEquiv_mem_sectionExponentClassPseudodifferentialOperators_iff,
    sectionExponentClassPseudodifferentialOperators_zero]
  simp

/-- **The operators of all real orders are the sums of operators of the exponent classes.** -/
theorem toSubmodule_classicalPseudodifferentialRealOrderAlgebra_eq_iSup_exponentClass :
    Subalgebra.toSubmodule (classicalPseudodifferentialRealOrderAlgebra n M) =
      ⨆ c : UnitAddCircle, exponentClassPseudodifferentialOperators c := by
  rw [toSubmodule_classicalPseudodifferentialRealOrderAlgebra]
  refine le_antisymm (iSup_le fun m ↦ le_iSup_of_le (m : UnitAddCircle)
    (classicalPseudodifferentialOperators_le_exponentClass m)) (iSup_le ?_)
  rintro c P ⟨m, -, hP⟩
  exact Submodule.mem_iSup_of_mem m hP

/-- An operator of some exponent class lies in `Ψ^ℝ`. -/
theorem mem_classicalPseudodifferentialRealOrderAlgebra_of_mem_exponentClass
    (hP : P ∈ exponentClassPseudodifferentialOperators c) :
    P ∈ classicalPseudodifferentialRealOrderAlgebra n M :=
  let ⟨_, _, hP⟩ := mem_exponentClassPseudodifferentialOperators_iff.1 hP
  mem_classicalPseudodifferentialRealOrderAlgebra_of_mem hP

/-! ### The grading of the full symbol algebra -/

variable (n M) in
/-- The **full symbols of exponent class `c`**: the classes modulo order `-∞` of the classical
operators of exponent class `c` on `M`. -/
def classicalFullSymbolGrading (c : UnitAddCircle) :
    Submodule ℂ (ClassicalFullSymbolAlgebra n M) :=
  ((exponentClassPseudodifferentialOperators c).comap
    (classicalPseudodifferentialRealOrderAlgebra n M).val.toLinearMap).map
      (classicalFullSymbol n M).toLinearMap

/-- **The full symbol detects the exponent class.** -/
@[simp]
theorem classicalFullSymbol_mem_grading_iff {P : classicalPseudodifferentialRealOrderAlgebra n M} :
    classicalFullSymbol n M P ∈ classicalFullSymbolGrading n M c ↔
      P.val ∈ exponentClassPseudodifferentialOperators c :=
  classicalFullSymbol_mem_map_comap_iff (smoothingPseudodifferentialOperators_le_exponentClass c)

theorem mem_classicalFullSymbolGrading_iff {a : ClassicalFullSymbolAlgebra n M} :
    a ∈ classicalFullSymbolGrading n M c ↔
      ∃ P : classicalPseudodifferentialRealOrderAlgebra n M,
        P.val ∈ exponentClassPseudodifferentialOperators c ∧ classicalFullSymbol n M P = a :=
  Iff.rfl

/-- **The gradings of functions and of the trivial line bundle agree**: the isomorphism of full
symbol algebras `TauCeti.classicalFullSymbolAlgebraEquivTrivialLineBundle` preserves and reflects
the exponent class. -/
@[simp]
theorem classicalFullSymbolAlgebraEquivTrivialLineBundle_mem_grading_iff
    {a : ClassicalFullSymbolAlgebra n M} :
    classicalFullSymbolAlgebraEquivTrivialLineBundle n M a ∈
        sectionClassicalFullSymbolGrading n M ℂ (Bundle.Trivial M ℂ) c ↔
      a ∈ classicalFullSymbolGrading n M c := by
  obtain ⟨P, rfl⟩ := classicalFullSymbol_surjective a
  simp

/-- The grading by exponent class is the grading of the trivial line bundle, transported along the
isomorphism of full symbol algebras. -/
private theorem classicalFullSymbolGrading_eq_orderIso_apply :
    classicalFullSymbolGrading n M = fun c ↦ (Submodule.orderIsoMapComap
      (classicalFullSymbolAlgebraEquivTrivialLineBundle n M).toLinearEquiv).symm
        (sectionClassicalFullSymbolGrading n M ℂ (Bundle.Trivial M ℂ) c) := by
  ext c a
  rw [Submodule.orderIsoMapComap_symm_apply, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    AlgEquiv.toLinearEquiv_apply, classicalFullSymbolAlgebraEquivTrivialLineBundle_mem_grading_iff]

/-- Full symbols of exponent classes `c` and `c'` multiply to a full symbol of class `c + c'`. -/
instance instGradedMonoidClassicalFullSymbolGrading :
    SetLike.GradedMonoid (classicalFullSymbolGrading n M) :=
  haveI := GradedAlgebra.gradedMonoid_comap
    (exponentClassPseudodifferentialOperators (n := n) (M := M))
      (classicalPseudodifferentialRealOrderAlgebra n M).val
  GradedAlgebra.gradedMonoid_map _ (classicalFullSymbol n M)

/-- **The full symbols of distinct exponent classes are linearly independent.** -/
theorem iSupIndep_classicalFullSymbolGrading : iSupIndep (classicalFullSymbolGrading n M) := by
  rw [classicalFullSymbolGrading_eq_orderIso_apply]
  exact (iSupIndep_sectionClassicalFullSymbolGrading (n := n) (M := M) (V := ℂ)
    (E := Bundle.Trivial M ℂ)).map_orderIso (Submodule.orderIsoMapComap
      (classicalFullSymbolAlgebraEquivTrivialLineBundle n M).toLinearEquiv).symm

/-- **Every full symbol is a finite sum of full symbols of exponent classes.** -/
theorem iSup_classicalFullSymbolGrading_eq_top :
    ⨆ c, classicalFullSymbolGrading n M c = ⊤ := by
  rw [classicalFullSymbolGrading_eq_orderIso_apply]
  exact (OrderIso.map_iSup _ _).symm.trans <|
    (congrArg _ iSup_sectionClassicalFullSymbolGrading_eq_top).trans (OrderIso.map_top _)

/-- **The full symbol algebra is the direct sum of its exponent classes.** -/
theorem isInternal_classicalFullSymbolGrading [DecidableEq UnitAddCircle] :
    DirectSum.IsInternal (classicalFullSymbolGrading n M) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_classicalFullSymbolGrading iSup_classicalFullSymbolGrading_eq_top

/-- **The full symbol algebra is graded by `ℝ/ℤ`.** -/
instance instGradedAlgebraClassicalFullSymbolGrading [DecidableEq UnitAddCircle] :
    GradedAlgebra (classicalFullSymbolGrading n M) :=
  DirectSum.IsInternal.gradedAlgebra (M := classicalFullSymbolGrading n M)
    isInternal_classicalFullSymbolGrading

/-- **The graded components of a sum of operators of distinct exponent classes.** If `P c` has
exponent class `c` for every `c ∈ s`, then the component of degree `c` of the full symbol of
`∑ c ∈ s, P c` is the full symbol of `P c`. -/
theorem coe_decompose_classicalFullSymbol_sum [DecidableEq UnitAddCircle]
    {s : Finset UnitAddCircle} {P : UnitAddCircle → classicalPseudodifferentialRealOrderAlgebra n M}
    (hP : ∀ c ∈ s, (P c).val ∈ exponentClassPseudodifferentialOperators c) (hc : c ∈ s) :
    (DirectSum.decompose (classicalFullSymbolGrading n M)
      (classicalFullSymbol n M (∑ c ∈ s, P c)) c : ClassicalFullSymbolAlgebra n M) =
        classicalFullSymbol n M (P c) := by
  have h := coe_decompose_sectionClassicalFullSymbol_sum
    (P := fun d ↦ classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle n M (P d))
    (fun d hd ↦ by simpa using hP d hd) hc
  rw [← map_sum, ← classicalFullSymbolAlgebraEquivTrivialLineBundle_classicalFullSymbol,
    ← classicalFullSymbolAlgebraEquivTrivialLineBundle_classicalFullSymbol] at h
  refine (classicalFullSymbolAlgebraEquivTrivialLineBundle n M).injective (Eq.trans ?_ h)
  exact DirectSum.map_decompose_shift (classicalFullSymbolGrading n M)
    (sectionClassicalFullSymbolGrading n M ℂ (Bundle.Trivial M ℂ))
    (classicalFullSymbolAlgebraEquivTrivialLineBundle n M).toLinearMap.toAddMonoidHom id
    Function.injective_id
    (fun _ _ ↦ classicalFullSymbolAlgebraEquivTrivialLineBundle_mem_grading_iff.2) c _

/-- **Elliptic operators are homogeneous units of the full symbol algebra.** On a σ-compact
manifold, the full symbol of an elliptic operator of real order `m` is a unit of degree `m`, and
its inverse has degree `-m`. -/
theorem IsClassicalElliptic.exists_units_classicalFullSymbol [SigmaCompactSpace M]
    {P : classicalPseudodifferentialRealOrderAlgebra n M}
    (hP : P.val ∈ classicalPseudodifferentialOperators m) (hPe : IsClassicalElliptic m P.val) :
    ∃ u : (ClassicalFullSymbolAlgebra n M)ˣ, u.val = classicalFullSymbol n M P ∧
      u.val ∈ classicalFullSymbolGrading n M m ∧
        (u⁻¹).val ∈ classicalFullSymbolGrading n M (-m) := by
  obtain ⟨Q, hQ, hPQ, hQP⟩ := hPe.exists_classicalFullSymbol_mul_eq_one hP
  exact ⟨⟨_, _, hPQ, hQP⟩, rfl, classicalFullSymbol_mem_grading_iff.2 ⟨m, rfl, hP⟩,
    classicalFullSymbol_mem_grading_iff.2 ⟨-m, AddCircle.coe_neg 1, hQ⟩⟩

/-- **The piece of exponent class `c` is the union of the full symbols of the orders of class
`c`.** -/
theorem mem_classicalFullSymbolGrading_iff_exists_fullSymbolsOfOrder
    {a : ClassicalFullSymbolAlgebra n M} :
    a ∈ classicalFullSymbolGrading n M c ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ a ∈ classicalFullSymbolsOfOrder n M m := by
  obtain ⟨P, rfl⟩ := classicalFullSymbol_surjective a
  simp only [classicalFullSymbol_mem_grading_iff, classicalFullSymbol_mem_fullSymbolsOfOrder_iff,
    mem_exponentClassPseudodifferentialOperators_iff]

end TauCeti
