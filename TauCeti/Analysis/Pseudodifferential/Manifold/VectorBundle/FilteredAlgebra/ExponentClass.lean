/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ExponentClass
import TauCeti.Topology.Circle.AddCircle

/-!
# The grading of classical pseudodifferential operators by exponent class

Let `M` be a manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles over `M`,
and write `Ψ^m(E, F)` for the classical pseudodifferential operators of real order `m` from the
sections of `E` to those of `F`. Classical expansions descend in integer steps, so `Ψ^m' ⊆ Ψ^m` is
only available when `m - m'` is a natural number, and the operators of all real orders are not
filtered by `ℝ`. They are sorted by the class of the order in `ℝ/ℤ` instead, and this file shows
that the sorting is a grading modulo the operators of order `-∞`.

* **Exponent classes.** For `c ∈ ℝ/ℤ`, the operators `Ψ^[c](E, F)` which are classical of some
  order of class `c` form a submodule
  (`TauCeti.sectionExponentClassPseudodifferentialOperators`). Composition adds the classes
  (`TauCeti.comp_mem_sectionExponentClassPseudodifferentialOperators`). The class `0` consists of
  the operators of integer order (`TauCeti.sectionExponentClassPseudodifferentialOperators_zero`).
  Distinct classes meet in `Ψ^{-∞}(E, F)`, so a sum of operators of two distinct classes, neither
  of order `-∞`, is not classical of any order
  (`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_or_of_add_mem_exponentClass`).
* **The grading.** The full symbol algebra `Ψ^ℝ(E) / Ψ^{-∞}(E)` of the operators of all real
  orders is graded by `ℝ/ℤ`, with the classes of `Ψ^[c](E)` in degree `c`
  (`TauCeti.instGradedAlgebraSectionClassicalFullSymbolGrading`). On a σ-compact manifold an
  elliptic operator of real order `m` is a homogeneous unit of degree `m`, whose inverse has degree
  `-m` (`TauCeti.IsSectionClassicalElliptic.exists_units_sectionClassicalFullSymbol`).
* **The principal symbol sequence.** The full symbols `S^m(E)` of the operators of order `m`
  (`TauCeti.sectionClassicalFullSymbolFiltration`) filter the piece of degree `c` as `m` runs
  through the class `c`. The principal symbol descends to `S^m(E)`
  (`TauCeti.sectionClassicalFullSymbolPrincipalSymbol`), and on a σ-compact manifold
  `0 → S^(m - 1)(E) → S^m(E) → S^m_hom(T*M \ 0; End E) → 0` is exact
  (`TauCeti.mem_ker_sectionClassicalFullSymbolPrincipalSymbol_iff`,
  `TauCeti.sectionClassicalFullSymbolPrincipalSymbol_surjective`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold and its principal symbol
  sequence).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Operators of a given exponent class -/

section Operators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- Classical operators whose orders have the same exponent class have a common order in that
class, the larger of the two. -/
private theorem sectionClassicalPseudodifferentialOperators_le_max {m m' : ℝ}
    (h : (m : UnitAddCircle) = m') :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m ≤ sectionClassicalPseudodifferentialOperators (max m m') := by
  obtain ⟨k, hk⟩ := UnitAddCircle.coe_eq_coe_iff.1 h
  rcases le_total m' m with hm | hm
  · rw [max_eq_left hm]
  · have hk0 : k ≤ 0 := by exact_mod_cast hk ▸ sub_nonpos.2 hm
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat hk0
    rw [max_eq_right hm]
    exact sectionClassicalPseudodifferentialOperators_le j (by push_cast at hk; linarith)

/-- The **classical pseudodifferential operators of exponent class `c ∈ ℝ/ℤ`** between the smooth
sections of two bundles: the operators which are classical of some real order `m` with class `c`
modulo `ℤ`. They form a submodule because two orders of the same class differ by an integer, so
the larger of them is an order of both operators. -/
def sectionExponentClassPseudodifferentialOperators (c : UnitAddCircle) :
    Submodule ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) where
  carrier := {P | ∃ m : ℝ, (m : UnitAddCircle) = c ∧
    P ∈ sectionClassicalPseudodifferentialOperators m}
  zero_mem' := (QuotientAddGroup.mk_surjective c).imp fun _ h ↦ ⟨h, zero_mem _⟩
  add_mem' := by
    rintro P Q ⟨m, rfl, hP⟩ ⟨m', hm', hQ⟩
    refine ⟨max m m', ?_, add_mem (sectionClassicalPseudodifferentialOperators_le_max hm'.symm hP)
      (max_comm m' m ▸ sectionClassicalPseudodifferentialOperators_le_max hm' hQ)⟩
    rcases max_choice m m' with h | h <;> simp [h, hm']
  smul_mem' := fun z _ ⟨m, hm, hP⟩ ↦ ⟨m, hm, Submodule.smul_mem _ z hP⟩

variable {c c' : UnitAddCircle} {m : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem mem_sectionExponentClassPseudodifferentialOperators_iff :
    P ∈ sectionExponentClassPseudodifferentialOperators c ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ P ∈ sectionClassicalPseudodifferentialOperators m :=
  Iff.rfl

/-- A classical operator of order `m` has the exponent class of `m`. -/
theorem sectionClassicalPseudodifferentialOperators_le_exponentClass (m : ℝ) :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m ≤ sectionExponentClassPseudodifferentialOperators m :=
  fun _ hP ↦ ⟨m, rfl, hP⟩

/-- The operators whose exponent class is that of `m` are the operators of the orders `m + k`,
`k ∈ ℕ`. -/
theorem mem_sectionExponentClassPseudodifferentialOperators_coe_iff :
    P ∈ sectionExponentClassPseudodifferentialOperators (m : UnitAddCircle) ↔
      ∃ k : ℕ, P ∈ sectionClassicalPseudodifferentialOperators (m + k) := by
  constructor
  · rintro ⟨m', hm', hP⟩
    obtain ⟨k, hk⟩ := UnitAddCircle.coe_eq_coe_iff.1 hm'
    refine ⟨k.toNat, sectionClassicalPseudodifferentialOperators_le (k.toNat - k).toNat ?_ hP⟩
    have : (((k.toNat - k).toNat : ℤ) : ℝ) = k.toNat - k := by
      rw [Int.toNat_of_nonneg (by linarith [Int.self_le_toNat k])]
      push_cast
      rfl
    rw [← Int.cast_natCast (R := ℝ) (k.toNat - k : ℤ).toNat, this]
    linarith
  · rintro ⟨k, hP⟩
    exact ⟨m + k, UnitAddCircle.coe_eq_coe_iff.2 ⟨k, by simp⟩, hP⟩

/-- The operators of exponent class `c` are the union of the operators of the orders of class
`c`. -/
theorem sectionExponentClassPseudodifferentialOperators_eq_iSup (c : UnitAddCircle) :
    sectionExponentClassPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) c = ⨆ (m : ℝ) (_ : (m : UnitAddCircle) = c),
        sectionClassicalPseudodifferentialOperators m := by
  refine le_antisymm (fun P ⟨m, hm, hP⟩ ↦ Submodule.mem_iSup_of_mem m
    (Submodule.mem_iSup_of_mem hm hP)) (iSup₂_le fun m hm ↦ hm ▸
      sectionClassicalPseudodifferentialOperators_le_exponentClass m)

/-- Operators of order `-∞` have every exponent class. -/
theorem sectionSmoothingPseudodifferentialOperators_le_exponentClass (c : UnitAddCircle) :
    sectionSmoothingPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) ≤ sectionExponentClassPseudodifferentialOperators c := by
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    m).trans (sectionClassicalPseudodifferentialOperators_le_exponentClass m)

/-- **The exponent classes are independent modulo order `-∞`.** If a finite sum of operators `P c`
of distinct exponent classes `c` has order `-∞`, then so does every `P c`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem
    {s : Finset UnitAddCircle}
    {P : UnitAddCircle →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ c ∈ s, P c ∈ sectionExponentClassPseudodifferentialOperators c)
    (h : ∑ c ∈ s, P c ∈ sectionSmoothingPseudodifferentialOperators) (hc : c ∈ s) :
    P c ∈ sectionSmoothingPseudodifferentialOperators := by
  choose! m hm hPm using hP
  refine mem_sectionSmoothingPseudodifferentialOperators_of_sum_mem (m := m)
    (fun i hi j hj hij k hk ↦ hij ?_) hPm h hc
  rw [← hm i hi, ← hm j hj]
  exact UnitAddCircle.coe_eq_coe_iff.2 ⟨k, hk⟩

/-- **Distinct exponent classes only share the operators of order `-∞`.** -/
theorem sectionExponentClassPseudodifferentialOperators_inf_eq (hc : c ≠ c') :
    sectionExponentClassPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) c ⊓ sectionExponentClassPseudodifferentialOperators c' =
        sectionSmoothingPseudodifferentialOperators := by
  refine le_antisymm ?_ (le_inf (sectionSmoothingPseudodifferentialOperators_le_exponentClass c)
    (sectionSmoothingPseudodifferentialOperators_le_exponentClass c'))
  rintro P ⟨⟨m, rfl, hP⟩, ⟨m', rfl, hP'⟩⟩
  rw [←
    sectionClassicalPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators
      fun k hk ↦ hc (UnitAddCircle.coe_eq_coe_iff.2 ⟨k, hk⟩)]
  exact ⟨hP, hP'⟩

/-- **A sum across two exponent classes is not classical.** If `P` and `Q` have distinct exponent
classes and `P + Q` is a classical operator of some exponent class, then `P` or `Q` has order
`-∞`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_or_of_add_mem_exponentClass
    {d : UnitAddCircle} (hc : c ≠ c')
    (hP : P ∈ sectionExponentClassPseudodifferentialOperators c)
    (hQ : Q ∈ sectionExponentClassPseudodifferentialOperators c')
    (h : P + Q ∈ sectionExponentClassPseudodifferentialOperators d) :
    P ∈ sectionSmoothingPseudodifferentialOperators ∨
      Q ∈ sectionSmoothingPseudodifferentialOperators := by
  by_cases hd : d = c
  · subst hd
    right
    rw [← sectionExponentClassPseudodifferentialOperators_inf_eq hc]
    exact ⟨by simpa using sub_mem h hP, hQ⟩
  · left
    -- In the sum `P + Q - (P + Q) = 0`, the class `c` only occurs in `P`, unless `d = c'`.
    by_cases hd' : d = c'
    · subst hd'
      rw [← sectionExponentClassPseudodifferentialOperators_inf_eq hc]
      exact ⟨hP, by simpa using sub_mem h hQ⟩
    · classical
      have key := mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem
        (s := {c, c', d}) (P := fun a ↦ if a = c then P else if a = c' then Q else -(P + Q))
        (c := c) ?_ ?_ (by simp)
      · simpa using key
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · simpa using hP
        · simpa [hc.symm] using hQ
        · simpa only [hd, hd', ite_false] using neg_mem h
      · rw [Finset.sum_insert (by simp [hc, Ne.symm hd]), Finset.sum_insert (by simp [Ne.symm hd'])]
        simp [hc.symm, hd, hd']

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]

/-- **Composition adds exponent classes.** -/
theorem comp_mem_sectionExponentClassPseudodifferentialOperators [FiniteDimensional ℂ W]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : R ∈ sectionExponentClassPseudodifferentialOperators c')
    (hP : P ∈ sectionExponentClassPseudodifferentialOperators c) :
    R ∘ₗ P ∈ sectionExponentClassPseudodifferentialOperators (c' + c) := by
  obtain ⟨m', rfl, hR⟩ := hR
  obtain ⟨m, rfl, hP⟩ := hP
  exact ⟨m' + m, AddCircle.coe_add 1 m' m,
    comp_mem_sectionClassicalPseudodifferentialOperators hR hP⟩

end Operators

section Algebra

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
  one_mem := ⟨0, AddCircle.coe_zero 1, SetLike.GradedOne.one_mem⟩
  mul_mem _ _ _ _ hP hQ := by
    rw [Module.End.mul_eq_comp]
    exact comp_mem_sectionExponentClassPseudodifferentialOperators hP hQ

/-- **The operators of exponent class zero are the operators of integer order.** -/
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
theorem toSubmodule_realOrderAlgebra_eq_iSup_exponentClass :
    Subalgebra.toSubmodule (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E) =
      ⨆ c : UnitAddCircle, sectionExponentClassPseudodifferentialOperators c := by
  simp_rw [toSubmodule_sectionClassicalPseudodifferentialRealOrderAlgebra,
    sectionExponentClassPseudodifferentialOperators_eq_iSup]
  rw [iSup_comm]
  simp

/-- An operator of some exponent class on a bundle lies in `Ψ^ℝ(E)`. -/
theorem mem_realOrderAlgebra_of_mem_exponentClass
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionExponentClassPseudodifferentialOperators c) :
    P ∈ sectionClassicalPseudodifferentialRealOrderAlgebra n M V E :=
  let ⟨_, _, hP⟩ := hP
  mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem hP

/-! ### The grading of the full symbol algebra -/

/-- For a submodule `S` of operators containing those of order `-∞`, the full symbol of `P` is the
full symbol of an operator in `S` exactly when `P ∈ S`. -/
private theorem sectionClassicalFullSymbol_mem_map_comap_iff
    {S : Submodule ℂ (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)}
    (hS : sectionSmoothingPseudodifferentialOperators ≤ S)
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P ∈ (S.comap
      (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val.toLinearMap).map
        (sectionClassicalFullSymbol n M V E).toLinearMap ↔ P.val ∈ S := by
  refine ⟨?_, fun hP ↦ ⟨P, hP, rfl⟩⟩
  rintro ⟨Q, hQ, hQP⟩
  have hQ' : Q.val ∈ S := hQ
  have h := sub_mem hQ' (hS (sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff.1 hQP))
  rwa [sub_sub_cancel] at h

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
    SetLike.GradedMonoid (sectionClassicalFullSymbolGrading n M V E) where
  one_mem := by
    rw [← map_one (sectionClassicalFullSymbol n M V E), sectionClassicalFullSymbol_mem_grading_iff]
    exact SetLike.GradedOne.one_mem
  mul_mem := by
    rintro c c' _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    have hPQ : P.val * Q.val ∈ sectionExponentClassPseudodifferentialOperators (c + c') :=
      SetLike.mul_mem_graded hP hQ
    exact ⟨P * Q, hPQ, map_mul (sectionClassicalFullSymbol n M V E) P Q⟩

/-- **The full symbols of distinct exponent classes are linearly independent.** -/
theorem iSupIndep_sectionClassicalFullSymbolGrading :
    iSupIndep (sectionClassicalFullSymbolGrading n M V E) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s a ha h0 c hc
  choose! P hP hPa using ha
  rw [← hPa c hc]
  refine sectionClassicalFullSymbol_eq_zero_iff.2
    (mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem
      (P := fun c ↦ (P c).val) hP ?_ hc)
  rw [← AddSubmonoidClass.coe_finsetSum, ← sectionClassicalFullSymbol_eq_zero_iff, map_sum, ← h0]
  exact Finset.sum_congr rfl hPa

/-- **Every full symbol is a finite sum of full symbols of exponent classes.** -/
theorem iSup_sectionClassicalFullSymbolGrading_eq_top :
    ⨆ c, sectionClassicalFullSymbolGrading n M V E c = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbol_surjective a
  obtain ⟨_, h⟩ := sectionClassicalPseudodifferentialRealOrderAlgebra_induction
    (p := fun P ↦ ∃ hP : P ∈ sectionClassicalPseudodifferentialRealOrderAlgebra n M V E,
      sectionClassicalFullSymbol n M V E ⟨P, hP⟩ ∈
        ⨆ c, sectionClassicalFullSymbolGrading n M V E c)
    (fun m P hP ↦ ⟨mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem hP,
      Submodule.mem_iSup_of_mem (m : UnitAddCircle) (sectionClassicalFullSymbol_mem_grading_iff.2
        (sectionClassicalPseudodifferentialOperators_le_exponentClass m hP))⟩)
    (fun P Q ⟨hP, hP'⟩ ⟨hQ, hQ'⟩ ↦ ⟨add_mem hP hQ, by
      have h := add_mem hP' hQ'
      rwa [← map_add] at h⟩) P.property
  exact h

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
  exact ⟨⟨_, _, hPQ, hQP⟩, rfl, sectionClassicalFullSymbol_mem_grading_iff.2 ⟨m, rfl, hP⟩,
    sectionClassicalFullSymbol_mem_grading_iff.2 ⟨-m, AddCircle.coe_neg 1, hQ⟩⟩

/-! ### The order filtration and the principal symbol sequence -/

variable {m : ℝ}

variable (n M V E) in
/-- The **full symbols of order `m`**, `S^m(E) = Ψ^m(E) / Ψ^{-∞}(E)`: the classes modulo order
`-∞` of the classical operators of real order `m` on `E`. -/
def sectionClassicalFullSymbolFiltration (m : ℝ) :
    Submodule ℂ (SectionClassicalFullSymbolAlgebra n M V E) :=
  ((sectionClassicalPseudodifferentialOperators m).comap
    (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val.toLinearMap).map
      (sectionClassicalFullSymbol n M V E).toLinearMap

/-- **The full symbol detects the order.** -/
@[simp]
theorem sectionClassicalFullSymbol_mem_filtration_iff
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P ∈ sectionClassicalFullSymbolFiltration n M V E m ↔
      P.val ∈ sectionClassicalPseudodifferentialOperators m :=
  sectionClassicalFullSymbol_mem_map_comap_iff
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m)

/-- Full symbols of order `m - k`, `k ∈ ℕ`, have order `m`. -/
theorem sectionClassicalFullSymbolFiltration_le {m' : ℝ} (k : ℕ) (hk : m' = m - k) :
    sectionClassicalFullSymbolFiltration n M V E m' ≤
      sectionClassicalFullSymbolFiltration n M V E m :=
  Submodule.map_mono (Submodule.comap_mono (sectionClassicalPseudodifferentialOperators_le k hk))

/-- Full symbols of orders `m` and `m'` multiply to a full symbol of order `m + m'`. -/
instance instGradedMonoidSectionClassicalFullSymbolFiltration :
    SetLike.GradedMonoid (sectionClassicalFullSymbolFiltration n M V E) where
  one_mem := by
    rw [← map_one (sectionClassicalFullSymbol n M V E),
      sectionClassicalFullSymbol_mem_filtration_iff]
    exact SetLike.GradedOne.one_mem
  mul_mem := by
    rintro m m' _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    have hPQ : P.val * Q.val ∈ sectionClassicalPseudodifferentialOperators (m + m') :=
      SetLike.mul_mem_graded hP hQ
    exact ⟨P * Q, hPQ, map_mul (sectionClassicalFullSymbol n M V E) P Q⟩

/-- **The piece of exponent class `c` is the union of the full symbols of the orders of class
`c`.** -/
theorem mem_sectionClassicalFullSymbolGrading_iff_exists_filtration
    {a : SectionClassicalFullSymbolAlgebra n M V E} :
    a ∈ sectionClassicalFullSymbolGrading n M V E c ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ a ∈ sectionClassicalFullSymbolFiltration n M V E m := by
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbol_surjective a
  simp only [sectionClassicalFullSymbol_mem_grading_iff,
    sectionClassicalFullSymbol_mem_filtration_iff,
    mem_sectionExponentClassPseudodifferentialOperators_iff]

variable (n M V E m) in
/-- The full symbol map `Ψ^m(E) → S^m(E)` on the operators of order `m`. -/
def sectionClassicalFullSymbolOfOrder :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) m →ₗ[ℂ] sectionClassicalFullSymbolFiltration n M V E m :=
  ((sectionClassicalFullSymbol n M V E).toLinearMap ∘ₗ
    (sectionClassicalPseudodifferentialOperators m).subtype.codRestrict
      (Subalgebra.toSubmodule (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E))
      fun P ↦ mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem P.property).codRestrict
    _ fun P ↦ sectionClassicalFullSymbol_mem_filtration_iff.2 P.property

@[simp]
theorem coe_sectionClassicalFullSymbolOfOrder_apply
    (P : sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) m) :
    (sectionClassicalFullSymbolOfOrder n M V E m P : SectionClassicalFullSymbolAlgebra n M V E) =
      sectionClassicalFullSymbol n M V E
        ⟨P.val, mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem P.property⟩ :=
  (rfl)

theorem sectionClassicalFullSymbolOfOrder_surjective :
    Function.Surjective (sectionClassicalFullSymbolOfOrder n M V E m) := by
  rintro ⟨_, P, hP, rfl⟩
  exact ⟨⟨P.val, hP⟩, Subtype.ext (coe_sectionClassicalFullSymbolOfOrder_apply _)⟩

/-- The principal symbol map vanishes on the operators whose full symbol vanishes. -/
private theorem ker_sectionClassicalFullSymbolOfOrder_le :
    LinearMap.ker (sectionClassicalFullSymbolOfOrder n M V E m) ≤
      LinearMap.ker (sectionClassicalPrincipalSymbolLinearMap n V E V E m) := by
  intro P hP
  rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero, coe_sectionClassicalFullSymbolOfOrder_apply,
    sectionClassicalFullSymbol_eq_zero_iff] at hP
  rw [ker_sectionClassicalPrincipalSymbolLinearMap]
  exact sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    _ hP

variable (n M V E m) in
/-- The **principal symbol of a full symbol of order `m`**: the map `S^m(E) → S^m_hom(T*M \ 0;
End E)` induced by the principal symbol of the operators of order `m`. -/
def sectionClassicalFullSymbolPrincipalSymbol :
    sectionClassicalFullSymbolFiltration n M V E m →ₗ[ℂ]
      sectionHomogeneousCotangentSymbols n V E V E m :=
  (sectionClassicalFullSymbolOfOrder n M V E m).liftOfSurjective
    sectionClassicalFullSymbolOfOrder_surjective
    ⟨sectionClassicalPrincipalSymbolLinearMap n V E V E m,
      ker_sectionClassicalFullSymbolOfOrder_le⟩

/-- The principal symbol of the full symbol of `P` is the principal symbol of `P`. -/
@[simp]
theorem sectionClassicalFullSymbolPrincipalSymbol_ofOrder
    (P : sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) m) :
    sectionClassicalFullSymbolPrincipalSymbol n M V E m
      (sectionClassicalFullSymbolOfOrder n M V E m P) =
        sectionClassicalPrincipalSymbolLinearMap n V E V E m P :=
  LinearMap.equivOfSurjective_apply _ _

/-- **Exactness in the middle.** The full symbols of order `m` with vanishing principal symbol are
the full symbols of order `m - 1`. -/
theorem mem_ker_sectionClassicalFullSymbolPrincipalSymbol_iff
    {a : sectionClassicalFullSymbolFiltration n M V E m} :
    a ∈ LinearMap.ker (sectionClassicalFullSymbolPrincipalSymbol n M V E m) ↔
      a.val ∈ sectionClassicalFullSymbolFiltration n M V E (m - 1) := by
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbolOfOrder_surjective a
  rw [LinearMap.mem_ker, sectionClassicalFullSymbolPrincipalSymbol_ofOrder, ← LinearMap.mem_ker,
    ker_sectionClassicalPrincipalSymbolLinearMap, coe_sectionClassicalFullSymbolOfOrder_apply,
    sectionClassicalFullSymbol_mem_filtration_iff]
  rfl

/-- **Exactness on the right.** On a σ-compact manifold every smooth homogeneous symbol of degree
`m` with values in `End E` is the principal symbol of a full symbol of order `m`. -/
theorem sectionClassicalFullSymbolPrincipalSymbol_surjective [SigmaCompactSpace M] :
    Function.Surjective (sectionClassicalFullSymbolPrincipalSymbol n M V E m) := by
  intro σ
  obtain ⟨P, rfl⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective σ
  exact ⟨_, sectionClassicalFullSymbolPrincipalSymbol_ofOrder P⟩

/-- **The principal symbol is multiplicative**: for full symbols `a` of order `m` and `b` of order
`m'`, `σ_{m + m'}(a b)(x, ξ) = σ_m(a)(x, ξ) ∘ σ_{m'}(b)(x, ξ)`. -/
theorem sectionClassicalFullSymbolPrincipalSymbol_mul {m' : ℝ}
    (a : sectionClassicalFullSymbolFiltration n M V E m)
    (b : sectionClassicalFullSymbolFiltration n M V E m') (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionClassicalFullSymbolPrincipalSymbol n M V E (m + m')
      ⟨a.val * b.val, SetLike.mul_mem_graded a.property b.property⟩).val x ξ =
        (sectionClassicalFullSymbolPrincipalSymbol n M V E m a).val x ξ ∘ₗ
          (sectionClassicalFullSymbolPrincipalSymbol n M V E m' b).val x ξ := by
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbolOfOrder_surjective a
  obtain ⟨Q, rfl⟩ := sectionClassicalFullSymbolOfOrder_surjective b
  have h : (⟨_, SetLike.mul_mem_graded (sectionClassicalFullSymbolOfOrder n M V E m P).property
      (sectionClassicalFullSymbolOfOrder n M V E m' Q).property⟩ :
        sectionClassicalFullSymbolFiltration n M V E (m + m')) =
      sectionClassicalFullSymbolOfOrder n M V E (m + m')
        ⟨P.val ∘ₗ Q.val,
          comp_mem_sectionClassicalPseudodifferentialOperators P.property Q.property⟩ := by
    refine Subtype.ext ?_
    simp only [coe_sectionClassicalFullSymbolOfOrder_apply, ← map_mul]
    rfl
  rw [h]
  simp only [sectionClassicalFullSymbolPrincipalSymbol_ofOrder,
    coe_sectionClassicalPrincipalSymbolLinearMap_apply]
  exact sectionClassicalPrincipalSymbol_comp P.property Q.property x ξ

end Algebra

end TauCeti
