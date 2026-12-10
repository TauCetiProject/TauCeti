/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Expansion
public import TauCeti.Algebra.Cluster.BasedChart.Subalgebra
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Grading
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Homogeneous components of a based chart

An additive degree on the exponent lattice grades the image of a based chart.
Its components are the spans of the normalized monomials of the respective degrees.
Faithfulness gives uniqueness of the homogeneous components inside the ambient algebra.
-/

public section

namespace TauCeti.BasedChart

variable {R L B G : Type*} [CommSemiring R] [AddCommGroup L] [Semiring B] [Algebra R B]
  [AddMonoid G] {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

/-- The degree-`g` submodule of the chart image for a degree map on its lattice. -/
noncomputable def grade (M : BasedChart u Λ B) (d : L →+ G) (g : G) : Submodule R B :=
  Submodule.span R ((fun a ↦ (M.monomial a : B)) '' {a | d a = g})

/-- The degree submodule is the span of the monomials of that degree. -/
theorem grade_def (M : BasedChart u Λ B) (d : L →+ G) (g : G) :
    M.grade d g = Submodule.span R ((fun a ↦ (M.monomial a : B)) '' {a | d a = g}) :=
  (rfl)

/-- The homogeneous submodule is the image of the corresponding twisted-algebra degree. -/
theorem grade_eq_map (M : BasedChart u Λ B) (d : L →+ G) (g : G) :
    M.grade d g = (TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d g).map
      M.eval.toLinearMap := by
  rw [TwistedMonoidAlgebra.gradeByAddHom_eq, TwistedMonoidAlgebra.gradeBy_eq_span_basis,
    Submodule.map_span, grade, Set.image_image]
  congr 1
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Multiplicative.ofAdd a, ha, ?_⟩
    simpa only [TwistedMonoidAlgebra.basis_apply, AlgHom.coe_toLinearMap,
      QuantumTorus.monomial_def] using M.eval_monomial a
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a.toAdd, ha, ?_⟩
    simpa only [TwistedMonoidAlgebra.basis_apply, AlgHom.coe_toLinearMap,
      QuantumTorus.monomial_def, ofAdd_toAdd] using (M.eval_monomial a.toAdd).symm

/-- A normalized monomial lies in the degree of its exponent. -/
theorem monomial_mem_grade (M : BasedChart u Λ B) (d : L →+ G) (a : L) :
    (M.monomial a : B) ∈ M.grade d (d a) :=
  Submodule.subset_span ⟨a, rfl, rfl⟩

/-- Over nontrivial scalars, a normalized monomial belongs only to its exponent's degree. -/
@[simp] theorem monomial_mem_grade_iff [Nontrivial R] (M : BasedChart u Λ B)
    (d : L →+ G) (g : G) (a : L) :
    (M.monomial a : B) ∈ M.grade d g ↔ d a = g := by
  refine ⟨fun h ↦ not_not.mp ?_, fun h ↦ h ▸ M.monomial_mem_grade d a⟩
  intro hne
  apply M.linearIndependent.notMem_span a
  refine Submodule.span_mono (Set.image_mono ?_) h
  intro b hb
  exact fun hab ↦ hne ((Set.mem_singleton_iff.mp hab) ▸ hb)

/-- An integer power of a normalized monomial has the corresponding multiple of its degree. -/
theorem zpow_monomial_mem_grade {H : Type*} [AddGroup H] (M : BasedChart u Λ B) (hΛ : Λ.IsAlt)
    (d : L →+ H) (a : L) (n : ℤ) :
    ((M.monomial a ^ n : Bˣ) : B) ∈ M.grade d (n • d a) := by
  rw [M.monomial_zpow hΛ, ← map_zsmul]
  exact M.monomial_mem_grade d _

/-- A product of homogeneous elements has the sum of their degrees. -/
theorem mul_mem_grade (M : BasedChart u Λ B) (d : L →+ G) {g h : G} {x y : B}
    (hx : x ∈ M.grade d g) (hy : y ∈ M.grade d h) : x * y ∈ M.grade d (g + h) := by
  simp only [grade_eq_map, Submodule.mem_map] at hx hy ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul M.eval a b⟩

/-- A natural power of a homogeneous element has the corresponding multiple of its degree. -/
theorem pow_mem_grade (M : BasedChart u Λ B) (d : L →+ G) {g : G} {x : B}
    (hx : x ∈ M.grade d g) (n : ℕ) : x ^ n ∈ M.grade d (n • g) := by
  simp only [grade_eq_map, Submodule.mem_map] at hx ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a ^ n, SetLike.pow_mem_graded n ha, map_pow M.eval a n⟩

/-- Degree zero is the subalgebra on the kernel of the degree map. -/
theorem grade_zero (M : BasedChart u Λ B) (d : L →+ G) :
    M.grade d 0 = (M.subalgebra d.ker).toSubmodule := by
  have hker : (d.ker : Set L) = {a | d a = 0} := by
    ext a
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_ofPred_eq]
  rw [toSubmodule_subalgebra, grade, hker]

/-- Every element of the chart image is a finite sum of homogeneous components. -/
theorem exists_sum_grade (M : BasedChart u Λ B) (d : L →+ G) {b : B}
    (hb : b ∈ M.eval.range) :
    ∃ (s : Finset G) (f : G → B), (∀ g, f g ∈ M.grade d g) ∧
      (∀ g ∉ s, f g = 0) ∧ ∑ g ∈ s, f g = b := by
  classical
  obtain ⟨p, rfl⟩ := hb
  let A := TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d
  let q := DirectSum.decompose A p
  refine ⟨q.support, fun g ↦ M.eval (q g), ?_, ?_, ?_⟩
  · intro g
    rw [grade_eq_map]
    exact Submodule.mem_map_of_mem (q g).property
  · intro g hg
    dsimp only
    rw [DFinsupp.notMem_support_iff.mp hg, Submodule.coe_zero, map_zero]
  · rw [← map_sum]
    exact congrArg M.eval (DirectSum.sum_support_decompose A p)

/-- Two homogeneous sums over the same finite set that agree in a faithful chart have
equal components at each index in that set. -/
theorem eq_of_sum_grade_eq (M : BasedChart u Λ B) (d : L →+ G)
    {s : Finset G} {f f' : G → B} (hf : ∀ g ∈ s, f g ∈ M.grade d g)
    (hf' : ∀ g ∈ s, f' g ∈ M.grade d g)
    (he : ∑ g ∈ s, f g = ∑ g ∈ s, f' g) {g : G} (hg : g ∈ s) :
    f g = f' g := by
  classical
  let A := TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d
  have liftSum {v : G → B} (hv : ∀ i ∈ s, v i ∈ M.grade d i) :
      ∃ (q : G → QuantumTorus R L u Λ),
        (∀ i ∈ s, q i ∈ A i ∧ M.eval (q i) = v i) := by
    have h (i) (hi : i ∈ s) :
        ∃ x ∈ A i, M.eval x = v i := by
      have hw := hv i hi
      rw [grade_eq_map, Submodule.mem_map] at hw
      exact hw
    exact ⟨fun i ↦ if hi : i ∈ s then (h i hi).choose else 0,
      fun i hi ↦ by simpa only [dite_eq_left hi] using (h i hi).choose_spec⟩
  obtain ⟨p, hp⟩ := liftSum hf
  obtain ⟨q, hq⟩ := liftSum hf'
  have evalSum (v : G → QuantumTorus R L u Λ) (x : G → B)
      (hv : ∀ i ∈ s, M.eval (v i) = x i) : M.eval (∑ i ∈ s, v i) = ∑ i ∈ s, x i := by
    rw [map_sum]
    exact Finset.sum_congr rfl hv
  have he' : ∑ i ∈ s, p i = ∑ i ∈ s, q i := M.eval_injective <| by
    rwa [evalSum p f (fun i hi ↦ (hp i hi).2), evalSum q f' (fun i hi ↦ (hq i hi).2)]
  have hpq : p g = q g :=
    (DirectSum.Decomposition.isInternal A).eq_of_finsetSum_eq
      (fun i hi ↦ (hp i hi).1) (fun i hi ↦ (hq i hi).1) he' hg
  rw [← (hp g hg).2, ← (hq g hg).2, hpq]

/-- Evaluation of a quantum-torus element lies in `M.grade d g` if and only if the element
lies in the corresponding graded piece of the quantum torus. -/
theorem mem_grade_iff_eval_mem (M : BasedChart u Λ B) (d : L →+ G) (g : G)
    (p : QuantumTorus R L u Λ) :
    M.eval p ∈ M.grade d g ↔
      p ∈ TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d g := by
  rw [grade_eq_map, Submodule.mem_map]
  exact ⟨fun ⟨q, hq, h⟩ ↦ M.eval_injective h ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- Evaluation of a quantum-torus element lies in `M.grade d g` if and only if every exponent
in its support has degree `g`. -/
theorem mem_grade_iff_support_subset (M : BasedChart u Λ B) (d : L →+ G) (g : G)
    (p : QuantumTorus R L u Λ) :
    M.eval p ∈ M.grade d g ↔ ∀ a ∈ ((QuantumTorus.basis u Λ).repr p).support, d a = g := by
  rw [M.mem_grade_iff_eval_mem, TwistedMonoidAlgebra.gradeByAddHom_eq,
    TwistedMonoidAlgebra.mem_gradeBy_iff]
  refine ⟨fun h a ha ↦ ?_, fun h m hm ↦ ?_⟩
  · have ha' : Multiplicative.ofAdd a ∈
        ((TwistedMonoidAlgebra.basis R (Multiplicative L)
          (QuantumTorus.factorSet u Λ)).repr p).support := by
      simpa only [Finsupp.mem_support_iff, ← QuantumTorus.basis_repr_apply] using ha
    exact h _ ha'
  · have hm' : m.toAdd ∈ ((QuantumTorus.basis u Λ).repr p).support := by
      simpa only [Finsupp.mem_support_iff, QuantumTorus.basis_repr_apply, ofAdd_toAdd] using hm
    exact h m.toAdd hm'

/-- Every homogeneous piece of a based chart lies inside the chart evaluation range. -/
theorem grade_le_range (M : BasedChart u Λ B) (d : L →+ G) (g : G) :
    M.grade d g ≤ M.eval.range.toSubmodule := by
  rw [grade_eq_map]
  rintro _ ⟨p, _, rfl⟩
  exact ⟨p, rfl⟩

/-- Every monomial subalgebra lies inside the chart evaluation range. -/
theorem subalgebra_le_range {S : Type*} [SetLike S L] (M : BasedChart u Λ B) (N : S) :
    M.subalgebra N ≤ M.eval.range := by
  rw [M.subalgebra_eq_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, _, rfl⟩
  exact ⟨QuantumTorus.monomial u Λ a, M.eval_monomial a⟩

/-- The internal grading of `M.eval.range` induced by an additive degree map `d : L →+ G`. -/
noncomputable def rangeGrading (M : BasedChart u Λ B) (d : L →+ G) (g : G) :
    Submodule R M.eval.range :=
  (M.grade d g).comap M.eval.range.val.toLinearMap

/-- Unfolds `rangeGrading`. -/
theorem rangeGrading_def (M : BasedChart u Λ B) (d : L →+ G) (g : G) :
    M.rangeGrading d g = (M.grade d g).comap M.eval.range.val.toLinearMap :=
  (rfl)

/-- Membership in `rangeGrading` is membership of the underlying element in `M.grade`. -/
@[simp]
theorem mem_rangeGrading_iff (M : BasedChart u Λ B) (d : L →+ G) {g : G} {x : M.eval.range} :
    x ∈ M.rangeGrading d g ↔ (x : B) ∈ M.grade d g :=
  (Iff.rfl)

/-- Membership in `rangeGrading` is equivalent to membership of the Laurent expansion in the
graded piece of the quantum torus. -/
theorem mem_rangeGrading_iff_laurentExpansion (M : BasedChart u Λ B) (d : L →+ G)
    {g : G} {x : M.eval.range} :
    x ∈ M.rangeGrading d g ↔
      M.laurentExpansion x ∈
        TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d g := by
  rw [mem_rangeGrading_iff, ← M.eval_laurentExpansion x, M.mem_grade_iff_eval_mem]

instance instGradedMonoidRangeGrading (M : BasedChart u Λ B) (d : L →+ G) :
    SetLike.GradedMonoid (M.rangeGrading d) where
  one_mem := by
    rw [mem_rangeGrading_iff, Subalgebra.coe_one, ← Units.val_one, ← M.monomial_zero,
      ← map_zero d]
    exact M.monomial_mem_grade d 0
  mul_mem _ _ _ _ hx hy := M.mul_mem_grade d hx hy

/-- The grading `rangeGrading` decomposes `M.eval.range` as an internal direct sum. -/
theorem isInternal_rangeGrading [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G) :
    DirectSum.IsInternal (M.rangeGrading d) :=
  TauCeti.DirectSum.isInternal_comap
    (TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d)
    (M.rangeGrading d) M.laurentExpansion.toAddMonoidHom M.laurentExpansion.injective
    (fun _ _ ↦ M.mem_rangeGrading_iff_laurentExpansion d)
    (fun _ _ ↦ ⟨M.laurentExpansion.symm _, M.laurentExpansion.apply_symm_apply _⟩)

/-- The `GradedAlgebra` instance on `M.eval.range` induced by an additive degree map. -/
noncomputable instance instGradedAlgebraRangeGrading [DecidableEq G] (M : BasedChart u Λ B)
    (d : L →+ G) : GradedAlgebra (M.rangeGrading d) :=
  (M.isInternal_rangeGrading d).gradedAlgebra

/-- The Laurent expansion equivalence as a graded algebra homomorphism. -/
noncomputable def laurentExpansionGraded [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G) :
    M.rangeGrading d →ₐᵍ[R]
      TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d where
  __ := M.laurentExpansion.toAlgHom
  map_mem := (M.mem_rangeGrading_iff_laurentExpansion d).mp

@[simp]
theorem coe_laurentExpansionGraded [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G)
    (x : M.eval.range) : M.laurentExpansionGraded d x = M.laurentExpansion x :=
  (rfl)

/-- Taking the homogeneous component of degree `g` in `M.eval.range` commutes with passing to the
Laurent expansion. -/
@[simp]
theorem laurentExpansion_decompose_rangeGrading [DecidableEq G] (M : BasedChart u Λ B)
    (d : L →+ G) (x : M.eval.range) (g : G) :
    M.laurentExpansion (DirectSum.decompose (M.rangeGrading d) x g : M.eval.range) =
      DirectSum.decompose
        (TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d)
        (M.laurentExpansion x) g :=
  (M.laurentExpansionGraded d).map_directSumDecompose

/-- The Laurent expansion of a homogeneous component restricts the basis coordinates to exponents of
degree `g`. -/
theorem basis_repr_laurentExpansion_decompose_rangeGrading [DecidableEq G]
    (M : BasedChart u Λ B) (d : L →+ G) (x : M.eval.range) (g : G) (a : L) :
    (QuantumTorus.basis u Λ).repr
        (M.laurentExpansion (DirectSum.decompose (M.rangeGrading d) x g : M.eval.range)) a =
      if d a = g then (QuantumTorus.basis u Λ).repr (M.laurentExpansion x) a else 0 := by
  rw [M.laurentExpansion_decompose_rangeGrading]
  let 𝒜 := TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d
  generalize M.laurentExpansion x = t
  induction t using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j y =>
    have hy : ∀ b ∈ ((QuantumTorus.basis u Λ).repr (y : QuantumTorus R L u Λ)).support,
        d b = j :=
      (M.mem_grade_iff_support_subset d j (y : QuantumTorus R L u Λ)).mp
        ((M.mem_grade_iff_eval_mem d j _).mpr y.property)
    by_cases hjg : j = g
    · subst hjg
      rw [DirectSum.decompose_of_mem_same 𝒜 y.property]
      split_ifs with hda
      · rfl
      · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hda (hy a hmem)
    · rw [DirectSum.decompose_of_mem_ne 𝒜 y.property hjg, map_zero, Finsupp.zero_apply]
      split_ifs with hda
      · exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hjg ((hy a hmem).symm.trans hda)).symm
      · rfl
  | add p q hp hq => simp [hp, hq, ite_add_zero]

/-- Every monomial subalgebra on an additive submonoid is homogeneous for `rangeGrading`. -/
theorem isHomogeneous_subalgebra [DecidableEq G] {S : Type*} [SetLike S L]
    [AddSubmonoidClass S L] (M : BasedChart u Λ B) (d : L →+ G) (N : S) :
    DirectSum.SetLike.IsHomogeneous (M.rangeGrading d)
      ((M.subalgebra N).comap M.eval.range.val) := by
  intro g x hx
  change (DirectSum.decompose (M.rangeGrading d) x g : B) ∈ M.subalgebra N
  rw [← M.eval_laurentExpansion, M.eval_mem_subalgebra_iff N]
  have hx' : (x : B) ∈ M.subalgebra N := hx
  rw [← M.eval_laurentExpansion x, M.eval_mem_subalgebra_iff N] at hx'
  intro a ha
  rw [SetLike.mem_coe, Finsupp.mem_support_iff,
    M.basis_repr_laurentExpansion_decompose_rangeGrading] at ha
  split_ifs at ha with hda
  · exact hx' (Finsupp.mem_support_iff.mpr ha)
  · exact False.elim (ha rfl)

end TauCeti.BasedChart
