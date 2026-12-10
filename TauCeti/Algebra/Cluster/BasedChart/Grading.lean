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

instance instGradedMonoidGrade (M : BasedChart u Λ B) (d : L →+ G) :
    SetLike.GradedMonoid (M.grade d) where
  one_mem := by
    rw [← Units.val_one, ← M.monomial_zero, ← map_zero d]
    exact M.monomial_mem_grade d 0
  mul_mem _ _ _ _ hx hy := by
    simp only [grade_eq_map, Submodule.mem_map] at hx hy ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul M.eval a b⟩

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

/-- Membership in the induced grading is equivalent to membership of the Laurent expansion in the
graded piece of the quantum torus. -/
theorem mem_rangeGrading_iff_laurentExpansion (M : BasedChart u Λ B) (d : L →+ G)
    {g : G} {x : M.eval.range} :
    x ∈ M.eval.range.grading (M.grade d) g ↔
      M.laurentExpansion x ∈
        TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d g := by
  rw [Subalgebra.mem_grading_iff, ← M.eval_laurentExpansion x, M.mem_grade_iff_eval_mem]

/-- The induced grading of the chart range is an internal direct sum. -/
theorem isInternal_rangeGrading [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G) :
    DirectSum.IsInternal (M.eval.range.grading (M.grade d)) :=
  TauCeti.DirectSum.isInternal_comap
    (TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d)
    (M.eval.range.grading (M.grade d)) M.laurentExpansion.toAddMonoidHom
    M.laurentExpansion.injective
    (fun _ _ ↦ M.mem_rangeGrading_iff_laurentExpansion d)
    (fun _ _ ↦ ⟨M.laurentExpansion.symm _, M.laurentExpansion.apply_symm_apply _⟩)

/-- The `GradedAlgebra` instance on `M.eval.range` induced by an additive degree map. -/
noncomputable instance instGradedAlgebraRangeGrading [DecidableEq G] (M : BasedChart u Λ B)
    (d : L →+ G) : GradedAlgebra (M.eval.range.grading (M.grade d)) :=
  (M.isInternal_rangeGrading d).gradedAlgebra

/-- An element of the chart range lies in a grade precisely when it equals its component
in that degree. -/
theorem mem_grade_iff_coe_decompose_eq [DecidableEq G] (M : BasedChart u Λ B)
    (d : L →+ G) (x : M.eval.range) (g : G) :
    (x : B) ∈ M.grade d g ↔
      ((DirectSum.decompose (M.eval.range.grading (M.grade d)) x g : M.eval.range) : B) = x := by
  constructor
  · intro hx
    exact congrArg Subtype.val
      (DirectSum.decompose_of_mem_same _ (Subalgebra.mem_grading_iff _ _ |>.mpr hx))
  · intro hx
    rw [← hx]
    exact Subalgebra.mem_grading_iff _ _ |>.mp
      (DirectSum.decompose (M.eval.range.grading (M.grade d)) x g).property

/-- A subalgebra contained in the chart range inherits an internal grading if it contains the
homogeneous components of each of its elements. -/
theorem isInternal_grading_of_isHomogeneous [DecidableEq G] (M : BasedChart u Λ B)
    (d : L →+ G) {T : Subalgebra R B} (hT : T ≤ M.eval.range)
    (hh : DirectSum.SetLike.IsHomogeneous (M.eval.range.grading (M.grade d))
      (T.comap M.eval.range.val)) :
    DirectSum.IsInternal (T.grading (M.grade d)) := by
  let ι := Subalgebra.inclusion hT
  refine TauCeti.DirectSum.isInternal_comap (M.eval.range.grading (M.grade d))
    (T.grading (M.grade d)) ι.toLinearMap (Subalgebra.inclusion_injective hT)
    (fun _ _ ↦ by
      simp only [Subalgebra.mem_grading_iff, AlgHom.coe_toLinearMap, ι, Subalgebra.coe_inclusion])
    fun g x ↦ ?_
  have hmem : ι x ∈ T.comap M.eval.range.val := by
    simpa only [Subalgebra.mem_comap, Subalgebra.val_apply, ι, Subalgebra.coe_inclusion]
      using x.property
  exact ⟨⟨_, hh g hmem⟩, rfl⟩

/-- The inclusion into the chart range preserves the gradings induced by the chart degree. -/
noncomputable def gradedInclusionRange [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G)
    {T : Subalgebra R B} (hT : T ≤ M.eval.range) [GradedAlgebra (T.grading (M.grade d))] :
    T.grading (M.grade d) →ₐᵍ[R] M.eval.range.grading (M.grade d) where
  __ := Subalgebra.inclusion hT
  map_mem := by
    intro g x hx
    -- GradedAlgHom checks membership using the underlying ring homomorphism.
    change Subalgebra.inclusion hT x ∈ M.eval.range.grading (M.grade d) g
    simpa only [Subalgebra.mem_grading_iff, Subalgebra.coe_inclusion] using hx

/-- The graded inclusion into the chart range acts by the underlying subalgebra inclusion. -/
@[simp]
theorem gradedInclusionRange_apply [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G)
    {T : Subalgebra R B} (hT : T ≤ M.eval.range) [GradedAlgebra (T.grading (M.grade d))] (x : T) :
    M.gradedInclusionRange d hT x = Subalgebra.inclusion hT x :=
  (rfl)

/-- A subalgebra and the chart range give the same ambient value for each homogeneous component. -/
theorem coe_decompose_grading_eq_range [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G)
    {T : Subalgebra R B} (hT : T ≤ M.eval.range) [GradedAlgebra (T.grading (M.grade d))]
    (x : T) (g : G) :
    ((DirectSum.decompose (T.grading (M.grade d)) x g : T) : B) =
      ((DirectSum.decompose (M.eval.range.grading (M.grade d)) (Subalgebra.inclusion hT x) g :
        M.eval.range) : B) := by
  simpa only [gradedInclusionRange_apply, Subalgebra.coe_inclusion] using
    congrArg Subtype.val
      (map_directSumDecompose (T.grading (M.grade d)) (M.eval.range.grading (M.grade d))
        (M.gradedInclusionRange d hT) (x := x) (i := g))

/-- The Laurent expansion equivalence as a graded algebra homomorphism. -/
noncomputable def laurentExpansionGraded [DecidableEq G] (M : BasedChart u Λ B) (d : L →+ G) :
    (M.eval.range.grading (M.grade d)) →ₐᵍ[R]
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
    M.laurentExpansion
        (DirectSum.decompose (M.eval.range.grading (M.grade d)) x g : M.eval.range) =
      DirectSum.decompose
        (TwistedMonoidAlgebra.gradeByAddHom R L (QuantumTorus.factorSet u Λ) d)
        (M.laurentExpansion x) g :=
  (M.laurentExpansionGraded d).map_directSumDecompose

/-- The Laurent expansion of a homogeneous component restricts the basis coordinates to exponents of
degree `g`. -/
theorem basis_repr_laurentExpansion_decompose_rangeGrading [DecidableEq G]
    (M : BasedChart u Λ B) (d : L →+ G) (x : M.eval.range) (g : G) (a : L) :
    (QuantumTorus.basis u Λ).repr
        (M.laurentExpansion
          (DirectSum.decompose (M.eval.range.grading (M.grade d)) x g : M.eval.range)) a =
      if d a = g then (QuantumTorus.basis u Λ).repr (M.laurentExpansion x) a else 0 := by
  rw [M.laurentExpansion_decompose_rangeGrading]
  simpa only [QuantumTorus.basis_repr_apply] using
    TwistedMonoidAlgebra.repr_decompose_gradeByAddHom R L (QuantumTorus.factorSet u Λ) d
      (M.laurentExpansion x) g a

/-- The ambient value of a homogeneous component is independent of the witness that the
element lies in the chart range, and respects equality of the degree maps. -/
theorem coe_decompose_rangeGrading_congr [DecidableEq G] (M : BasedChart u Λ B)
    {d₁ d₂ : L →+ G} (hd : d₁ = d₂) {x : B} (hx₁ hx₂ : x ∈ M.eval.range) (g : G) :
    ((DirectSum.decompose (M.eval.range.grading (M.grade d₁)) ⟨x, hx₁⟩ g : M.eval.range) : B) =
      ((DirectSum.decompose (M.eval.range.grading (M.grade d₂)) ⟨x, hx₂⟩ g :
        M.eval.range) : B) := by
  subst hd
  have hx : (⟨x, hx₁⟩ : M.eval.range) = ⟨x, hx₂⟩ := Subtype.ext rfl
  rw [hx]

/-- Every monomial subalgebra on an additive submonoid is homogeneous in the induced grading
of the chart range. -/
theorem isHomogeneous_subalgebra [DecidableEq G] {S : Type*} [SetLike S L]
    [AddSubmonoidClass S L] (M : BasedChart u Λ B) (d : L →+ G) (N : S) :
    DirectSum.SetLike.IsHomogeneous (M.eval.range.grading (M.grade d))
      ((M.subalgebra N).comap M.eval.range.val) := by
  intro g x hx
  simp only [Subalgebra.mem_comap, Subalgebra.val_apply,
    ← M.eval_laurentExpansion, M.eval_mem_subalgebra_iff N] at hx ⊢
  intro a ha
  rw [SetLike.mem_coe, Finsupp.mem_support_iff,
    M.basis_repr_laurentExpansion_decompose_rangeGrading] at ha
  split_ifs at ha with hda
  · exact hx (Finsupp.mem_support_iff.mpr ha)
  · exact False.elim (ha rfl)

end TauCeti.BasedChart
