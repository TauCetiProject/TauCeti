/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Subalgebra
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Grading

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

/-- A family of homogeneous elements can be transported by a degree comparison on the
monomials of its degree. -/
theorem grade_le (M : BasedChart u Λ B) {Λ' : LinearMap.BilinForm ℤ L}
    (N : BasedChart u Λ' B) {d e : L →+ G} {g h : G}
    (hm : ∀ a, d a = g → (M.monomial a : B) ∈ N.grade e h) :
    M.grade d g ≤ N.grade e h := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hm a ha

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
  have component (v : G → QuantumTorus R L u Λ) (hv : ∀ i ∈ s, v i ∈ A i) :
      (DirectSum.decompose A (∑ i ∈ s, v i) g : QuantumTorus R L u Λ) = v g := by
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, ← Submodule.coe_subtype, map_sum]
    rw [Finset.sum_eq_single_of_mem g hg]
    · exact DirectSum.decompose_of_mem_same A (hv g hg)
    · exact fun i hi hi' ↦ DirectSum.decompose_of_mem_ne A (hv i hi) hi'
  have hpq := congrArg (fun a ↦ (DirectSum.decompose A a g : QuantumTorus R L u Λ)) he'
  rw [component p (fun i hi ↦ (hp i hi).1), component q (fun i hi ↦ (hq i hi).1)] at hpq
  rw [← (hp g hg).2, ← (hq g hg).2, hpq]

end TauCeti.BasedChart
