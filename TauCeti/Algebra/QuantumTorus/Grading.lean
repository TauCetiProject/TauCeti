/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Map
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Grading
public import Mathlib.Algebra.Lie.Graded

/-!
# Exponent gradings on based quantum tori

The based quantum torus `TauCeti.QuantumTorus R L u Λ` carries an internal `L`-grading whose
degree-`p` piece is `R • z^p` (`TauCeti.QuantumTorus.grade`), obtained directly from
`TauCeti.TwistedMonoidAlgebra.gradeByAddHom`. Over a commutative ring, the associative commutator
makes it an `L`-graded Lie algebra. Lattice maps, coefficient maps, and the untwisting
equivalence `TauCeti.QuantumTorus.untwistedEquiv` are all compatible with this grading.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii), for the Laurent grading on the twisted group algebra.
-/

public section

namespace TauCeti.QuantumTorus

section Grading

variable (R L : Type*) [CommSemiring R] [AddCommGroup L]
  (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

/-- The `L`-grading of `QuantumTorus R L u Λ`, whose degree-`p` piece is `R ∙ monomial u Λ p`. -/
noncomputable abbrev grade : L → Submodule R (QuantumTorus R L u Λ) :=
  TwistedMonoidAlgebra.gradeByAddHom R L (factorSet u Λ) (AddMonoidHom.id L)

variable {R L u Λ}

/-- An element has degree `p` if and only if its basis support is contained in `{p}`. -/
theorem mem_grade_iff (p : L) (x : QuantumTorus R L u Λ) :
    x ∈ grade R L u Λ p ↔ ∀ a ∈ ((basis u Λ).repr x).support, a = p := by
  rw [grade, TwistedMonoidAlgebra.gradeByAddHom_eq, TwistedMonoidAlgebra.mem_gradeBy_iff]
  constructor
  · intro h a ha
    have ha' : Multiplicative.ofAdd a ∈
        ((TwistedMonoidAlgebra.basis R (Multiplicative L) (factorSet u Λ)).repr x).support := by
      simpa only [Finsupp.mem_support_iff, ← basis_repr_apply] using ha
    exact h _ ha'
  · intro h g hg
    have hg' : g.toAdd ∈ ((basis u Λ).repr x).support := by
      simpa only [Finsupp.mem_support_iff, basis_repr_apply, ofAdd_toAdd] using hg
    exact h g.toAdd hg'

/-- The degree-`p` piece of the quantum torus is the span of `monomial u Λ p`. -/
theorem grade_eq_span_singleton (p : L) :
    grade R L u Λ p = R ∙ monomial u Λ p := by
  ext x
  rw [mem_grade_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    classical
    refine ⟨(basis u Λ).repr x p, ?_⟩
    apply (basis u Λ).repr.injective
    ext a
    simp only [← basis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with hpa
    · rw [hpa]
    · by_contra hne
      exact hpa (h a (Finsupp.mem_support_iff.mpr (Ne.symm hne))).symm
  · rintro ⟨r, rfl⟩ a ha
    have : a ∈ (Finsupp.single p r).support := by
      simpa only [← basis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one] using ha
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset this)

/-- Every normalized monomial lies in the homogeneous piece of its exponent. -/
theorem monomial_mem_grade (p : L) :
    monomial u Λ p ∈ grade R L u Λ p := by
  rw [grade_eq_span_singleton]
  exact Submodule.mem_span_singleton_self _

/-- A scalar multiple of a normalized monomial lies in the homogeneous piece of its exponent. -/
theorem smul_monomial_mem_grade (r : R) (p : L) :
    r • monomial u Λ p ∈ grade R L u Λ p :=
  Submodule.smul_mem _ r (monomial_mem_grade p)

/-- Homogeneous projection onto grade `p` keeps only the `p`-coefficient in the monomial
basis. -/
@[simp]
theorem basis_repr_decompose_grade [DecidableEq L] (x : QuantumTorus R L u Λ) (p a : L) :
    (basis u Λ).repr (DirectSum.decompose (grade R L u Λ) x p : QuantumTorus R L u Λ) a =
      if a = p then (basis u Λ).repr x a else 0 := by
  rw [basis_repr_apply, basis_repr_apply]
  exact TwistedMonoidAlgebra.repr_decompose_gradeByAddHom R L (factorSet u Λ)
    (AddMonoidHom.id L) x p a

end Grading

section MapCompatibility

/-- Lattice maps send homogeneous pieces into the pushed-forward homogeneous pieces. -/
theorem mapLattice_mem_grade {R L L' : Type*} [CommSemiring R] [AddCommGroup L]
    [AddCommGroup L'] (u : Rˣ) {Λ : LinearMap.BilinForm ℤ L}
    {Λ' : LinearMap.BilinForm ℤ L'} (f : L →+ L') (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    {p : L} {x : QuantumTorus R L u Λ} (hx : x ∈ grade R L u Λ p) :
    mapLattice u f hf x ∈ grade R L' u Λ' (f p) := by
  rw [grade_eq_span_singleton, Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  rw [map_smul, mapLattice_monomial]
  exact smul_monomial_mem_grade r (f p)

/-- Coefficient maps preserve homogeneity in every exponent degree. -/
theorem mapRingHom_mem_grade {R S L : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommGroup L] {u : Rˣ} {u' : Sˣ} (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S)
    (hφ : φ (u : R) = u') {p : L} {x : QuantumTorus R L u Λ} (hx : x ∈ grade R L u Λ p) :
    mapRingHom Λ φ hφ x ∈ grade S L u' Λ p := by
  rw [grade_eq_span_singleton, Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  rw [mapRingHom_smul, mapRingHom_monomial]
  exact smul_monomial_mem_grade (φ r) p

/-- Untwisting identifies each homogeneous piece of the quantum torus with the corresponding
homogeneous piece of the ordinary group algebra `AddMonoidAlgebra R L`. -/
@[simp]
theorem map_grade_untwistedEquiv {R L : Type*} [CommSemiring R] [AddCommGroup L] (u : Rˣ)
    (Λ : LinearMap.BilinForm ℤ L) (h : ∀ a b, u ^ Λ a b = 1) (p : L) :
    (grade R L u Λ p).map (untwistedEquiv u Λ h).toLinearMap =
      AddMonoidAlgebra.grade R p := by
  rw [grade_eq_span_singleton, Submodule.map_span, Set.image_singleton,
    AlgEquiv.toLinearMap_apply, untwistedEquiv_monomial, AddMonoidAlgebra.grade_eq_lsingle_range]
  ext x
  simp only [Submodule.mem_span_singleton, LinearMap.mem_range,
    AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, eq_comm]

/-- Membership in a homogeneous piece is preserved and reflected by `untwistedEquiv`. -/
theorem untwistedEquiv_mem_grade_iff {R L : Type*} [CommSemiring R] [AddCommGroup L] {u : Rˣ}
    {Λ : LinearMap.BilinForm ℤ L} (h : ∀ a b, u ^ Λ a b = 1) (p : L)
    (x : QuantumTorus R L u Λ) :
    untwistedEquiv u Λ h x ∈ AddMonoidAlgebra.grade R p ↔ x ∈ grade R L u Λ p := by
  rw [← map_grade_untwistedEquiv u Λ h p, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [(untwistedEquiv u Λ h).injective hyx] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end MapCompatibility

section LieGrading

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The commutator bracket respects the `L`-grading of `QuantumTorus R L u Λ`. -/
instance instGradedBracketGrade {R L : Type*} [CommRing R] [AddCommGroup L]
    (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) :
    SetLike.GradedBracket (grade R L u Λ) (grade R L u Λ) where
  bracket_mem {i j x y} hx hy := by
    rw [Ring.lie_def]
    exact sub_mem (SetLike.GradedMul.mul_mem hx hy)
      (by simpa only [vadd_eq_add, add_comm j i] using SetLike.GradedMul.mul_mem hy hx)

/-- Over a commutative ring, the based quantum torus is an `L`-graded Lie algebra under the
associative commutator. -/
@[instance_reducible]
noncomputable def gradedLieAlgebraGrade {R L : Type*} [CommRing R] [AddCommGroup L]
    [DecidableEq L] (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) :
    GradedLieAlgebra (grade R L u Λ) where
  toDecomposition := inferInstance
  toGradedBracket := instGradedBracketGrade u Λ

end LieGrading

end TauCeti.QuantumTorus
