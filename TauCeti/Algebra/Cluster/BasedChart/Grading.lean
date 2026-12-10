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

import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units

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

/-- The subalgebra generated by a set of monomials is homogeneous in the induced grading
of the chart range. -/
theorem isHomogeneous_subalgebra [DecidableEq G] {S : Type*} [SetLike S L]
    (M : BasedChart u Λ B) (d : L →+ G) (N : S) :
    DirectSum.SetLike.IsHomogeneous (M.eval.range.grading (M.grade d))
      ((M.subalgebra N).comap M.eval.range.val) := by
  rw [M.subalgebra_eq_adjoin]
  have hle : Algebra.adjoin R ((fun a ↦ (M.monomial a : B)) '' (N : Set L)) ≤ M.eval.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, _, rfl⟩
    exact ⟨_, M.eval_monomial a⟩
  rw [Algebra.comap_val_adjoin hle]
  refine Algebra.isHomogeneous_adjoin fun x hx ↦ ?_
  obtain ⟨a, _, ha⟩ := hx
  refine ⟨d a, (Subalgebra.mem_grading_iff _ _).mpr ?_⟩
  rw [Subalgebra.val_apply] at ha
  exact ha ▸ M.monomial_mem_grade d a

section Lifts

variable {A H : Type*} [Semiring A] [Algebra R A] [AddCommGroup H]

/-- If a chart monomial lifts homogeneously along an injective homomorphism, its inverse
lifts homogeneously in the opposite degree whenever it lies in the range. -/
theorem exists_mem_grade_inv_monomial [DecidableEq H] (M : BasedChart u Λ B)
    {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜] (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (g : L →+ H) {a : L} (hmon : ∃ x ∈ 𝒜 (g a), ι x = (M.monomial a : B))
    (hinv : (((M.monomial a)⁻¹ : Bˣ) : B) ∈ ι.range) :
    ∃ x ∈ 𝒜 (g (-a)), ι x = (((M.monomial a)⁻¹ : Bˣ) : B) := by
  obtain ⟨x, hx, hxe⟩ := hmon
  obtain ⟨y, hy⟩ := ι.mem_range.mp hinv
  have hxy : x * y = 1 := hι <| by rw [map_mul, hxe, hy, Units.mul_inv, map_one]
  have hyx : y * x = 1 := hι <| by rw [map_mul, hy, hxe, Units.inv_mul, map_one]
  let v : Aˣ := ⟨x, y, hxy, hyx⟩
  refine ⟨y, ?_, hy⟩
  rw [map_neg]
  exact v.val_inv_mem_graded hx

variable {I : Type*} {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)}

/-- If every coordinate of a based chart lifts to `𝒜` in degree `g eᵢ`, then every chart monomial
with nonnegative exponents lifts to `𝒜` in degree `g a`. -/
theorem exists_mem_grade_of_nonneg (M : BasedChart u Λ B) (hΛ : Λ.IsAlt)
    {𝒜 : H → Submodule R A} [SetLike.GradedMonoid 𝒜] (ι : A →ₐ[R] B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (M.monomial (Finsupp.single i 1) : B))
    {a : I →₀ ℤ} (ha : ∀ i, 0 ≤ a i) :
    ∃ x ∈ 𝒜 (g a), ι x = (M.monomial a : B) := by
  classical
  have hsingle (i : I) : ∃ x ∈ 𝒜 (g (Finsupp.single i (a i))),
      ι x = (M.monomial (Finsupp.single i (a i)) : B) := by
    obtain ⟨x, hx, hxe⟩ := hcoord i
    refine ⟨x ^ (a i).toNat, ?_, ?_⟩
    · have hsmul : (a i).toNat • g (Finsupp.single i 1) = g (Finsupp.single i (a i)) := by
        rw [← map_nsmul, Finsupp.smul_single, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (ha i)]
      simpa only [hsmul] using SetLike.pow_mem_graded (a i).toNat hx
    · rw [map_pow, hxe, M.val_monomial_pow hΛ, Finsupp.smul_single, nsmul_eq_mul,
        mul_one, Int.toNat_of_nonneg (ha i)]
  have hfin : ∀ F : Finset I,
      ∃ x ∈ 𝒜 (g (∑ i ∈ F, Finsupp.single i (a i))),
        ι x = (M.monomial (∑ i ∈ F, Finsupp.single i (a i)) : B) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      refine ⟨1, ?_, by rw [Finset.sum_empty, map_one, ← Units.val_one, M.monomial_zero]⟩
      simpa only [Finset.sum_empty, map_zero] using SetLike.one_mem_graded 𝒜
    | insert i F hi ih =>
      obtain ⟨y, hy, hye⟩ := ih
      obtain ⟨z, hz, hze⟩ := hsingle i
      let b := ∑ j ∈ F, Finsupp.single j (a j)
      let d := Finsupp.single i (a i)
      refine ⟨(((u ^ Λ d b)⁻¹ : Rˣ) : R) • (z * y), ?_, ?_⟩
      · rw [Finset.sum_insert hi, map_add]
        exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded hz hy)
      · rw [Finset.sum_insert hi, map_smul, map_mul, hze, hye, M.val_monomial_mul,
          smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hsum : ∑ i ∈ a.support, Finsupp.single i (a i) = a := a.sum_single
  simpa only [hsum] using hfin a.support

end Lifts

end TauCeti.BasedChart
