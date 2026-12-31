/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Integral
public import TauCeti.GroupTheory.Presentation.Coxeter
public import TauCeti.LinearAlgebra.BilinearForm.Enriques.PositiveIsometryGroup
public import TauCeti.LinearAlgebra.BilinearForm.Enriques.T237
import TauCeti.Algebra.Order.BigOperators.NoetherInequality
import TauCeti.LinearAlgebra.BilinearForm.ReflectionReduction
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# The positive orthogonal group of the Enriques lattice

The simple reflections of T237 act on the lattice of an isotropic 10-sequence.
As for the T246 action in `TauCeti.GroupTheory.Coxeter.Reye.Lattice`, we transport
`CoxeterSystem.reflectionRepresentationOfBasis` along an integral basis to obtain
a faithful representation. Here the roots span the whole lattice.

The vector `δ` of square ten orients the positive cone. For chamber reduction we use
a different height vector, pairing to one with each simple root. This lets us apply
`LinearMap.BilinForm.exists_mem_reflectionSubgroup_forall_apply_nonneg` directly.
For the orbit of `δ`, subtracting three from each intersection number brings the
chamber inequalities into the setting of `TauCeti.noether_inequality`.
This forces the chamber representative to be `δ`. Its stabilizer acts by permutations,
giving the isomorphism `t237ActionEquiv` onto the full positive orthogonal group.

## References

* C. Peters and H. Sterk, *On K3 double planes covering Enriques surfaces*, Appendix A,
  Lemma A.2(i).
* I. Dolgachev, *A brief introduction to Enriques surfaces*, §3.
-/

public section

namespace TauCeti

/-- The T237 diagram, with the extra node attached to the third node of the chain. -/
def t237Diagram : CoxeterMatrix (Fin 10) :=
  coxeterMatrixOfEdges [(0, 3), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]

/-- The Coxeter exponents of T237. -/
theorem t237Diagram_apply (i j : Fin 10) :
    t237Diagram i j = if i = j then 1 else
      if CartanMatrix.E 10 (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = -1 then 3 else 2 := by
  rw [t237Diagram, coxeterMatrixOfEdges_apply]
  revert i j
  decide

/-- The integral Coxeter form in Bourbaki numbering. -/
theorem integralGramMatrix_t237Diagram (i j : Fin 10) :
    t237Diagram.integralGramMatrix i j =
      CartanMatrix.E 10 (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  rw [CoxeterMatrix.integralGramMatrix_apply]
  revert i j
  decide

/-- The integral matrix realizes twice the standard geometric form. -/
theorem algebraMap_integralGramMatrix_t237Diagram (i j : Fin 10) :
    algebraMap ℤ ℝ (t237Diagram.integralGramMatrix i j) =
      2 * t237Diagram.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by
  apply t237Diagram.algebraMap_integralGramMatrix_eq_two_mul_geometricForm_of_le_three
  rw [t237Diagram_apply]
  split_ifs <;> decide

end TauCeti

open TauCeti

namespace LinearMap.BilinForm.IsotropicTenSequence

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M} (s : IsotropicTenSequence B)

/-- The action of the abstract T237 Coxeter group on the lattice of the sequence. -/
noncomputable def t237Action : t237Diagram.Group →* (s.lattice ≃ₗ[ℤ] s.lattice) :=
  (GeneralLinearGroup.generalLinearEquiv ℤ s.lattice).toMonoidHom.comp
    (t237Diagram.toCoxeterSystem.reflectionRepresentationOfBasis (algebraMap ℤ ℝ).injective_int
      algebraMap_integralGramMatrix_t237Diagram s.t237Basis).asGroupHom

/-- Evaluation in terms of the integral realization in the simple root basis. -/
theorem t237Action_apply (w : t237Diagram.Group) (x : s.lattice) :
    s.t237Action w x = t237Diagram.toCoxeterSystem.reflectionRepresentationOfBasis
      (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_t237Diagram s.t237Basis w x := by
  simp [t237Action, GeneralLinearGroup.coeFn_generalLinearEquiv, Representation.asGroupHom_apply]

/-- The T237 representation is faithful. -/
theorem t237Action_injective : Function.Injective s.t237Action := by
  intro v w h
  apply t237Diagram.toCoxeterSystem.reflectionRepresentationOfBasis_injective
    (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_t237Diagram s.t237Basis
  exact LinearMap.ext fun x ↦ by rw [← t237Action_apply, ← t237Action_apply, h]

/-- The generator at node `i` acts by reflection in the corresponding root. -/
theorem t237Action_simple_apply (i : Fin 10) (x : s.lattice) :
    s.t237Action (t237Diagram.simple i) x =
      x + B x (s.t237Root i) • s.t237Root i := by
  let f := (B.restrict s.lattice).flip (s.t237Root i)
  suffices (s.t237Action (t237Diagram.simple i)).toLinearMap =
      LinearMap.id + f.smulRight (s.t237Root i) from by
    simpa [f] using LinearMap.congr_fun this x
  refine s.t237Basis.ext fun j ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, t237Action_apply, ← CoxeterMatrix.toCoxeterSystem_simple,
    CoxeterSystem.reflectionRepresentationOfBasis_simple_basis,
    ← (t237Diagram.isSymm_integralGramMatrix).apply i j, integralGramMatrix_t237Diagram]
  simp [f, apply_t237Root_t237Root, sub_eq_add_neg]

/-- Every element preserves the intersection form on the lattice. -/
@[simp]
theorem apply_t237Action_t237Action (w : t237Diagram.Group) (x y : s.lattice) :
    B (s.t237Action w x) (s.t237Action w y) = B x y := by
  have he : B.restrict s.lattice = -Matrix.toBilin s.t237Basis t237Diagram.integralGramMatrix := by
    refine LinearMap.BilinForm.ext_basis s.t237Basis fun i j ↦ ?_
    simp only [LinearMap.neg_apply, Matrix.toBilin_apply_basis]
    simp [apply_t237Root_t237Root, integralGramMatrix_t237Diagram]
  have hf (u v : s.lattice) :
      B u v = -Matrix.toBilin s.t237Basis t237Diagram.integralGramMatrix u v := by
    simpa using LinearMap.congr_fun₂ he u v
  rw [hf, hf x y, t237Action_apply, t237Action_apply, neg_inj]
  exact t237Diagram.toCoxeterSystem.toBilin_reflectionRepresentationOfBasis
    (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_t237Diagram s.t237Basis w x y

/-! ### The chain subgroup -/

/-- The reflection in a difference interchanges the two consecutive isotropic vectors. -/
@[simp]
theorem t237Action_simple_succ_latticeF (i : Fin 9) (j : Fin 10) :
    s.t237Action (t237Diagram.simple i.succ) (s.latticeF j) =
      s.latticeF (Equiv.swap i.castSucc i.succ j) := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [t237Action_simple_apply, t237Root_succ]
  by_cases hj : j = i.castSucc
  · simp [hj, s.apply_f_f, h]
  by_cases hj' : j = i.succ
  · simp [hj', s.apply_f_f, h.symm]
  simp [s.apply_f_f, hj, hj', Equiv.swap_apply_of_ne_of_ne hj hj']

/-- Every permutation of the isotropic sequence is realized by a T237 element fixing `δ`. -/
theorem exists_t237Action_perm (σ : Equiv.Perm (Fin 10)) :
    ∃ w, s.t237Action w s.latticeDelta = s.latticeDelta ∧
      ∀ i, s.t237Action w (s.latticeF i) = s.latticeF (σ i) := by
  have hs : σ ∈ Submonoid.closure
      (Set.range fun i : Fin 9 ↦ Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  induction hs using Submonoid.closure_induction with
  | mem σ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨t237Diagram.simple i.succ, by simp [t237Action_simple_apply],
      s.t237Action_simple_succ_latticeF i⟩
  | one => exact ⟨1, by simp⟩
  | mul σ τ _ _ ih ik =>
    obtain ⟨v, hv, hv'⟩ := ih
    obtain ⟨w, hw, hw'⟩ := ik
    exact ⟨v * w, by simp [hw, hv, hw', hv']⟩

/-! ### Orientation of the positive cone -/

/-- The simple reflections, hence all products of them, preserve orientation of the cone. -/
@[simp]
theorem t237Action_mem_positiveIsometryGroup (w : t237Diagram.Group) :
    s.t237Action w ∈ s.positiveIsometryGroup := by
  induction w using t237Diagram.toCoxeterSystem.simple_induction with
  | one => rw [map_one]; exact one_mem _
  | mul v w hv hw => rw [map_mul]; exact mul_mem hv hw
  | simple i =>
    rw [CoxeterMatrix.toCoxeterSystem_simple, mem_positiveIsometryGroup_iff]
    refine ⟨mem_isometryGroup_iff.mpr (s.apply_t237Action_t237Action _), ?_⟩
    cases i using Fin.cases <;> norm_num [t237Action_simple_apply]

/-! ### The stabilizer of δ -/

variable {s} {g : s.lattice ≃ₗ[ℤ] s.lattice}

/-- An isometry fixing `δ` is already in the image of the T237 group. -/
theorem mem_range_t237Action_of_apply_latticeDelta_eq
    (hg : g ∈ (B.restrict s.lattice).isometryGroup) (hd : g s.latticeDelta = s.latticeDelta) :
    g ∈ s.t237Action.range := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_apply_latticeDelta_eq hg hd
  obtain ⟨w, hw, hw'⟩ := s.exists_t237Action_perm σ
  refine ⟨w, LinearEquiv.toLinearMap_injective (s.t237Basis.ext fun i ↦ ?_)⟩
  cases i using Fin.cases <;> simp [hw, hw', hd, hσ]

/-! ### Reduction to the chamber -/

variable (s)

/-- Every vector of nonnegative square and positive height has a representative in
the closed T237 chamber. -/
theorem exists_t237Action_forall_apply_nonneg (x : s.lattice) (hx : 0 ≤ B x x)
    (hd : 0 < B x s.δ) : ∃ w, ∀ i, 0 ≤ B (s.t237Action w x) (s.t237Root i) := by
  obtain ⟨ρ, hρ, hδ, hr⟩ := s.exists_apply_t237Root_eq_one
  have hB := s.isSymm_restrict_lattice
  have hneg (y : s.lattice) (hy : (B.restrict s.lattice) y s.latticeDelta = 0) :
      (B.restrict s.lattice) y y ≤ 0 :=
    s.apply_self_nonpos_of_apply_δ_eq_zero y.property (by simpa using hy)
  have hpos : 0 < (B.restrict s.lattice) ρ ρ := by simp [hρ]
  have hxρ := apply_pos_of_apply_self_pos hB (by simp : 0 < (B.restrict s.lattice)
    s.latticeDelta s.latticeDelta) hneg (x := x) hx hpos (by simpa using hd) (by simp [hδ])
  have hΦ : ∀ r ∈ Set.range s.t237Root, IsReflective (B.restrict s.lattice) r ∧
      (B.restrict s.lattice) r r < 0 ∧ 0 < (B.restrict s.lattice) r ρ := by
    rintro _ ⟨i, rfl⟩
    have hrr : (B.restrict s.lattice) (s.t237Root i) (s.t237Root i) = -2 :=
      s.apply_t237Root_self i
    refine ⟨IsReflective.of_dvd_two _ (by rw [hrr]; decide), by rw [hrr]; decide, ?_⟩
    rw [hB.eq]
    exact zero_lt_one.trans_eq (hr i).symm
  obtain ⟨g, hg, hch, _⟩ := exists_mem_reflectionSubgroup_forall_apply_nonneg hB hpos
    (fun _ ↦ apply_self_nonpos_of_apply_eq_zero hB hneg hpos) hΦ hx hxρ
  have hle : (B.restrict s.lattice).reflectionSubgroup (Set.range s.t237Root) ≤
      s.t237Action.range := by
    apply reflectionSubgroup_le_iff.mpr
    rintro _ ⟨i, rfl⟩ hi
    refine ⟨t237Diagram.simple i, LinearEquiv.ext fun y ↦ ?_⟩
    have hc := IsReflective.apply_self_mul_coroot_apply _ hi (y := y)
    rw [hB.eq (s.t237Root i) y] at hc
    simp only [restrict_apply, domRestrict_apply, apply_t237Root_self] at hc
    have he : IsReflective.coroot (B.restrict s.lattice) hi y = -B y (s.t237Root i) := by omega
    rw [t237Action_simple_apply, Module.reflection_apply, he, neg_smul, sub_neg_eq_add]
  obtain ⟨w, rfl⟩ := hle hg
  exact ⟨w, fun i ↦ hch _ ⟨i, rfl⟩⟩

variable {s}

/-- The only member of the positive orthogonal orbit of `δ` in the chamber is `δ`. -/
theorem apply_latticeDelta_eq_of_forall_apply_t237Root_nonneg
    (hg : g ∈ s.positiveIsometryGroup) (h : ∀ i, 0 ≤ B (g s.latticeDelta) (s.t237Root i)) :
    g s.latticeDelta = s.latticeDelta := by
  let x := g s.latticeDelta
  let d := B x s.δ - 9
  let m := fun i ↦ B x (s.f i) - 3
  obtain ⟨ha, hb⟩ := (s.forall_apply_t237Root_nonneg_iff x).mp h
  have hm (i) : 0 ≤ m i := sub_nonneg.mpr (three_le_apply_latticeDelta_f hg i)
  have hsum : ∑ i, m i = 3 * d - 3 := by
    simp [m, d, Finset.sum_sub_distrib, s.sum_apply_f]
    ring
  have hxx : B x x = 10 := by
    simpa [x] using mem_isometryGroup_iff.mp (s.mem_positiveIsometryGroup_iff.mp hg).1
      s.latticeDelta s.latticeDelta
  have hsq : ∑ i, m i ^ 2 = d ^ 2 - 1 := by
    rw [s.apply_eq_mul_sub_sum x.property] at hxx
    simp only [m, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_apply_f, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
    norm_num [sq]
    linarith
  have hd : d ≤ 1 := by
    by_contra! hgt
    have hn : d < m 0 + m 1 + m 2 := noether_inequality
      (by decide) (by omega) hm (fun _ _ hij ↦ sub_le_sub (ha hij) le_rfl) hsum hsq
    dsimp [d, m] at hn
    omega
  have hle : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ ↦ hm i
  have he : B x s.δ = 10 := by unfold d at hd hsum; omega
  have he' : B s.δ x = 10 := by simpa [he] using s.isSymm_restrict_lattice.eq s.latticeDelta x
  apply Subtype.ext
  rw [coe_latticeDelta, ← sub_eq_zero]
  exact s.eq_zero_of_apply_δ_eq_zero (x := (x : M) - s.δ) (sub_mem x.property s.δ_mem_lattice)
    (by simp [he]) (by simp [he, he', hxx])

variable (s)

/-- **Generation of the positive orthogonal group.** Every integral isometry preserving
the positive half of the cone is a product of the ten simple reflections. -/
theorem range_t237Action : s.t237Action.range = s.positiveIsometryGroup := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact s.t237Action_mem_positiveIsometryGroup w
  intro g hg
  obtain ⟨hi, hp⟩ := s.mem_positiveIsometryGroup_iff.mp hg
  have hsq : B (g s.latticeDelta) (g s.latticeDelta) = 10 := by
    simpa using mem_isometryGroup_iff.mp hi s.latticeDelta s.latticeDelta
  obtain ⟨w, hw⟩ := s.exists_t237Action_forall_apply_nonneg (g s.latticeDelta) (by omega) hp
  have hwg := s.positiveIsometryGroup.mul_mem (s.t237Action_mem_positiveIsometryGroup w) hg
  have he := apply_latticeDelta_eq_of_forall_apply_t237Root_nonneg hwg (by simpa using hw)
  exact (s.t237Action.range.mul_mem_cancel_left (x := s.t237Action w) ⟨w, rfl⟩).mp
    (mem_range_t237Action_of_apply_latticeDelta_eq (s.mem_positiveIsometryGroup_iff.mp hwg).1 he)

/-- The Coxeter presentation of the positive orthogonal group of the sequence lattice,
with inverse taking an isometry to its unique T237 element. -/
noncomputable def t237ActionEquiv : t237Diagram.Group ≃* s.positiveIsometryGroup :=
  (MonoidHom.ofInjective s.t237Action_injective).trans (MulEquiv.subgroupCongr s.range_t237Action)

@[simp]
theorem coe_t237ActionEquiv_apply (w : t237Diagram.Group) :
    (s.t237ActionEquiv w : s.lattice ≃ₗ[ℤ] s.lattice) = s.t237Action w := (rfl)

/-- The Coxeter group element recovered by the inverse acts as the original isometry. -/
@[simp]
theorem t237Action_t237ActionEquiv_symm_apply (g : s.positiveIsometryGroup) :
    s.t237Action (s.t237ActionEquiv.symm g) = g := by
  rw [← coe_t237ActionEquiv_apply, MulEquiv.apply_symm_apply]

end LinearMap.BilinForm.IsotropicTenSequence
