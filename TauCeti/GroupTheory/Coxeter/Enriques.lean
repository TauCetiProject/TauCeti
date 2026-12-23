/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Integral
public import TauCeti.GroupTheory.Presentation.Coxeter
public import TauCeti.LinearAlgebra.BilinearForm.Enriques.T237
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.IntegralLattice.PlaneMarking.WeylGroup
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# The positive orthogonal group of the Enriques lattice

The simple reflections of T237 act on the lattice of an isotropic 10-sequence.
As for the T246 action in `TauCeti.GroupTheory.Coxeter.Reye.Lattice`, we transport
`CoxeterSystem.reflectionRepresentationOfBasis` along an integral basis to obtain
a faithful representation. Here the roots span the whole lattice.

We orient the positive cone by the vector `δ` of square ten. The chain reflections
permute the ten isotropic vectors. After sorting the intersection numbers, reflection
in the remaining root reduces the height until the vector is in the chamber.
For the orbit of `δ`, subtracting three from each intersection number brings the
chamber inequalities into the setting of `TauCeti.IntegralLattice.noether_inequality`.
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
      LinearMap.id + f.smulRight (s.t237Root i) from LinearMap.congr_fun this x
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
    simp [-t237Basis_apply, Finsupp.single_apply]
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

variable {s} {g : s.lattice ≃ₗ[ℤ] s.lattice}

private theorem apply_isometry (hg : g ∈ (B.restrict s.lattice).isometryGroup)
    (x y : s.lattice) : B (g x) (g y) = B x y :=
  mem_isometryGroup_iff.mp hg x y

private theorem apply_symm_latticeDelta (hg : g ∈ (B.restrict s.lattice).isometryGroup) :
    B (g.symm s.latticeDelta) s.δ = B (g s.latticeDelta) s.δ := by
  calc
    _ = B (g s.latticeDelta) (g (g.symm s.latticeDelta)) := by
      rw [apply_isometry hg]
      simpa using s.isSymm_restrict_lattice.eq (g.symm s.latticeDelta) s.latticeDelta
    _ = _ := by simp

/-- Testing an isometry on `δ` suffices to check preservation of the positive half
of the cone, including the nonzero isotropic vectors on the boundary. -/
theorem apply_δ_pos_of_isometry (hg : g ∈ (B.restrict s.lattice).isometryGroup)
    (hp : 0 < B (g s.latticeDelta) s.δ) {x : s.lattice} (hx : 0 ≤ B x x)
    (hd : 0 < B x s.δ) : 0 < B (g x) s.δ := by
  have hneg (y : s.lattice) (hy : (B.restrict s.lattice) y s.latticeDelta = 0) :
      (B.restrict s.lattice) y y ≤ 0 :=
    s.apply_self_nonpos_of_apply_δ_eq_zero y.property (by simpa using hy)
  have hdd : 0 < (B.restrict s.lattice) s.latticeDelta s.latticeDelta := by simp
  have hy : 0 ≤ B (g.symm s.latticeDelta) (g.symm s.latticeDelta) := by
    rw [← apply_isometry hg]
    simp
  have h := apply_nonneg_of_apply_self_nonneg s.isSymm_restrict_lattice hdd hneg
    (x := x) (y := g.symm s.latticeDelta) hx hy (by simpa using hd.le) (by
      simp [apply_symm_latticeDelta hg, hp.le])
  have hle : 0 ≤ B (g x) s.δ := by
    rw [← s.coe_latticeDelta, ← g.apply_symm_apply s.latticeDelta, apply_isometry hg]
    exact h
  refine lt_of_le_of_ne hle fun he ↦ ?_
  have hz := s.eq_zero_of_apply_δ_eq_zero (g x).property he.symm
    (le_antisymm (s.apply_self_nonpos_of_apply_δ_eq_zero (g x).property he.symm)
      (by rwa [apply_isometry hg]))
  have hx0 := g.map_eq_zero_iff.mp (Subtype.ext hz)
  simp [hx0] at hd

variable (s)

/-- The integral orthogonal group preserving the positive cone component of `δ`. -/
def positiveIsometryGroup : Subgroup (s.lattice ≃ₗ[ℤ] s.lattice) where
  carrier := {g | g ∈ (B.restrict s.lattice).isometryGroup ∧ 0 < B (g s.latticeDelta) s.δ}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    rintro g f ⟨hg, hp⟩ ⟨hf, hq⟩
    exact ⟨mul_mem hg hf, apply_δ_pos_of_isometry (x := f s.latticeDelta) hg hp
      (by simp [apply_isometry hf]) hq⟩
  inv_mem' := by
    rintro g ⟨hg, hp⟩
    exact ⟨inv_mem hg, (apply_symm_latticeDelta hg).symm ▸ hp⟩

/-- Membership is tested on the form and the height of the image of `δ`. -/
theorem mem_positiveIsometryGroup_iff {g : s.lattice ≃ₗ[ℤ] s.lattice} :
    g ∈ s.positiveIsometryGroup ↔
      g ∈ (B.restrict s.lattice).isometryGroup ∧ 0 < B (g s.latticeDelta) s.δ := Iff.rfl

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

variable {s}

/-- The stabilizer of `δ` permutes the ten isotropic vectors. -/
theorem exists_perm_of_apply_latticeDelta_eq (hg : g ∈ (B.restrict s.lattice).isometryGroup)
    (hd : g s.latticeDelta = s.latticeDelta) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i, g (s.latticeF i) = s.latticeF (σ i) := by
  have h (i : Fin 10) : ∃ j, g (s.latticeF i) = s.latticeF j := by
    have h3 : B (g (s.latticeF i)) s.δ = 3 := by
      simpa [hd] using apply_isometry hg (s.latticeF i) s.latticeDelta
    obtain ⟨j, hj⟩ := (s.mem_range_f_iff (g (s.latticeF i)).property).mpr
      ⟨by simp [apply_isometry hg], h3⟩
    exact ⟨j, Subtype.ext (by simp [hj])⟩
  choose σ hσ using h
  have hinj : Function.Injective σ := by
    intro i j hij
    apply s.latticeF_injective
    exact g.injective (by rw [hσ, hσ, hij])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), hσ⟩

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

/-- The chamber inequalities in intersection coordinates. The chain orders the ten
numbers and the extra wall bounds the sum of the largest three. -/
theorem forall_apply_t237Root_nonneg_iff (x : s.lattice) :
    (∀ i, 0 ≤ B x (s.t237Root i)) ↔
      Antitone (fun i ↦ B x (s.f i)) ∧
        B x (s.f 0) + B x (s.f 1) + B x (s.f 2) ≤ B x s.δ := by
  rw [Fin.forall_fin_succ, Fin.antitone_iff_succ_le, and_comm]
  simp

/-- The chain subgroup can order the intersection numbers without changing height. -/
private theorem exists_antitone_t237Action (x : s.lattice) :
    ∃ w, B (s.t237Action w x) s.δ = B x s.δ ∧
      Antitone (fun i ↦ B (s.t237Action w x) (s.f i)) := by
  let d := fun i ↦ B x (s.f i)
  obtain ⟨w, hw, hf⟩ := s.exists_t237Action_perm (Tuple.sortDesc d)
  have he (y : s.lattice) : B (s.t237Action w⁻¹ x) y = B x (s.t237Action w y) := by
    rw [← s.apply_t237Action_t237Action w (s.t237Action w⁻¹ x) y]
    simp
  refine ⟨w⁻¹, by simpa [hw] using he s.latticeDelta, ?_⟩
  have hfun : (fun i ↦ B (s.t237Action w⁻¹ x) (s.f i)) = d ∘ Tuple.sortDesc d := by
    funext i
    simpa [hf, d] using he (s.latticeF i)
  rw [hfun]
  exact Tuple.antitone_sortDesc d

/-- Every vector of nonnegative square and positive height has a representative in
the closed T237 chamber. -/
theorem exists_t237Action_forall_apply_nonneg (x : s.lattice) (hx : 0 ≤ B x x)
    (hd : 0 < B x s.δ) : ∃ w, ∀ i, 0 ≤ B (s.t237Action w x) (s.t237Root i) := by
  induction hn : (B x s.δ).toNat using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  obtain ⟨v, hv, hsort⟩ := s.exists_antitone_t237Action x
  by_cases h : 0 ≤ B (s.t237Action v x) (s.t237Root 0)
  · exact ⟨v, (s.forall_apply_t237Root_nonneg_iff _).mpr ⟨hsort, by simpa [sub_nonneg] using h⟩⟩
  -- The extra root has height one, so reflection changes height by the negative pairing.
  let u := t237Diagram.simple 0 * v
  have hu : B (s.t237Action u x) s.δ < B x s.δ := by
    have hr : B (s.t237Root 0) s.δ = 1 := by norm_num
    simp only [u, map_mul, mul_apply_eq_comp, t237Action_simple_apply,
      Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hr, hv]
    omega
  obtain ⟨hi, hp⟩ := (s.mem_positiveIsometryGroup_iff).mp (s.t237Action_mem_positiveIsometryGroup u)
  have hpos := apply_δ_pos_of_isometry (x := x) hi hp hx hd
  obtain ⟨w, hw⟩ := ih (B (s.t237Action u x) s.δ).toNat (by omega)
    (s.t237Action u x) (by simpa using hx) hpos rfl
  exact ⟨w * u, by simpa using hw⟩

variable {s}

/-- A positive isometry sends `δ` to a vector meeting every member of the sequence
at least three times. -/
theorem three_le_apply_latticeDelta_f (hg : g ∈ s.positiveIsometryGroup) (i : Fin 10) :
    3 ≤ B (g s.latticeDelta) (s.f i) := by
  obtain ⟨hi, hp⟩ := s.mem_positiveIsometryGroup_iff.mp (inv_mem hg)
  have h0 : B (g⁻¹ (s.latticeF i)) (g⁻¹ (s.latticeF i)) = 0 := by
    rw [apply_isometry hi]
    simp
  have hpos := apply_δ_pos_of_isometry (x := s.latticeF i) hi hp (by simp) (by simp)
  have h := s.three_le_apply_δ (g⁻¹ (s.latticeF i)).property h0 hpos
  have he : B (g s.latticeDelta) (s.f i) = B (g⁻¹ (s.latticeF i)) s.δ := by
    simpa using (apply_isometry hi (g s.latticeDelta) (s.latticeF i)).symm.trans
      (s.isSymm_restrict_lattice.eq _ _)
  rwa [he]

/-- The only member of the positive orthogonal orbit of `δ` in the chamber is `δ`.
Subtracting three from the ten intersection numbers gives the multiplicities in
Noether's inequality, with degree equal to height minus nine. -/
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
    rw [apply_isometry (s.mem_positiveIsometryGroup_iff.mp hg).1]
    simp
  have hsq : ∑ i, m i ^ 2 = d ^ 2 - 1 := by
    rw [s.apply_eq_mul_sub_sum x.property] at hxx
    simp only [m, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_apply_f, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
    norm_num [sq]
    linarith
  have hd : d ≤ 1 := by
    by_contra! hgt
    have hn : d < m 0 + m 1 + m 2 := IntegralLattice.noether_inequality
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
  obtain ⟨w, hw⟩ := s.exists_t237Action_forall_apply_nonneg (g s.latticeDelta)
    (by rw [apply_isometry hi]; simp) hp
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
