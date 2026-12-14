/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Arnold charts for Lagrangians

Given a symplectic basis with pairs `(e i, f i)`, the coordinate Lagrangians are the spans
of families choosing one vector from each pair. Every Lagrangian is transverse to one of
them. The selection argument also works for a smaller isotropic subspace and an arbitrary
family of pairs with a diagonal cross-pairing, over a commutative ring without zero divisors.

## Main results

* `LinearMap.BilinForm.exists_linearIndependent_mkQ_piecewise` gives independent choices
  modulo an isotropic subspace.
* `LinearMap.BilinForm.span_piecewise_eq_orthogonal_of_toMatrix_eq_J` shows that each
  coordinate choice spans a Lagrangian.
* `LinearMap.BilinForm.exists_isCompl_span_piecewise_of_toMatrix_eq_J` provides a coordinate
  complement to a given Lagrangian.
-/

public section

namespace LinearMap.BilinForm

open Module Submodule

variable {ι : Type*}

open Classical in
/-- One can pick one vector from each pair so that the images are independent modulo an
isotropic subspace. Only the first family needs to be isotropic, and the diagonal pairings
can be arbitrary nonzero scalars. -/
theorem exists_linearIndependent_mkQ_piecewise {K V : Type*} [CommRing K] [NoZeroDivisors K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {W : Submodule K V}
    {e f : ι → V} (hW : W ≤ B.orthogonal W)
    (he : ∀ i j, B (e i) (e j) = 0) (hef : ∀ i j, i ≠ j → B (e i) (f j) = 0)
    (hpair : ∀ i, B (e i) (f i) ≠ 0) :
    ∃ I : Set ι, LinearIndependent K (W.mkQ ∘ I.piecewise e f) := by
  -- Pick a maximal independent subfamily among the images of the first family.
  obtain ⟨I, hli, hspan⟩ := exists_maximal_linearIndepOn K (W.mkQ ∘ e)
  refine ⟨I, linearIndependent_iff'.mpr ?_⟩
  intro s g h
  let v := I.piecewise e f
  let x := ∑ j ∈ s, g j • v j
  have hx : x ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply]
    simpa only [x, v, map_sum, map_smul, Function.comp_apply] using h
  have hoff (i j) (hij : i ≠ j) : B (e i) (v j) = 0 := by
    by_cases hj : j ∈ I <;> simp [v, hj, he, hef i j hij]
  -- Pairing against x descends to the quotient. It vanishes on the selected e's,
  -- hence on the entire first family.
  let φ := W.liftQ (B.flip x) (fun y hy ↦ hW hx y hy)
  have hker : span K ((W.mkQ ∘ e) '' I) ≤ LinearMap.ker φ := by
    rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    change B (e i) x = 0
    dsimp only [x]
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst j
      simp [v, hi, he]
    · simp [hoff i j hij]
  have hg (i) (hi : i ∈ s) (hi' : i ∉ I) : g i = 0 := by
    obtain ⟨a, ha, ha'⟩ := hspan i hi'
    have hz : B (e i) x = 0 := by
      have haz := LinearMap.mem_ker.mp (hker ha')
      rw [map_smul, smul_eq_mul] at haz
      exact (mul_eq_zero.mp haz).resolve_left ha
    dsimp only [x] at hz
    rw [map_sum, Finset.sum_eq_single_of_mem i hi] at hz
    · simpa [v, hi', hpair] using hz
    · exact fun j _ hj ↦ by simp [hoff i j (Ne.symm hj)]
  intro i hi
  by_cases hi' : i ∈ I
  · apply linearIndepOn_iff'.mp hli (s.filter (· ∈ I)) g
      (fun j hj ↦ (Finset.mem_filter.mp hj).2) _ i (Finset.mem_filter.mpr ⟨hi, hi'⟩)
    rw [← h, ← Finset.sum_subset (Finset.filter_subset (· ∈ I) s)]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    · exact fun j hj hj' ↦ by simp [hg j hj (by simpa [hj] using hj')]
  · exact hg i hi hi'

/-- The two halves of a symplectic basis satisfy the pairing conditions for coordinate
selection over every residue field. -/
theorem coordinate_pairings_of_toMatrix_eq_J {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] {b : Basis (ι ⊕ ι) R M}
    {ω : LinearMap.BilinForm R M} (hb : ω.toMatrix b = Matrix.J ι R) :
    (∀ i j, ω (b (.inl i)) (b (.inl j)) = 0) ∧
    (∀ i j, i ≠ j → ω (b (.inl i)) (b (.inr j)) = 0) ∧
    ∀ i, IsUnit (ω (b (.inl i)) (b (.inr i))) := by
  simp [← toMatrix_apply, hb, Matrix.J, Matrix.one_apply]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {W : Submodule K V} {e f : ι → V}

open Classical in
/-- If the codimension is the number of pairs, the selected vectors span a complement of
the isotropic subspace. Only the quotient needs to be finite-dimensional. -/
theorem exists_isCompl_span_piecewise [Fintype ι] [FiniteDimensional K (V ⧸ W)]
    (hW : W ≤ B.orthogonal W) (hcodim : finrank K (V ⧸ W) = Fintype.card ι)
    (he : ∀ i j, B (e i) (e j) = 0) (hef : ∀ i j, i ≠ j → B (e i) (f j) = 0)
    (hpair : ∀ i, B (e i) (f i) ≠ 0) :
    ∃ I : Set ι, IsCompl W (span K (Set.range (I.piecewise e f))) := by
  obtain ⟨I, hI⟩ := exists_linearIndependent_mkQ_piecewise hW he hef hpair
  refine ⟨I, ?_, codisjoint_iff.mpr ?_⟩
  · simpa only [ker_mkQ] using (Submodule.range_ker_disjoint hI).symm
  · rw [← map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
    exact hI.span_eq_top_of_card_eq_finrank' hcodim.symm

open Classical in
/-- Each coordinate submodule obtained by selecting one vector from each symplectic pair
is self-orthogonal, even over a commutative ring. -/
theorem span_piecewise_eq_orthogonal_of_toMatrix_eq_J
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    {B : LinearMap.BilinForm R M} {b : Basis (ι ⊕ ι) R M}
    (hb : B.toMatrix b = Matrix.J ι R) (I : Set ι) :
    let L := span R (Set.range (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr)))
    L = B.orthogonal L := by
  have hB (x y) : B (b x) (b y) = Matrix.J ι R x y := by rw [← hb, toMatrix_apply]
  refine le_antisymm ?_ ?_
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, orthogonal, Submodule.mem_orthogonalBilin_span]
    rintro _ ⟨j, rfl⟩
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [hi, hj, hB, Matrix.J, Matrix.one_apply] <;> grind
  · -- The coefficient of each unselected vector is, up to sign, a pairing with its partner.
    intro x hx
    have hz (i) := mem_orthogonal_iff.mp hx _ (subset_span (Set.mem_range_self i))
    rw [← b.sum_repr x]
    refine sum_mem fun j _ ↦ ?_
    cases j with
    | inl i =>
      by_cases hi : i ∈ I
      · exact smul_mem _ _ (subset_span ⟨i, by simp [hi]⟩)
      have h : B (b (.inr i)) = b.coord (.inl i) := by
        apply b.ext
        rintro (j | j) <;> simp [hB, Matrix.J, Matrix.one_apply, Finsupp.single_apply, eq_comm]
      have hzero : b.repr x (.inl i) = 0 := by simpa [hi, h] using hz i
      simp [hzero]
    | inr i =>
      by_cases hi : i ∈ I
      · have h : B (b (.inl i)) = -b.coord (.inr i) := by
          apply b.ext
          rintro (j | j) <;> simp [hB, Matrix.J, Matrix.one_apply, Finsupp.single_apply, eq_comm]
        have hzero : b.repr x (.inr i) = 0 := by simpa [hi, h] using hz i
        simp [hzero]
      exact smul_mem _ _ (subset_span ⟨i, by simp [hi]⟩)

variable [Fintype ι] [DecidableEq ι] {b : Basis (ι ⊕ ι) K V}

open Classical in
/-- **Arnold chart cover.** Every Lagrangian admits a coordinate Lagrangian complement in
any given symplectic basis. This holds over arbitrary fields, including characteristic two. -/
theorem exists_isCompl_span_piecewise_of_toMatrix_eq_J
    (hb : B.toMatrix b = Matrix.J ι K) (hW : W = B.orthogonal W) :
    ∃ I : Set ι, IsCompl W (span K (Set.range (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr)))) := by
  let := b.finiteDimensional_of_finite
  obtain ⟨he, hef, hpair⟩ := coordinate_pairings_of_toMatrix_eq_J hb
  refine exists_isCompl_span_piecewise hW.le ?_ he hef (fun i ↦ (hpair i).ne_zero)
  have hdim := (eq_orthogonal_iff_two_mul_finrank_eq
    (nondegenerate_of_toMatrix_eq_J hb) hW.le).mp hW
  have hsum := W.finrank_quotient_add_finrank
  rw [finrank_eq_card_basis b, Fintype.card_sum] at hdim hsum
  omega

end LinearMap.BilinForm
