/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.HighestRoot
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Deletion
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced

/-!
# The marked extension of a simply-laced Dynkin diagram by its highest root

Let `s` be a valid simply-laced Dynkin type, with Cartan matrix `B` and root system the norm-two
shell `Φ` of `B` in simple-root coordinates. A root `θ ∈ Φ` with `B *ᵥ θ ≥ 0` is the highest root
of `s` (`Matrix.PosDef.isGreatest_normTwoShell_of_nonneg_mulVec`, which applies since `B` is
positive definite with connected diagram). For a valid affine diagram `t`, the marks at the nodes
other than the affine node, read in the Bourbaki numbering `TauCeti.AffineDynkinType.bourbakiNode`,
form such a root of `t.finiteType`, because the marks are a null vector of the generalized Cartan
matrix normalized to `1` at the affine node. So they are the coefficients of the highest root, and
the column of the affine node is minus the pairing of the highest root with the simple roots.

The main theorem recognizes an affine Cartan matrix together with its affine node and its marks.
Let `C` be a symmetric integer matrix with a null vector `δ`, normalized by `δ i₀ = 1` at an index
`i₀` with `C i₀ i₀ = 2` and nonpositive column `C i i₀` there, and suppose that deleting `i₀` leaves
the Cartan matrix of `s` after a relabelling `e₀`. The restriction of `δ` to the other indices is
then a dominant root of `s`, hence its highest root, hence the vector of marks of the affine
diagram `t` of the same name, and the column of `C` at `i₀` is the column of `t` at its affine node.
Extending `e₀` along the Bourbaki numbering by `i₀ ↦ t.affineNode` therefore identifies `C` with
the generalized Cartan matrix of `t`, `i₀` with its affine node and `δ` with its marks.

The point is the placement of `i₀`. The classification of symmetric matrices with a positive
primitive null vector, `Matrix.exists_affineDynkinType_of_mulVec_eq_zero`, identifies `C` with an
affine Cartan matrix and `δ` with its marks, but it sends `i₀` only to some node of mark `1`, which
need not be the affine node: the affine `D₄` has four nodes of mark `1`. Here `i₀` is matched with
the affine node itself, as the McKay correspondence requires of the trivial representation.

## Main results

* `TauCeti.DynkinType.isGreatest_normTwoShell_of_nonneg_mulVec`: a dominant root of a valid
  simply-laced Dynkin type is its highest root.
* `TauCeti.AffineDynkinType.isGreatest_normTwoShell_marks_comp_bourbakiNode`: the marks at the
  finite nodes are the coefficients of the highest root of the finite type, and
  `TauCeti.AffineDynkinType.cartanMatrix_finiteType_mulVec_marks_comp_bourbakiNode`: its pairings
  with the simple roots are minus the column of the affine node.
* `Matrix.IsSymm.exists_affineDynkinType_of_submatrix_eq_cartanMatrix`: **the marked extension**,
  recognizing an affine Cartan matrix with its affine node and marks from the deleted matrix.

## References

* V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Chapter 4, Table Aff 1, and §6.1.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter VI, §1.8 and §4.3.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1.
-/

public section

open Matrix

namespace TauCeti

/-- **A dominant root of a simply-laced Dynkin type is its highest root**: for a valid simply-laced
Dynkin type, a vector of the norm-two shell of its Cartan matrix pairing nonnegatively with every
simple root is the greatest element of the shell. -/
theorem DynkinType.isGreatest_normTwoShell_of_nonneg_mulVec {s : DynkinType} (hs : s.Valid)
    (hsl : s.IsSimplyLaced) {θ : Fin s.rank → ℤ} (hθ : θ ∈ s.cartanMatrix.normTwoShell)
    (hdom : 0 ≤ s.cartanMatrix *ᵥ θ) : IsGreatest s.cartanMatrix.normTwoShell θ :=
  PosDef.isGreatest_normTwoShell_of_nonneg_mulVec
    (posDef_map_intCast_iff.mp hsl.posDef_map_intCast_cartanMatrix) s.cartanMatrix_apply_same
    (fun _ _ h ↦ s.cartanMatrix_apply_le_zero_of_ne h)
    (connected_diagramGraph_cartanMatrix hs).preconnected hθ hdom

namespace AffineDynkinType

variable {t : AffineDynkinType}

/-- **The marks at the finite nodes pair with the simple roots to minus the affine column**: the
Cartan matrix of the finite type sends the marks, read in the Bourbaki numbering, to minus the
column of the generalized Cartan matrix at the affine node. -/
theorem cartanMatrix_finiteType_mulVec_marks_comp_bourbakiNode (ht : t.Valid) :
    t.finiteType.cartanMatrix *ᵥ (t.marks ∘ t.bourbakiNode) =
      fun i ↦ -t.cartanMatrix (t.bourbakiNode i) t.affineNode := by
  rw [← cartanMatrix_submatrix_bourbakiNode ht]
  exact submatrix_mulVec_comp_of_mulVec_eq_zero (cartanMatrix_mulVec_marks_eq_zero ht)
    t.marks_affineNode (bourbakiNode_injective ht) (range_bourbakiNode ht)

/-- **The marks at the finite nodes are the coefficients of the highest root**: read in the
Bourbaki numbering, the marks of a valid affine diagram at the nodes other than the affine node are
the greatest element of the norm-two shell of the Cartan matrix of the finite type. -/
theorem isGreatest_normTwoShell_marks_comp_bourbakiNode (ht : t.Valid) :
    IsGreatest t.finiteType.cartanMatrix.normTwoShell (t.marks ∘ t.bourbakiNode) := by
  refine DynkinType.isGreatest_normTwoShell_of_nonneg_mulVec ht.finiteType
    t.isSimplyLaced_finiteType ?_ ?_
  · rw [← cartanMatrix_submatrix_bourbakiNode ht]
    exact t.isSymm_cartanMatrix.comp_mem_normTwoShell_submatrix
      (cartanMatrix_mulVec_marks_eq_zero ht) t.marks_affineNode (t.cartanMatrix_apply_same _)
      (bourbakiNode_injective ht) (range_bourbakiNode ht)
  · rw [cartanMatrix_finiteType_mulVec_marks_comp_bourbakiNode ht]
    exact fun i ↦ neg_nonneg.mpr (t.cartanMatrix_apply_le_zero_of_ne
      (bourbakiNode_ne_affineNode ht i))

end AffineDynkinType

end TauCeti

namespace Matrix.IsSymm

open TauCeti TauCeti.AffineDynkinType

/-- Extending a relabelling of the indices other than `i₀` by the nodes of the finite type along
the Bourbaki numbering, and sending `i₀` to the affine node, relabels all indices by the nodes of
the affine diagram. -/
private theorem exists_equiv_apply_eq_bourbakiNode {ι : Type*} {i₀ : ι} {t : AffineDynkinType}
    (ht : t.Valid) (e₀ : {i // i ≠ i₀} ≃ Fin t.finiteType.rank) :
    ∃ e : ι ≃ Fin t.nodes, e i₀ = t.affineNode ∧ ∀ a : {i // i ≠ i₀},
      e a = t.bourbakiNode (e₀ a) := by
  classical
  let f : ι → Fin t.nodes := fun i ↦
    if h : i = i₀ then t.affineNode else t.bourbakiNode (e₀ ⟨i, h⟩)
  have hf₀ : f i₀ = t.affineNode := by simp [f]
  have hf (a : {i // i ≠ i₀}) : f a = t.bourbakiNode (e₀ a) := by simp [f, a.property]
  refine ⟨Equiv.ofBijective f ⟨fun i j hij ↦ ?_, fun y ↦ ?_⟩, hf₀, hf⟩
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact hi.trans hj.symm
    · rw [hi, hf₀, hf ⟨j, hj⟩] at hij
      exact absurd hij.symm (bourbakiNode_ne_affineNode ht _)
    · rw [hj, hf₀, hf ⟨i, hi⟩] at hij
      exact absurd hij (bourbakiNode_ne_affineNode ht _)
    · rw [hf ⟨i, hi⟩, hf ⟨j, hj⟩] at hij
      exact congrArg Subtype.val (e₀.injective (bourbakiNode_injective ht hij))
  · by_cases hy : y = t.affineNode
    · exact ⟨i₀, hf₀.trans hy.symm⟩
    · obtain ⟨k, rfl⟩ := exists_bourbakiNode_eq ht hy
      exact ⟨e₀.symm k, by rw [hf, Equiv.apply_symm_apply]⟩

/-- **The marked extension of a simply-laced Dynkin diagram.** Let `C` be a symmetric integer
matrix with a null vector `δ`, normalized by `δ i₀ = 1` at an index `i₀` with `C i₀ i₀ = 2` and
`C i i₀ ≤ 0` for `i ≠ i₀`, and suppose that the principal submatrix of `C` on the other indices is
the Cartan matrix of a valid simply-laced Dynkin type `s` after a relabelling `e₀`. Then `C` is the
generalized Cartan matrix of the valid affine diagram `t` extending `s`, after a relabelling `e`
sending `i₀` to the affine node, and `δ` is the vector of marks of `t`. -/
theorem exists_affineDynkinType_of_submatrix_eq_cartanMatrix {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℤ} (hC : C.IsSymm) {δ : ι → ℤ} (hδ : C *ᵥ δ = 0) {i₀ : ι}
    (hδ₀ : δ i₀ = 1) (hC₀ : C i₀ i₀ = 2) (hoff : ∀ i, i ≠ i₀ → C i i₀ ≤ 0) {s : DynkinType}
    (hs : s.Valid) (hsl : s.IsSimplyLaced) (e₀ : {i // i ≠ i₀} ≃ Fin s.rank)
    (he₀ : ∀ a b : {i // i ≠ i₀}, C a b = s.cartanMatrix (e₀ a) (e₀ b)) :
    ∃ t : AffineDynkinType, t.Valid ∧ t.finiteType = s ∧ ∃ e : ι ≃ Fin t.nodes,
      e i₀ = t.affineNode ∧ (∀ i j, C i j = t.cartanMatrix (e i) (e j)) ∧
      ∀ i, δ i = t.marks (e i) := by
  classical
  obtain ⟨t, ht, rfl⟩ := s.exists_affineDynkinType_finiteType_eq hs hsl
  have hrange : Set.range (Subtype.val : {i // i ≠ i₀} → ι) = {i₀}ᶜ := Subtype.range_coe_subtype
  have hsub : C.submatrix Subtype.val Subtype.val = t.finiteType.cartanMatrix.submatrix e₀ e₀ :=
    Matrix.ext he₀
  -- The values of `δ` away from `i₀`, in the Bourbaki numbering, form a dominant root.
  set x : Fin t.finiteType.rank → ℤ := (δ ∘ Subtype.val) ∘ e₀.symm with hx
  have hxΦ : x ∈ t.finiteType.cartanMatrix.normTwoShell := by
    have hre : (t.finiteType.cartanMatrix.submatrix e₀ e₀).reindex e₀ e₀ =
        t.finiteType.cartanMatrix := by
      ext i j
      simp [reindex_apply]
    have h := hC.comp_mem_normTwoShell_submatrix hδ hδ₀ hC₀ Subtype.val_injective hrange
    rwa [hsub, ← comp_equiv_symm_mem_normTwoShell_reindex_iff e₀, hre] at h
  have hBx : t.finiteType.cartanMatrix *ᵥ x = fun j ↦ -C (e₀.symm j) i₀ := by
    have h := submatrix_mulVec_comp_of_mulVec_eq_zero hδ hδ₀ Subtype.val_injective hrange
    rw [hsub, submatrix_mulVec_equiv] at h
    funext j
    simpa using congrFun h (e₀.symm j)
  have hdom : 0 ≤ t.finiteType.cartanMatrix *ᵥ x := by
    rw [hBx]
    exact fun j ↦ neg_nonneg.mpr (hoff _ (e₀.symm j).property)
  -- It is the highest root, so it is the vector of marks at the finite nodes.
  have hxμ : x = t.marks ∘ t.bourbakiNode :=
    (DynkinType.isGreatest_normTwoShell_of_nonneg_mulVec hs hsl hxΦ hdom).unique
      (isGreatest_normTwoShell_marks_comp_bourbakiNode ht)
  have hcol (a : {i // i ≠ i₀}) :
      C a i₀ = t.cartanMatrix (t.bourbakiNode (e₀ a)) t.affineNode := by
    have h := congrFun hBx (e₀ a)
    rw [hxμ, cartanMatrix_finiteType_mulVec_marks_comp_bourbakiNode ht] at h
    simpa using h.symm
  have hdeg (a : {i // i ≠ i₀}) : δ a = t.marks (t.bourbakiNode (e₀ a)) := by
    simpa [hx] using congrFun hxμ (e₀ a)
  obtain ⟨e, hf₀, hf⟩ := exists_equiv_apply_eq_bourbakiNode ht e₀
  refine ⟨t, ht, rfl, e, hf₀, fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · rw [hi, hj, hf₀, hC₀, cartanMatrix_apply_same]
    · rw [hi, hf₀, hf ⟨j, hj⟩, hC.apply, hcol ⟨j, hj⟩, t.isSymm_cartanMatrix.apply]
    · rw [hj, hf₀, hf ⟨i, hi⟩, hcol ⟨i, hi⟩]
    · rw [hf ⟨i, hi⟩, hf ⟨j, hj⟩, he₀ ⟨i, hi⟩ ⟨j, hj⟩, ← cartanMatrix_submatrix_bourbakiNode ht,
        submatrix_apply]
  · by_cases hi : i = i₀
    · rw [hi, hf₀, hδ₀, marks_affineNode]
    · rw [hf ⟨i, hi⟩, hdeg ⟨i, hi⟩]

end Matrix.IsSymm
