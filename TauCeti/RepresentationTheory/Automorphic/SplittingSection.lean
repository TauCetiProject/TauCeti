/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Splitting
public import TauCeti.RepresentationTheory.Automorphic.DeterminantSplitting

/-!
# Splitting Arthur families by complementary normal spaces

For the coroot bases of a chamber arrangement, each coroot has coordinates of one sign
in each basis. This lets us group the determinant formula by the spaces spanned by
subsets of simple coroots. The index set and the determinants are independent of the
generic translation. Only the choice of the two faces in each summand depends on it.

`TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_mul_eq_sum_splittingNormals`
gives this form of the product identity at every imaginary parameter. In the application
to weighted orbital integrals, the spaces index pairs of Levis and the selected faces
specify the parabolics for the two constant terms.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.6 and (17.14), pp. 100–101.
-/

public section

open MeasureTheory Module Submodule

namespace TauCeti.ArthurFamily.IsCorootFamily

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {V : Submodule ℝ E} [FiniteDimensional ℝ V]
  {ι : P → Type*} [Fintype P] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}

local notation "N" D:max => Submodule.dualCoannihilator (span ℝ D)

open scoped Classical in
/-- **Determinant splitting indexed by complementary normal spaces.** Take simple
translated chamber intersections, as supplied by
`TauCeti.exists_dual_forall_linearIndepOn_activeSet`. For disjoint open chambers and
coroots of one sign in every basis, projection selects the two faces supporting the
partial sums. The identity includes the value at zero and allows noncommuting factors. -/
theorem regularizedSum_mul_eq_sum_splittingNormals [NormedRing F] [NormedAlgebra ℂ F]
    {c d : P → StrongDual ℝ E → F} (hc : IsCorootFamily b τ c) (hd : IsCorootFamily b τ d)
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : ∀ W : Submodule ℝ V, Measure W)
    [∀ W, (ν W).IsAddHaarMeasure]
    (hsep : Pairwise fun p q ↦ Disjoint {y : Dual ℝ V | ∀ i, 0 < y (b p i)}
      {y : Dual ℝ V | ∀ j, 0 < y (b q j)})
    (hs : ∀ p q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)
    (δ : Dual ℝ V)
    (h : ∀ p q, ∀ y : Set.extremePoints ℝ (polyhedron
      (Dual.eval ℝ V ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q))),
      LinearIndepOn ℝ (Sum.elim (b p) (b q))
        (activeSet (Dual.eval ℝ V ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)) y)) :
    (hc.mul hd).regularizedSum μ = fun x ↦
      ∑ w : ↥(Basis.splittingNormals b),
        let z := Basis.splittingSection b δ w
        ((w.val.1.addHaarSplittingCoeff w.val.2 μ (ν w.val.1) (ν w.val.2) : ℝ) : ℂ) •
          (hc.faceSum z.1 (ν (N z.1)) x * hd.faceSum z.2 (ν (N z.2)) x) := by
  classical
  rw [hc.regularizedSum_mul_eq_sum_splittingFaces hd μ ν hsep δ h]
  funext x
  rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl)]
  refine Fintype.sum_of_injective (Basis.splittingNormalsOfFaces b δ)
    (Basis.injective_splittingNormalsOfFaces b δ hs h) _ _ ?_ ?_
  · intro w hw
    dsimp only
    -- If a selected set has no presentation, its partial sum is empty.
    by_cases hl : Nonempty (Basis.DualFaceFiber b (Basis.splittingSection b δ w).1)
    · have hr : IsEmpty (Basis.DualFaceFiber b (Basis.splittingSection b δ w).2) := by
        refine not_nonempty_iff.mp fun hr ↦ hw ?_
        obtain ⟨hz, he⟩ := Basis.splittingNormalsOfFaces_splittingSection b δ hs h w hl hr
        exact ⟨⟨_, hz⟩, he⟩
      rw [hd.faceSum_eq (Basis.splittingSection b δ w).2 _ x (fun u ↦ isEmptyElim u)]
      simp
    · have := not_nonempty_iff.mp hl
      rw [hc.faceSum_eq (Basis.splittingSection b δ w).1 _ x (fun u ↦ isEmptyElim u)]
      simp
  · intro z
    dsimp only
    rw [Basis.splittingSection_splittingNormalsOfFaces b δ hs h z,
      Basis.coe_splittingNormalsOfFaces]

end TauCeti.ArthurFamily.IsCorootFamily
