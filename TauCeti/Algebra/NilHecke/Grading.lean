/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# The integer grading of the nilHecke algebra

The presented nilHecke algebra is graded with dots in degree `2` and crossings in degree `-2`.
The piece `gradedPiece R n k` is the span of generator words of total degree `k`. The defining
relations hold in the external direct sum of these pieces, so the presentation supplies an
inverse to the map summing the pieces. Thus every element has a unique finite homogeneous
decomposition, without any assumption on the coefficient ring beyond commutativity.

This grading is used for the graded polynomial action and the shifts of divided-power
projectives. `liftGraded` constructs graded representations from homogeneous dots and crossings.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke grading.
* The word-span and direct-sum construction follows
  `TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading`, using the shared
  `TauCeti.GradedAlgebra.wordSpan` machinery. That construction originates in
  `Mei/Algebra/Lie/UniversalEnveloping/Grading.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `68536122a97fed8e87bc6870b9427151971b9ab2` (Apache 2.0).
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.NilHeckeAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The degree of a presentation generator: `2` for a dot and `-2` for a crossing. -/
def generatorDegree : Fin n ⊕ Fin (n - 1) → ℤ := Sum.elim (fun _ ↦ 2) (fun _ ↦ -2)

@[simp]
theorem generatorDegree_inl (i : Fin n) : generatorDegree n (.inl i) = 2 := (rfl)

@[simp]
theorem generatorDegree_inr (r : Fin (n - 1)) : generatorDegree n (.inr r) = -2 := (rfl)

/-- The span of dot-crossing words of the prescribed total degree. -/
def gradedPiece (k : ℤ) : Submodule R (NilHeckeAlgebra R n) :=
  TauCeti.GradedAlgebra.wordSpan R (Sum.elim x d) (generatorDegree n) k

/-- The word-span characterization of the homogeneous pieces. -/
theorem gradedPiece_def (k : ℤ) :
    gradedPiece R n k = TauCeti.GradedAlgebra.wordSpan R (Sum.elim x d)
      (generatorDegree n) k := (rfl)

/-- Multiplication adds word degrees, and the unit has degree zero. -/
instance : SetLike.GradedMonoid (gradedPiece R n) :=
  inferInstanceAs (SetLike.GradedMonoid
    (TauCeti.GradedAlgebra.wordSpan R (Sum.elim x d) (generatorDegree n)))

variable {R n}

/-- Every dot is homogeneous of degree `2`. -/
theorem x_mem_gradedPiece (i : Fin n) : x (R := R) i ∈ gradedPiece R n 2 :=
  TauCeti.GradedAlgebra.mem_wordSpan_self (Sum.elim x d) (generatorDegree n) (.inl i)

/-- Every crossing is homogeneous of degree `-2`. -/
theorem d_mem_gradedPiece (r : Fin (n - 1)) : d (R := R) r ∈ gradedPiece R n (-2) :=
  TauCeti.GradedAlgebra.mem_wordSpan_self (Sum.elim x d) (generatorDegree n) (.inr r)

private def gradedX (i : Fin n) : ⨁ k, gradedPiece R n k :=
  DirectSum.of (fun k ↦ gradedPiece R n k) 2 ⟨x i, x_mem_gradedPiece i⟩

private def gradedD (r : Fin (n - 1)) : ⨁ k, gradedPiece R n k :=
  DirectSum.of (fun k ↦ gradedPiece R n k) (-2) ⟨d r, d_mem_gradedPiece r⟩

private theorem gradedRelations :
    Relations (gradedX (R := R) (n := n)) gradedD where
  dots i j := by
    simp only [commute_iff_eq, gradedX, DirectSum.of_mul_of]
    congr 1
    exact Subtype.ext (commute_x i j).eq
  square r := by
    simp only [gradedD, DirectSum.of_mul_of]
    rw [← map_zero (DirectSum.of (fun k ↦ gradedPiece R n k) ((-2 : ℤ) + -2))]
    congr 1
    exact Subtype.ext (d_mul_self r)
  distant h := by
    simp only [commute_iff_eq, gradedD, DirectSum.of_mul_of]
    congr 1
    exact Subtype.ext (commute_d (.inl h)).eq
  braid h := by
    simp only [gradedD, DirectSum.of_mul_of]
    congr 1
    exact Subtype.ext (d_braid (.inl h))
  commute_d_x r i h₀ h₁ := by
    simp only [commute_iff_eq, gradedD, gradedX, DirectSum.of_mul_of]
    congr 1
    exact Subtype.ext (commute_d_x r i h₀ h₁).eq
  x_mul_d r := by
    simp only [gradedX, gradedD, DirectSum.of_mul_of]
    rw [← DirectSum.of_zero_one (A := fun k ↦ gradedPiece R n k)]
    simp only [Int.reduceAdd, Int.reduceNeg]
    rw [← map_add (DirectSum.of (fun k ↦ gradedPiece R n k) 0)]
    congr 1
    exact Subtype.ext (x_mul_d r)
  d_mul_x r := by
    simp only [gradedX, gradedD, DirectSum.of_mul_of]
    rw [← DirectSum.of_zero_one (A := fun k ↦ gradedPiece R n k)]
    simp only [Int.reduceAdd, Int.reduceNeg]
    rw [← map_add (DirectSum.of (fun k ↦ gradedPiece R n k) 0)]
    congr 1
    exact Subtype.ext (d_mul_x r)

private def decomposeAlgHom : NilHeckeAlgebra R n →ₐ[R] ⨁ k, gradedPiece R n k :=
  lift gradedX gradedD gradedRelations

private theorem coe_comp_decomposeAlgHom :
    (DirectSum.coeAlgHom (gradedPiece R n)).comp decomposeAlgHom =
      AlgHom.id R (NilHeckeAlgebra R n) := by
  apply hom_ext <;> intro i <;> simp [decomposeAlgHom, gradedX, gradedD]

/-- The homogeneous pieces give unique finite decompositions of nilHecke elements. -/
theorem isInternal_gradedPiece : DirectSum.IsInternal (gradedPiece R n) := by
  have hf (s : Fin n ⊕ Fin (n - 1)) :
      decomposeAlgHom (Sum.elim (x (R := R)) d s) ∈
        DirectSum.summand R (fun k ↦ gradedPiece R n k) (generatorDegree n s) := by
    cases s with
    | inl i =>
      simpa [decomposeAlgHom, gradedX, generatorDegree] using
        (DirectSum.of_mem_summand (R := R) (M := fun k ↦ gradedPiece R n k) 2
          ⟨x i, x_mem_gradedPiece i⟩)
    | inr r =>
      simpa [decomposeAlgHom, gradedD, generatorDegree] using
        (DirectSum.of_mem_summand (R := R) (M := fun k ↦ gradedPiece R n k) (-2)
          ⟨d r, d_mem_gradedPiece r⟩)
  let := _root_.GradedAlgebra.ofAlgHom (gradedPiece R n) decomposeAlgHom
    coe_comp_decomposeAlgHom fun k a ↦
      TauCeti.GradedAlgebra.algHom_apply_of_mem_wordSpan decomposeAlgHom
        (AlgHom.congr_fun coe_comp_decomposeAlgHom) hf a.property
  exact DirectSum.Decomposition.isInternal _

/-- The word spans form a genuine integer grading of the presented nilHecke algebra. -/
instance instGradedAlgebra : GradedAlgebra (gradedPiece R n) :=
  isInternal_gradedPiece.gradedAlgebra

/-- The homogeneous decomposition of a dot has only its degree-`2` summand. -/
@[simp]
theorem decompose_x (i : Fin n) :
    DirectSum.decompose (gradedPiece R n) (x i) =
      DirectSum.of (fun k ↦ gradedPiece R n k) 2 ⟨x i, x_mem_gradedPiece i⟩ :=
  DirectSum.decompose_of_mem _ (x_mem_gradedPiece i)

/-- The homogeneous decomposition of a crossing has only its degree-`-2` summand. -/
@[simp]
theorem decompose_d (r : Fin (n - 1)) :
    DirectSum.decompose (gradedPiece R n) (d r) =
      DirectSum.of (fun k ↦ gradedPiece R n k) (-2) ⟨d r, d_mem_gradedPiece r⟩ :=
  DirectSum.decompose_of_mem _ (d_mem_gradedPiece r)

section Lift

variable {A : Type*} [Semiring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    (X : Fin n → A) (D : Fin (n - 1) → A) (h : Relations X D)
    (hX : ∀ i, X i ∈ 𝒜 2) (hD : ∀ r, D r ∈ 𝒜 (-2))

/-- The representation determined by homogeneous dots and crossings is a graded algebra map. -/
def liftGraded : gradedPiece R n →ₐᵍ[R] 𝒜 :=
  GradedAlgHom.ofAdjoinRangeEqTop (e := Sum.elim x d) (deg := generatorDegree n) (lift X D h)
    (by simpa only [Set.Sum.elim_range] using adjoin_range_x_union_range_d (R := R) (n := n))
    (fun s ↦ by cases s with
      | inl i => exact x_mem_gradedPiece i
      | inr r => exact d_mem_gradedPiece r)
    (fun s ↦ by cases s with
      | inl i => simpa [generatorDegree] using hX i
      | inr r => simpa [generatorDegree] using hD r)

/-- Forgetting degrees recovers the universal nilHecke representation. -/
@[simp]
theorem liftGraded_toAlgHom :
    (liftGraded X D h hX hD).toAlgHom = lift X D h := by
  apply DFunLike.coe_injective
  simp only [GradedAlgHom.coe_toAlgHom, liftGraded, GradedAlgHom.coe_ofAdjoinRangeEqTop]

/-- The graded representation sends each dot to the prescribed homogeneous element. -/
@[simp]
theorem liftGraded_x (i : Fin n) : liftGraded X D h hX hD (x i) = X i := by
  rw [← GradedAlgHom.coe_toAlgHom, liftGraded_toAlgHom]
  exact lift_x h i

/-- The graded representation sends each crossing to the prescribed homogeneous element. -/
@[simp]
theorem liftGraded_d (r : Fin (n - 1)) : liftGraded X D h hX hD (d r) = D r := by
  rw [← GradedAlgHom.coe_toAlgHom, liftGraded_toAlgHom]
  exact lift_d h r

end Lift

end TauCeti.NilHeckeAlgebra
