/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Dimension
import TauCeti.Analysis.CStarAlgebra.Category.Closure
import TauCeti.Analysis.CStarAlgebra.Category.Hom.Inner
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Rank
import TauCeti.CategoryTheory.Dagger.Isometry

/-!
# Finite-dimensional Hom spaces in C*-tensor categories

Let `X` be a dualizable object of a C*-tensor category whose tensor unit has scalar endomorphisms.
Then `X` contains only finitely many mutually orthogonal nonzero subobjects: their number is at most
`‖η‖ * ‖ε‖`, for every solution `(η, ε)` of the conjugate equations for `X`. Hence it is at most the
intrinsic dimension of `X`.

If `z` is nonzero and has scalar endomorphisms, then `z ⟶ X` is an inner product space, and its
orthonormal families are families of isometries with mutually orthogonal ranges. So the dimension of
`z ⟶ X` is at most the intrinsic dimension of `X`; the object `z` need not be dualizable. Applying
this to the unit in place of `z`, all spaces of arrows between dualizable objects are
finite-dimensional.

## Main declarations

In all of these the tensor unit has scalar endomorphisms.

* `CategoryTheory.ExactPairing.card_le_norm_coevaluation_mul_norm_evaluation`: the number of
  isometries out of nonzero objects into `X` with mutually orthogonal ranges is at most
  `‖η‖ * ‖ε‖`, for every exact pairing of `X`;
* `CategoryTheory.ExactPairing.rank_hom_le`, `TauCeti.finrank_hom_le_intrinsicDimension`: if `z` has
  scalar endomorphisms, the dimension of `z ⟶ X` is at most `‖η‖ * ‖ε‖`, for every exact pairing of
  `X`, and at most the intrinsic dimension of a dualizable object `X`;
* `TauCeti.CStarCategory.finiteDimensional_hom_of_surjective_algebraMap`: if `z` has scalar
  endomorphisms and `X` is dualizable, then `z ⟶ X` is finite-dimensional;
* `TauCeti.CStarCategory.finiteDimensional_hom`: arrows between two dualizable objects form a
  finite-dimensional space.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, arXiv:funct-an/9604008, Lemma 3.2.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Proposition 2.2.7 (numbering of the authors' preliminary version).
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] {X Y Z : C}

namespace CategoryTheory.ExactPairing

section Orthogonal

variable {ι : Type*} [Fintype ι] {s : ι → C} {v : ∀ i, s i ⟶ X}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- Let the tensor unit have scalar endomorphisms, and let `φ : End X → End (𝟙_ C)` be a positive
linear map with `‖φ a‖ ≤ K * ‖a‖` for all `a`, where `0 ≤ K`. The values of `φ` on the range
projections of finitely many isometries `v i : s i ⟶ X` with mutually orthogonal ranges have total
norm at most `K`. -/
private theorem sum_norm_apply_dagger_comp_le (φ : End X →ₚ[ℂ] End (𝟙_ C)) {K : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ a, ‖φ a‖ ≤ K * ‖a‖) (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (s i))
    (hvo : Pairwise fun i j ↦ v i ≫ dagger (v j) = 0) :
    ∑ i, ‖φ (End.of (dagger (v i) ≫ v i))‖ ≤ K := by
  have hp : IsStarProjection (∑ i, End.of (dagger (v i) ≫ v i)) := by
    refine ⟨?_, ?_⟩
    · ext
      simp only [End.mul_asHom, End.sum_asHom, Preadditive.sum_comp, Category.assoc,
        comp_sum_dagger_comp_eq_self hv hvo]
    · ext
      simp
  rw [← CStarAlgebra.norm_sum_of_nonneg_of_surjective hC fun i _ ↦
    map_nonneg φ (End.dagger_comp_self_nonneg (v i)), ← map_sum]
  exact (hφ _).trans (mul_le_of_le_one_right hK hp.norm_le)

/-- Over a tensor unit with scalar endomorphisms, let `X` have a right dual `Y`, and let
`v i : s i ⟶ X` be finitely many isometries with mutually orthogonal ranges. The squared norms of
the transposes of the arrows `dagger (v i)` along the coevaluation have sum at most `‖η‖ ^ 2`. -/
theorem sum_norm_coevaluation_comp_sq_le (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (s i))
    (hvo : Pairwise fun i j ↦ v i ≫ dagger (v j) = 0) :
    ∑ i, ‖η_ X Y ≫ dagger (v i) ▷ Y‖ ^ 2 ≤ ‖η_ X Y‖ ^ 2 := by
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (sum_norm_apply_dagger_comp_le
    P.coevaluationClosure (sq_nonneg _) P.norm_coevaluationClosure_apply_le hC hv hvo)
  rw [← CStarCategory.norm_self_comp_dagger, End.norm_def]
  simp

/-- Over a tensor unit with scalar endomorphisms, let `X` have a right dual `Y`, and let
`v i : s i ⟶ X` be finitely many isometries with mutually orthogonal ranges. The squared norms of
the transposes of the arrows `v i` along the evaluation have sum at most `‖ε‖ ^ 2`. -/
theorem sum_norm_comp_evaluation_sq_le (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (s i))
    (hvo : Pairwise fun i j ↦ v i ≫ dagger (v j) = 0) :
    ∑ i, ‖Y ◁ v i ≫ ε_ X Y‖ ^ 2 ≤ ‖ε_ X Y‖ ^ 2 := by
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (sum_norm_apply_dagger_comp_le
    P.evaluationClosure (sq_nonneg _) P.norm_evaluationClosure_apply_le hC hv hvo)
  rw [← CStarCategory.norm_dagger_comp_self, End.norm_def]
  simp [-CStarCategory.norm_dagger]

/-- **A dualizable object has finitely many orthogonal subobjects.** Over a tensor unit with scalar
endomorphisms, let `X` have a right dual `Y`. A finite family of isometries `v i : s i ⟶ X` out of
nonzero objects with mutually orthogonal ranges has size at most `‖η‖ * ‖ε‖`. -/
theorem card_le_norm_coevaluation_mul_norm_evaluation (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hs : ∀ i, ¬IsZero (s i))
    (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (s i))
    (hvo : Pairwise fun i j ↦ v i ≫ dagger (v j) = 0) :
    (Fintype.card ι : ℝ) ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  calc (Fintype.card ι : ℝ) = ∑ i, ‖v i ≫ dagger (v i)‖ := by
        simp [hv, CStarCategory.norm_id (hs _)]
    _ ≤ ∑ i, ‖η_ X Y ≫ dagger (v i) ▷ Y‖ * ‖Y ◁ v i ≫ ε_ X Y‖ := Finset.sum_le_sum fun i _ ↦
        CStarCategory.norm_comp_le_norm_coevaluation_comp_mul_norm_comp_evaluation _ _
    _ ≤ √(∑ i, ‖η_ X Y ≫ dagger (v i) ▷ Y‖ ^ 2) * √(∑ i, ‖Y ◁ v i ≫ ε_ X Y‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ := by
        gcongr
        · exact CStarCategory.norm_nonneg _
        · exact Real.sqrt_le_iff.2 ⟨CStarCategory.norm_nonneg _,
            P.sum_norm_coevaluation_comp_sq_le hC hv hvo⟩
        · exact Real.sqrt_le_iff.2 ⟨CStarCategory.norm_nonneg _,
            P.sum_norm_comp_evaluation_sq_le hC hv hvo⟩

end Orthogonal

attribute [local instance] CStarCategory.normedAddCommGroup CStarCategory.normedSpace in
/-- Over a tensor unit with scalar endomorphisms, let `X` have a right dual `Y` and let `z` have
scalar endomorphisms. The rank of `z ⟶ X` is at most the integer part of `‖η‖ * ‖ε‖`. The object `z`
need not be dualizable. -/
theorem rank_hom_le (P : ExactPairing X Y) (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    {z : C} (hz : Function.Surjective (algebraMap ℂ (End z))) :
    Module.rank ℂ (z ⟶ X) ≤ (⌊‖η_ X Y‖ * ‖ε_ X Y‖⌋₊ : ℕ) := by
  by_cases h0 : IsZero z
  · have : Subsingleton (z ⟶ X) := ⟨h0.eq_of_src⟩
    simp
  have hz' := End.bijective_algebraMap_iff.2 ⟨hz, h0⟩
  let := CStarCategory.homInnerProductSpace X hz'
  refine InnerProductSpace.rank_le_iff_forall_orthonormal.2 fun m v hv ↦ Nat.le_floor ?_
  obtain ⟨hv, hvo⟩ := (CStarCategory.orthonormal_iff hz').1 hv
  simpa using P.card_le_norm_coevaluation_mul_norm_evaluation hC (fun _ ↦ h0) hv hvo

end CategoryTheory.ExactPairing

namespace TauCeti

/-- Over a tensor unit with scalar endomorphisms, the arrows from an object `z` with scalar
endomorphisms to a dualizable object form a finite-dimensional space. The object `z` need not be
dualizable. -/
theorem CStarCategory.finiteDimensional_hom_of_surjective_algebraMap [HasRightDual X]
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) {z : C}
    (hz : Function.Surjective (algebraMap ℂ (End z))) : FiniteDimensional ℂ (z ⟶ X) :=
  Module.rank_lt_aleph0_iff.1 <|
    ((HasRightDual.exact (X := X)).rank_hom_le hC hz).trans_lt Cardinal.natCast_lt_aleph0

/-- Over a tensor unit with scalar endomorphisms, the dimension of the space of arrows from an
object `z` with scalar endomorphisms to a dualizable object `X` is at most the intrinsic dimension
of `X`. The object `z` need not be dualizable. -/
theorem finrank_hom_le_intrinsicDimension [HasRightDual X]
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) {z : C}
    (hz : Function.Surjective (algebraMap ℂ (End z))) :
    (Module.finrank ℂ (z ⟶ X) : ℝ) ≤ intrinsicDimension X :=
  (le_intrinsicDimension_iff _).2 fun _ P ↦
    (Nat.le_floor_iff (mul_nonneg (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _))).1
      (Module.finrank_le_of_rank_le (P.rank_hom_le hC hz))

/-- **Finite-dimensional Hom spaces.** Over a tensor unit with scalar endomorphisms, the arrows
between two dualizable objects of a C*-tensor category form a finite-dimensional space. No
completeness of the category is assumed. -/
theorem CStarCategory.finiteDimensional_hom (X Z : C) [HasRightDual X] [HasRightDual Z]
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) : FiniteDimensional ℂ (X ⟶ Z) := by
  let P : ExactPairing X Xᘁ := HasRightDual.exact
  -- Transposition along `P` embeds `X ⟶ Z` into `𝟙_ C ⟶ Z ⊗ Xᘁ`, and `Z ⊗ Xᘁ` is dualizable.
  let _ : ExactPairing Xᘁ X := P.dagger
  let _ : HasRightDual (Z ⊗ Xᘁ) := ⟨X ⊗ Zᘁ⟩
  have := finiteDimensional_hom_of_surjective_algebraMap (X := Z ⊗ Xᘁ) hC hC
  let T : (X ⟶ Z) →ₗ[ℂ] (𝟙_ C ⟶ Z ⊗ Xᘁ) :=
    { toFun f := η_ X Xᘁ ≫ f ▷ Xᘁ
      map_add' := by simp
      map_smul' := by simp }
  exact Module.Finite.of_injective T fun f g h ↦ ExactPairing.leftHom_ext h

end TauCeti
