/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Trace
public import TauCeti.CategoryTheory.Dagger.Biproduct
import TauCeti.Analysis.CStarAlgebra.Category.Standard.Biproduct

/-!
# The canonical trace of a direct sum in a C*-tensor category

Let `X` be a finite direct sum of objects `X i` of a C*-tensor category, and suppose that `X` and
every `X i` have standard solutions of the conjugate equations. The canonical trace of an
endomorphism `a` of `X` is the sum of the canonical traces of its diagonal blocks. For an
orthogonal sum given by isometries `v i : s i ⟶ X`, the diagonal blocks are the compressions
`v i ≫ a ≫ dagger (v i)`. The standard solution for `X` is arbitrary: it need not be the direct sum
of the solutions for the summands.

The canonical trace of the identity is the intrinsic dimension. Hence, over a unit with scalar
endomorphisms, intrinsic dimension is additive on finite direct sums of objects with standard
solutions, which sharpens `TauCeti.intrinsicDimension_biproduct_le` for such objects.

## Main declarations

* `CategoryTheory.ExactPairing.IsStandard.coevaluationClosure_eq_sum_of_isBilimit`: the closure of
  an endomorphism of a direct sum is the sum of the closures of its diagonal blocks, with no
  condition on the unit;
* `CategoryTheory.ExactPairing.IsStandard.trace_eq_sum_of_isBilimit`,
  `CategoryTheory.ExactPairing.IsStandard.trace_eq_sum_of_isOrthogonalSum`: the same statement for
  the canonical trace, for a limit bicone and for an orthogonal sum;
* `CategoryTheory.Limits.Bicone.IsBilimit.intrinsicDimension_pt_eq_sum`,
  `TauCeti.intrinsicDimension_biproduct`: additivity of intrinsic dimension.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013).
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] {ι : Type*} [Fintype ι] {X Y : ι → C} {b : Bicone X} {Z : C}

namespace CategoryTheory.ExactPairing.IsStandard

variable {P : ExactPairing b.pt Z} {p : ∀ i, ExactPairing (X i) (Y i)}

/-- The closure of an endomorphism of a finite direct sum with a standard solution is the sum of the
closures of its diagonal blocks with standard solutions for the summands. No condition on the unit
is needed, and the bicone need not be orthogonal. -/
theorem coevaluationClosure_eq_sum_of_isBilimit (hP : P.IsStandard) (hb : b.IsBilimit)
    (hp : ∀ i, (p i).IsStandard) (a : End b.pt) :
    P.coevaluationClosure a =
      ∑ i, (p i).coevaluationClosure (End.of (b.ι i ≫ a.asHom ≫ b.π i)) := by
  have ha : a = ∑ i, End.of (b.π i ≫ b.ι i ≫ a.asHom) := by
    ext
    simp only [End.sum_asHom, ← Category.assoc, ← Preadditive.sum_comp]
    rw [IsBilimit.total hb, Category.id_comp]
  calc
    P.coevaluationClosure a = ∑ i, P.coevaluationClosure (End.of (b.π i ≫ b.ι i ≫ a.asHom)) := by
      rw [← map_sum, ← ha]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
      rw [hP.coevaluationClosure_comp_comm (hp i), Category.assoc]

variable (hP : P.IsStandard) (hp : ∀ i, (p i).IsStandard)
  (hC : Function.Bijective (algebraMap ℂ (End (𝟙_ C))))

/-- **The canonical trace of a direct sum**: the canonical trace of an endomorphism of a finite
direct sum is the sum of the canonical traces of its diagonal blocks. The bicone need not be
orthogonal. -/
theorem trace_eq_sum_of_isBilimit (hb : b.IsBilimit) (a : End b.pt) :
    hP.trace hC a = ∑ i, (hp i).trace hC (End.of (b.ι i ≫ a.asHom ≫ b.π i)) := by
  simp only [trace_apply_eq_coevaluationFunctional, coevaluationFunctional_apply]
  rw [hP.coevaluationClosure_eq_sum_of_isBilimit hb hp, map_sum]

/-- **The canonical trace of an orthogonal sum**: if isometries `v i : X i ⟶ W` exhibit `W` as an
orthogonal sum, the canonical trace of an endomorphism `a` of `W` is the sum of the canonical traces
of its compressions `v i ≫ a ≫ dagger (v i)`. -/
theorem trace_eq_sum_of_isOrthogonalSum {W : C} {P : ExactPairing W Z} (hP : P.IsStandard)
    {v : ∀ i, X i ⟶ W} (hv : IsOrthogonalSum v) (a : End W) :
    hP.trace hC a = ∑ i, (hp i).trace hC (End.of (v i ≫ a.asHom ≫ dagger (v i))) :=
  -- The point, inclusions and projections of `hv.bicone` are `W`, `v` and `dagger v`, by its
  -- exposed definition.
  trace_eq_sum_of_isBilimit (b := hv.bicone) hP hp hC hv.isBilimitBicone a

end CategoryTheory.ExactPairing.IsStandard

/-- **Additivity of intrinsic dimension.** Over a unit with scalar endomorphisms, the intrinsic
dimension of a dualizable finite direct sum of objects with standard solutions of the conjugate
equations is the sum of their intrinsic dimensions. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.intrinsicDimension_pt_eq_sum [HasRightDual b.pt]
    (hb : b.IsBilimit) (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (h : ∀ i, ∃ (Y : C) (Q : ExactPairing (X i) Y), Q.IsStandard) :
    intrinsicDimension b.pt = ∑ i, intrinsicDimension (X i) := by
  obtain ⟨P, hP⟩ := ExactPairing.exists_isStandard_of_isBilimit hb HasRightDual.exact h
  choose Y p hp using h
  rcases subsingleton_or_nontrivial (End (𝟙_ C)) with _ | _
  · -- Over a zero unit, every closure is zero, and so is every intrinsic dimension.
    have h0 (x : End (𝟙_ C)) : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
    simp only [hP.intrinsicDimension_eq_norm_coevaluation_sq,
      fun i ↦ (hp i).intrinsicDimension_eq_norm_coevaluation_sq,
      ← ExactPairing.norm_coevaluationClosure_one, h0, Finset.sum_const_zero]
  · -- Otherwise, evaluate the canonical trace of the direct sum at the identity.
    have hC' : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) :=
      ⟨(algebraMap ℂ (End (𝟙_ C))).injective, hC⟩
    have hone (i : ι) : End.of (b.ι i ≫ (1 : End b.pt).asHom ≫ b.π i) = 1 := by
      ext
      simp
    have key := hP.trace_eq_sum_of_isBilimit hp hC' hb 1
    simp only [hone, ExactPairing.IsStandard.trace_one_eq_intrinsicDimension] at key
    exact_mod_cast key

/-- Over a unit with scalar endomorphisms, the intrinsic dimension of a dualizable finite biproduct
of dualizable objects with scalar endomorphisms is the sum of their intrinsic dimensions. -/
theorem TauCeti.intrinsicDimension_biproduct (X : ι → C) [HasBiproduct X] [HasRightDual (⨁ X)]
    [∀ i, HasRightDual (X i)] (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : ∀ i, Function.Surjective (algebraMap ℂ (End (X i)))) :
    intrinsicDimension (⨁ X) = ∑ i, intrinsicDimension (X i) :=
  (biproduct.isBilimit X).intrinsicDimension_pt_eq_sum hC fun i ↦
    let ⟨_, _, hQ⟩ := (HasRightDual.exact : ExactPairing (X i) (X i)ᘁ).exists_pos_isStandard_rescale
      hC (hX i)
    ⟨_, _, hQ⟩
