/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Hermitian
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.HyperplaneClass
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Basic
import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tensor
import TauCeti.Topology.VectorBundle.Projectivization.Chern.FirstChernClass
import TauCeti.Topology.VectorBundle.Projectivization.Chern.WhitneySum

/-!
# Integral Chern classes of ordered projective twist sums

The native tensor comparison computes the first Chern class of every integral twist, with the
positive hyperplane class defined by the native hyperplane bundle. Whitney's formula, applied
through the ordered Hermitian identification of
`TauCeti.Geometry.Manifold.Projectivization.LineBundle.Hermitian`, gives the total Chern class of
the native diagonal bundle of three twists as the ordered three-factor product.

## References

* J.-P. Demailly, Complex Analytic and Differential Geometry, author's 2012-06-21 edition,
  Chapter V, Section 15.A, Definition (15.2), pages 277–278.
* J. Milnor and J. Stasheff, Characteristic Classes, Princeton, 1974, Section 14,
  formula (14.7) and Lemma 14.9.
-/

public noncomputable section

open Bundle TauCeti Module CategoryTheory MonoidalCategory DirectSum
open scoped Bundle Manifold ContDiff LinearAlgebra.Projectivization TensorProduct
  TauCeti.ModuleTopology

namespace Projectivization

variable {n : ℕ}


variable {n : ℕ}

/-- The native tensor comparison makes the integral first Chern class additive in the twist. -/
theorem firstChernClass_twistCore_add (a b : ℤ) :
    firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) (a + b)).Fiber =
      firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) a).Fiber +
        firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) b).Fiber := by
  have hc : Continuous fun p : TotalSpace (ProjectiveTensor ℂ ℂ ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ (twistCore a).Fiber x ⊗[ℂ] (twistCore b).Fiber x) ↦
        TotalSpace.mk' ℂ p.proj (twistTensorEquiv a b p.proj p.snd) := by
    exact (twistTensorDiffeomorph (𝕜 := ℂ) (n := n) a b).continuous.congr fun p ↦
      twistTensorDiffeomorph_apply a b p
  have he := firstChernClass_eq_of_fiberwise
    (F := ℂ) (E := (twistCore (𝕜 := ℂ) (n := n) (a + b)).Fiber)
    (F' := ProjectiveTensor ℂ ℂ ℂ)
    (E' := fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ (twistCore a).Fiber x ⊗[ℂ] (twistCore b).Fiber x)
    (φ := fun x ↦ twistTensorEquiv a b x) hc
  exact he.symm.trans (firstChernClass_tensorProduct_eq_add
    (F₁ := ℂ) (F₂ := ℂ) (E₁ := (twistCore a).Fiber) (E₂ := (twistCore b).Fiber)
    (finrank_self ℂ) (finrank_self ℂ))

/-- The first Chern class of the native zero twist vanishes. -/
@[simp]
theorem firstChernClass_twistCore_zero :
    firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) 0).Fiber = 0 :=
  (AddMonoidHom.mk' (fun k : ℤ ↦ firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber)
    firstChernClass_twistCore_add).map_zero

/-- Every integral twist has first Chern class its weight times the marked positive hyperplane
class, including zero and all negative twists. -/
theorem firstChernClass_twistCore (k : ℤ) :
    firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber = k • hyperplaneClass n := by
  simpa only [AddMonoidHom.mk'_apply, zsmul_one, Int.cast_id, ← hyperplaneClass_def] using
    map_zsmul (AddMonoidHom.mk'
      (fun k : ℤ ↦ firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber)
      firstChernClass_twistCore_add) k 1

open scoped TauCeti.ComplexManifold TwistHermitian

/-! ### The ordered total Chern class -/

attribute [local instance 1100] ModuleCat.instLinear

/-- The integral cohomology group of degree `2 i` of native projective space, with unit
coefficients as in the projective-relation Chern classes. -/
abbrev projectiveEvenCohomologyGrade (n i : ℕ) :=
  ((TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).singularCohomology
    (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i) : Type)

/-- The degree-graded even integral cohomology ring of native projective space. -/
abbrev projectiveEvenCohomology (n : ℕ) := ⨁ i : ℕ, projectiveEvenCohomologyGrade n i

/-- The marked positive hyperplane class in the even integral cohomology ring, with the native
coefficient equivalence applied before the degree-one inclusion. -/
def evenHyperplaneClass (n : ℕ) : projectiveEvenCohomology n :=
  of (projectiveEvenCohomologyGrade n) 1
    ((TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyEquiv 2 (hyperplaneClass n))

/-- The even hyperplane class is the degree-one inclusion of the marked hyperplane class, after
the native coefficient equivalence. -/
theorem evenHyperplaneClass_def (n : ℕ) :
    evenHyperplaneClass n = of (projectiveEvenCohomologyGrade n) 1
      ((TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyEquiv 2 (hyperplaneClass n)) :=
  (rfl)

local instance : Fact (finrank ℂ ℂ = finrank ℂ ℂ) := ⟨rfl⟩
local instance : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 2)) = finrank ℂ (ℂ × ℂ)) :=
  ⟨by simp⟩
local instance : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 3)) = finrank ℂ (ℂ × (ℂ × ℂ))) :=
  ⟨by simp⟩
local instance : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 3)) = finrank ℂ (Fin 3 → ℂ)) :=
  ⟨by simp⟩

/-- The degree-one native Chern coefficient of a twist is its integral weight times the
positive hyperplane class, after the native coefficient equivalence. -/
theorem of_chernClass_twistCore_one (k : ℤ) :
    of (projectiveEvenCohomologyGrade n) 1
      (chernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber ℂ 1) =
        k • evenHyperplaneClass n := by
  rw [chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass,
    firstChernClass_twistCore, map_zsmul, map_zsmul, evenHyperplaneClass_def]

/-- The total Chern class of every integral native twist line. -/
theorem totalChernClass_twistCore (k : ℤ) :
    totalChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) k).Fiber ℂ =
      1 + k • evenHyperplaneClass n := by
  rw [totalChernClass_eq_one_add_of_finrank_eq_one (finrank_self ℂ),
    of_chernClass_twistCore_one k]

/-- Whitney's formula on the actual native diagonal bundle gives the ordered three-factor
product; the total-space comparison is over the identity, without assuming a normal-bundle
identification. -/
theorem totalChernClass_twistSumCore (k : Fin 3 → ℤ) :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
        (EuclideanSpace ℂ (Fin 3)) = ∏ i : Fin 3, (1 + k i • evenHyperplaneClass n) := by
  rw [totalChernClass_eq_of_continuousLinearEquiv
    (V := EuclideanSpace ℂ (Fin 3)) (V' := EuclideanSpace ℂ (Fin 3))
    (continuous_twistSumHermitianEquiv k)]
  rw [totalChernClass_hermitianSum (V₁ := ℂ) (V₂ := EuclideanSpace ℂ (Fin 2)),
    totalChernClass_hermitianSum (V₁ := ℂ) (V₂ := ℂ)]
  simp only [totalChernClass_twistCore, Fin.prod_univ_three]
  ring

/-- The three elementary symmetric coefficients of the native weighted three-twist bundle
in the even integral cohomology ring. -/
theorem totalChernClass_twistSumCore_expanded (k : Fin 3 → ℤ) :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
        (EuclideanSpace ℂ (Fin 3)) =
      1 + (k 0 + k 1 + k 2) • evenHyperplaneClass n +
        (k 0 * k 1 + k 0 * k 2 + k 1 * k 2) • evenHyperplaneClass n ^ 2 +
          (k 0 * k 1 * k 2) • evenHyperplaneClass n ^ 3 := by
  rw [totalChernClass_twistSumCore k, Fin.prod_univ_three]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
  ring

/-- The actual degree-two, degree-four and degree-six Chern classes are the first three
elementary symmetric polynomials times the corresponding cup powers of the marked class.
This extracts the coefficients in their individual integral cohomology groups, including
projective dimensions in which a cup power vanishes. -/
theorem chernClass_twistSumCore_coefficients (k : Fin 3 → ℤ) :
    let h := (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyEquiv 2
      (hyperplaneClass n)
    chernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
        (EuclideanSpace ℂ (Fin 3)) 1 = (k 0 + k 1 + k 2) • h ∧
      chernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
          (EuclideanSpace ℂ (Fin 3)) 2 =
        (k 0 * k 1 + k 0 * k 2 + k 1 * k 2) •
          TopCat.singularCohomologyPow h 2 (by decide) ∧
      chernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber
          (EuclideanSpace ℂ (Fin 3)) 3 =
        (k 0 * k 1 * k 2) • TopCat.singularCohomologyPow h 3 (by decide) := by
  dsimp only
  have h := totalChernClass_twistSumCore_expanded (n := n) k
  simp only [evenHyperplaneClass_def] at h
  rw [← TopCat.of_singularCohomologyPow_evenSingularCohomology _ 2,
    ← TopCat.of_singularCohomologyPow_evenSingularCohomology _ 3] at h
  simp only [← map_zsmul] at h
  refine ⟨?_, ?_, ?_⟩
  · have hi := congrArg (fun a : projectiveEvenCohomology n ↦ a 1) h
    simp only [DirectSum.add_apply, DirectSum.of_apply,
      totalChernClass_apply,
      (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).one_evenSingularCohomology,
      dite_true, dite_false, Nat.reduceEqDiff, add_zero, zero_add] at hi
    rw [map_zsmul] at hi
    exact hi
  · simpa only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.of_apply,
      totalChernClass_apply,
      (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).one_evenSingularCohomology,
      dite_true, dite_false, Nat.reduceEqDiff, smul_zero, add_zero, zero_add, eq_rec_constant]
      using congrArg (fun a : projectiveEvenCohomology n ↦ a 2) h
  · simpa only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.of_apply,
      totalChernClass_apply,
      (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).one_evenSingularCohomology,
      dite_true, dite_false, Nat.reduceEqDiff, smul_zero, add_zero, zero_add, eq_rec_constant]
      using congrArg (fun a : projectiveEvenCohomology n ↦ a 3) h

/-- The mixed example includes a negative twist and the trivial summand: its degree-two,
degree-four and degree-six terms are `h`, `-2 h²` and `0`. -/
theorem totalChernClass_twistSumCore_neg_one_zero_two :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) ![-1, 0, 2]).Fiber
        (EuclideanSpace ℂ (Fin 3)) =
      1 + evenHyperplaneClass n - 2 * evenHyperplaneClass n ^ 2 := by
  rw [totalChernClass_twistSumCore_expanded (n := n) ![-1, 0, 2]]
  norm_num [zsmul_eq_mul, sub_eq_add_neg]

/-- Three degree-two twists have positive-degree Chern components `6 h`, `12 h²` and `8 h³`. -/
theorem totalChernClass_twistSumCore_two :
    totalChernClass (Fin 3 → ℂ) (twistSumCore (𝕜 := ℂ) (n := n) (fun _ : Fin 3 ↦ (2 : ℤ))).Fiber
        (EuclideanSpace ℂ (Fin 3)) =
      1 + 6 * evenHyperplaneClass n + 12 * evenHyperplaneClass n ^ 2 +
        8 * evenHyperplaneClass n ^ 3 := by
  rw [totalChernClass_twistSumCore_expanded (n := n) (fun _ : Fin 3 ↦ (2 : ℤ))]
  norm_num [zsmul_eq_mul]

end Projectivization
