/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Homotopy
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Adjoin
public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.TensorProduct

/-!
# Homotopy from a free algebra on closed generators

Over a characteristic-zero field, two DG maps from a free graded-commutative algebra on closed
generators into a graded-commutative target are polynomially homotopic exactly when their images
of each generator differ by a homogeneous boundary. Choosing those primitives gives a single
homotopy and transitivity for this source.
The generator family may be empty or infinite, with arbitrary nonnegative degrees.

## References

* K. Hess, *Rational homotopy theory: a brief introduction*, Proposition 1.14, for
  polynomial homotopy of commutative DG algebras.
* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Proposition 5.5,
  for homotopy in rational homotopy models.
-/

public section

open Polynomial TrivSqZeroExt
open scoped TensorProduct

namespace TauCeti

open PolynomialInterval

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}

private noncomputable def boundaryCycle (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜]
    (dA : A →ₗ[K] A) (n : ℤ) (a b : A) :
    𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X] :=
  a ᵍ⊗ₜ[K] 1 + dA b ᵍ⊗ₜ[K] t - n.negOnePow • (b ᵍ⊗ₜ[K] (inr 1 : PolynomialInterval K))

private theorem boundaryCycle_mem (hA : IsDGAlgebra 𝒜 dA) {n : ℤ} {a b : A}
    (ha : a ∈ 𝒜 n) (hb : b ∈ 𝒜 (n - 1)) :
    boundaryCycle 𝒜 dA n a b ∈
      gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) n := by
  have hdb : dA b ∈ 𝒜 n := by simpa only [sub_add_cancel] using hA.map_mem hb
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · simpa only [add_zero] using
      tmul_mem_gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) ha
      (SetLike.one_mem_graded (trivSqZeroExtGrading K K[X] K[X]))
  · simpa only [add_zero] using
      tmul_mem_gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) hdb
      (t_mem_trivSqZeroExtGrading_zero (K := K))
  · apply Submodule.smul_of_tower_mem
    simpa only [sub_add_cancel] using
      tmul_mem_gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) hb
      (inr_mem_trivSqZeroExtGrading_one (1 : K[X]))

private theorem boundaryCycle_closed (hA : IsDGAlgebra 𝒜 dA) {n : ℤ} {a b : A}
    (ha : a ∈ 𝒜 n) (hb : b ∈ 𝒜 (n - 1)) (hda : dA a = 0) :
    dgTensorDifferential 𝒜 (trivSqZeroExtGrading K K[X] K[X]) dA
      (derivative' (R := K)).trivSqZeroExtDifferential (boundaryCycle 𝒜 dA n a b) = 0 := by
  have hdb : dA b ∈ 𝒜 n := by simpa only [sub_add_cancel] using hA.map_mem hb
  simp [boundaryCycle, map_zsmul_unit, dgTensorDifferential_tmul_of_mem ha,
    dgTensorDifferential_tmul_of_mem hdb, dgTensorDifferential_tmul_of_mem hb,
    hda, hA.sq_zero, (isDGAlgebra K).map_one_eq_zero]

private theorem tensorEval_boundaryCycle (hA : IsDGAlgebra 𝒜 dA) (c : K)
    (n : ℤ) (a b : A) : tensorEval hA c (boundaryCycle 𝒜 dA n a b) = a + c • dA b := by
  simp [boundaryCycle, map_zsmul_unit]

variable {M : Type*} [Ring M] [Algebra K M]
  {ℳ : ℤ → Submodule K M} [GradedAlgebra ℳ] {dM : M →ₗ[K] M}
  {hM : IsDGAlgebra ℳ dM} {hA : IsDGAlgebra 𝒜 dA}
  {ι : Type*} [LinearOrder ι] {x : ι → M} {deg : ι → ℕ}

namespace IsFreeGradedCommutative

/-- Homogeneous primitives for all generator-image differences give a single polynomial
homotopy, for a free source on closed generators. -/
theorem homotopic_of_generator_boundaries [Invertible (2 : K)]
    (hx : IsFreeGradedCommutative ℳ x deg) (hdx : ∀ i, dM (x i) = 0)
    (hAc : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
      a * b = (p * q).negOnePow • (b * a))
    (f₀ f₁ : DGAlgHom hM hA) {b : ι → A}
    (hb : ∀ i, b i ∈ 𝒜 ((deg i : ℤ) - 1))
    (hdb : ∀ i, dA (b i) = f₁ (x i) - f₀ (x i)) : f₀.Homotopic f₁ := by
  let z (i : ι) := boundaryCycle 𝒜 dA (deg i) (f₀ (x i)) (b i)
  have hz (i : ι) := boundaryCycle_mem hA (f₀.map_mem (hx.mem i)) (hb i)
  have hclosed (i : ι) : dA (f₀ (x i)) = 0 := by
    simpa only [hdx, map_zero] using f₀.map_d (x i)
  have hdz (i : ι) :=
    boundaryCycle_closed hA (f₀.map_mem (hx.mem i)) (hb i) (hclosed i)
  have hTc : ∀ {p q : ℤ} {u v},
      u ∈ gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) p →
      v ∈ gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) q →
      u * v = (p * q).negOnePow • (v * u) :=
    mul_eq_negOnePow_smul_mul_of_mem_gradedTensorGrading hAc (fun hu hv => by
      simpa only [← Int.negOnePow_def] using
        mul_eq_negOnePow_smul_mul_of_mem_trivSqZeroExtGrading hu hv)
  let L := hx.lift z (fun i j => hTc (hz i) (hz j))
  have hL (i : ι) : L (x i) = z i := hx.lift_x _ _ i
  have hzgen (i : ι) : L (x i) ∈
      gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) (deg i) := by
    rw [hL]
    exact hz i
  have hdgen (i : ι) :
      dgTensorDifferential 𝒜 _ dA (derivative' (R := K)).trivSqZeroExtDifferential
        (L (x i)) = L (dM (x i)) := by
    rw [hL, hdx, map_zero]
    exact hdz i
  let H := DGAlgHom.ofAdjoinRangeEqTop hM
    (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) L hx.adjoin_range_eq_top
    hx.mem hzgen hdgen
  have hHx (i : ι) : H (x i) = z i := by
    simpa only [H, DGAlgHom.coe_ofAdjoinRangeEqTop] using hL i
  apply DGAlgHom.homotopic_iff.mpr
  refine ⟨H, ?_, ?_⟩ <;> apply DGAlgHom.ext <;> intro m
  · exact DFunLike.congr_fun (hx.algHom_ext (φ := ((tensorEval hA 0).comp H : M →ₐ[K] A))
      (ψ := f₀) fun i => by simp [hHx, z, tensorEval_boundaryCycle]) m
  · exact DFunLike.congr_fun (hx.algHom_ext (φ := ((tensorEval hA 1).comp H : M →ₐ[K] A))
      (ψ := f₁) fun i => by simp [hHx, z, tensorEval_boundaryCycle, hdb]) m

/-- Over a characteristic-zero field, two DG maps from a free source on closed generators into a
graded-commutative target are polynomially homotopic if and only if their images of each generator
differ by a homogeneous boundary. -/
theorem homotopic_iff_generator_boundaries [CharZero K]
    (hx : IsFreeGradedCommutative ℳ x deg) (hdx : ∀ i, dM (x i) = 0)
    (hAc : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
      a * b = (p * q).negOnePow • (b * a)) (f₀ f₁ : DGAlgHom hM hA) :
    f₀.Homotopic f₁ ↔ ∀ i, ∃ b ∈ 𝒜 ((deg i : ℤ) - 1),
      dA b = f₁ (x i) - f₀ (x i) := by
  constructor
  · intro hh i
    obtain ⟨H, h₀, h₁⟩ := DGAlgHom.homotopic_iff.mp hh
    refine ⟨tensorIntegral 𝒜 0 1 (H (x i)), tensorIntegral_mem 0 1
      (H.map_mem (hx.mem i)), ?_⟩
    have hclosed : dgTensorDifferential 𝒜 _ dA
        (derivative' (R := K)).trivSqZeroExtDifferential (H (x i)) = 0 := by
      rw [H.map_d, hdx, map_zero]
    have h := map_tensorIntegral_add_tensorIntegral_dgTensorDifferential hA 0 1 (H (x i))
    have h₀x := DFunLike.congr_fun h₀ (x i)
    have h₁x := DFunLike.congr_fun h₁ (x i)
    simp only [DGAlgHom.comp_apply] at h₀x h₁x
    simpa only [hclosed, map_zero, add_zero, h₀x, h₁x] using h
  · intro hh
    choose b hb hdb using hh
    let := invertibleOfNonzero (show (2 : K) ≠ 0 by norm_num)
    exact hx.homotopic_of_generator_boundaries hdx hAc f₀ f₁ hb hdb

/-- Polynomial homotopy is transitive for DG maps from a free graded-commutative algebra
on closed generators to a graded-commutative target, over a field of characteristic zero. -/
theorem homotopic_trans_of_closed_generators [CharZero K]
    (hx : IsFreeGradedCommutative ℳ x deg) (hdx : ∀ i, dM (x i) = 0)
    (hAc : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
      a * b = (p * q).negOnePow • (b * a))
    {f₀ f₁ f₂ : DGAlgHom hM hA} (h₀₁ : f₀.Homotopic f₁) (h₁₂ : f₁.Homotopic f₂) :
    f₀.Homotopic f₂ := by
  have hb := (hx.homotopic_iff_generator_boundaries hdx hAc f₀ f₁).mp h₀₁
  have hc := (hx.homotopic_iff_generator_boundaries hdx hAc f₁ f₂).mp h₁₂
  apply (hx.homotopic_iff_generator_boundaries hdx hAc f₀ f₂).mpr
  intro i
  obtain ⟨b, hb, hdb⟩ := hb i
  obtain ⟨c, hc, hdc⟩ := hc i
  refine ⟨b + c, add_mem hb hc, ?_⟩
  rw [map_add, hdb, hdc]
  abel

end IsFreeGradedCommutative

end TauCeti
