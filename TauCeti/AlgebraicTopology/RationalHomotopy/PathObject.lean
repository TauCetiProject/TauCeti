/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Homotopy

import TauCeti.Algebra.Homology.Contraction.Linear.TensorProduct

/-!
# The inclusion into and the evaluations out of `A ⊗ Λ(t, dt)` are quasi-isomorphisms

For a differential graded algebra `A` over a field `K` of characteristic zero, this file proves
the quasi-isomorphism properties of the tensor product `A ⊗ Λ(t, dt)` with the polynomial
interval: the inclusion `A → A ⊗ Λ(t, dt)`, `x ↦ x ⊗ 1`, and every evaluation
`id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A` are quasi-isomorphisms, and the evaluations are surjective. So
the evaluations out of the target `A ⊗ Λ(t, dt)` of a polynomial homotopy `M → A ⊗ Λ(t, dt)` are
surjective quasi-isomorphisms, along which the lifting lemma lifts maps out of Sullivan algebras.
The joint surjectivity of `(ε₀, ε₁) : A ⊗ Λ(t, dt) → A × A`, which completes the statement that
`A ⊗ Λ(t, dt)` is a path object for `A`, is not proved here.

The proof is a contraction of `A ⊗ Λ(t, dt)` onto `A`, with no Künneth theorem. Integration from
`a` in the interval factor,

`∫ₐᵗ : A ⊗ Λ(t, dt) → A ⊗ Λ(t, dt)`, `x ⊗ y ↦ (-1) ^ |x| x ⊗ ∫ₐᵗ y`,

lowers degrees by one and satisfies `d ∫ₐᵗ + ∫ₐᵗ d = id - ι ∘ (id ⊗ ε_a)`, where `ι` is the
inclusion. It is the tensor product (`TauCeti.LinearContraction.lTensor`) of `A` with the
contraction `TauCeti.PolynomialInterval.linearContraction` of the interval onto the point `a`,
whose homotopy is `TauCeti.PolynomialInterval.integralFrom`, and the Koszul sign is that of moving
the integral, of degree `-1`, past `x`. So `ι ∘ (id ⊗ ε_a)` and the identity
agree on cohomology; since `(id ⊗ ε_a) ∘ ι` is the identity, `ι` and `id ⊗ ε_a` are mutually
inverse on cohomology.

## Main definitions

* `TauCeti.PolynomialInterval.tensorIntegralFrom`: integration `∫ₐᵗ` from `a` in the interval
  factor of `A ⊗ Λ(t, dt)`.
* `TauCeti.PolynomialInterval.tensorLinearContraction`: the contraction of `A ⊗ Λ(t, dt)` onto
  `A`, with inclusion `ι`, projection `id_A ⊗ ε_a`, and homotopy `∫ₐᵗ`.

## Main results

* `dgTensorDifferential_tensorIntegralFrom_add_tensorIntegralFrom_dgTensorDifferential`: the
  contraction formula `d ∫ₐᵗ + ∫ₐᵗ d = id - ι ∘ (id ⊗ ε_a)` in characteristic zero.
* `TauCeti.PolynomialInterval.dgTensorIncludeLeft_cohomologyMap_bijective`: in characteristic zero
  the inclusion `A → A ⊗ Λ(t, dt)` is a quasi-isomorphism.
* `TauCeti.PolynomialInterval.tensorEval_cohomologyMap_bijective`: every evaluation
  `id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A` is a quasi-isomorphism in characteristic zero; it is surjective
  by `TauCeti.PolynomialInterval.tensorEval_surjective`.
* `TauCeti.PolynomialInterval.dgTensorMap_id_cohomologyMap_bijective`: tensoring a
  quasi-isomorphism with `Λ(t, dt)` gives a quasi-isomorphism, in characteristic zero.

## References

* K. Hess, *Rational homotopy theory: a brief introduction*, in *Interactions between homotopy
  theory and algebra*, Contemp. Math. 436, 2007, §1, before Proposition 1.13.
* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Publ. Math. IHÉS 48
  (1978), §5, before Proposition 5.5.
-/

public section

open Polynomial TrivSqZeroExt
open scoped TensorProduct

namespace TauCeti

namespace PolynomialInterval

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A}
  [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}

variable (𝒜) in
/-- Integration `∫ₐᵗ : A ⊗ Λ(t, dt) → A ⊗ Λ(t, dt)` from `a` in the interval factor: it sends
`x ⊗ y` to `(-1) ^ |x| x ⊗ ∫ₐᵗ y` for homogeneous `x`, where `∫ₐᵗ y` is the integral of `y` from
`a` to a variable end point (`TauCeti.PolynomialInterval.integralFrom`). The sign is the Koszul sign
of moving the integral, of degree `-1`, past `x`. In characteristic zero it contracts
`A ⊗ Λ(t, dt)` onto `A`. -/
noncomputable def tensorIntegralFrom (a : K) :
    (𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) →ₗ[K]
      (𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) :=
  (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])).toLinearMap ∘ₗ
    TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) (integralFrom a) ∘ₗ
    (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])).symm.toLinearMap

/-- Through the identification `GradedTensorProduct.of` of `A ⊗ Λ(t, dt)` with the ungraded
tensor product, integration from `a` in the interval factor is `τ ⊗ ∫ₐᵗ`, where `τ` is the Koszul
twist `x ↦ (-1) ^ |x| x`. -/
theorem tensorIntegralFrom_of (a : K) (v : A ⊗[K] PolynomialInterval K) :
    tensorIntegralFrom 𝒜 a (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X]) v) =
      GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])
        (TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) (integralFrom a)
          v) :=
  (rfl)

/-- Integration from `a` in the interval factor sends `x ⊗ y` to `σ x ⊗ ∫ₐᵗ y`, where
`σ x = (-1) ^ |x| x` is the Koszul twist. -/
@[simp]
theorem tensorIntegralFrom_tmul (a : K) (x : A) (y : PolynomialInterval K) :
    tensorIntegralFrom 𝒜 a (x ᵍ⊗ₜ[K] y) =
      (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x ᵍ⊗ₜ[K] integralFrom a y := by
  simp [tensorIntegralFrom, GradedTensorProduct.tmul]

/-- Integration from `a` in the interval factor of `x ⊗ y`, for `x` homogeneous of degree `p`, is
`(-1) ^ p x ⊗ ∫ₐᵗ y`. -/
theorem tensorIntegralFrom_tmul_of_mem (a : K) {p : ℤ} {x : A} (hx : x ∈ 𝒜 p)
    (y : PolynomialInterval K) :
    tensorIntegralFrom 𝒜 a (x ᵍ⊗ₜ[K] y) = p.negOnePow • (x ᵍ⊗ₜ[K] integralFrom a y) := by
  rw [tensorIntegralFrom_tmul, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hx,
    one_mul, gradedTensor_smul_tmul, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- Integration from `a` in the interval factor lowers degrees by one. -/
theorem tensorIntegralFrom_mem (a : K) {n : ℤ}
    {z : 𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]}
    (hz : z ∈ gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) n) :
    tensorIntegralFrom 𝒜 a z ∈
      gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) (n - 1) := by
  refine gradedTensorGrading_le 𝒜 _ (C := (gradedTensorGrading 𝒜 _ (n - 1)).comap
    (tensorIntegralFrom 𝒜 a)) (fun p x hx y hy ↦ ?_) hz
  rw [Submodule.mem_comap, tensorIntegralFrom_tmul_of_mem a hx]
  by_cases hp : n - p = 1
  · refine Submodule.smul_of_tower_mem _ _ ?_
    have := tmul_mem_gradedTensorGrading 𝒜 _ hx (integralFrom_mem_trivSqZeroExtGrading_zero a y)
    rwa [add_zero, show p = n - 1 by omega] at this
  · -- Away from degree `1` the interval factor `y` is a function, whose integral vanishes.
    have : integralFrom a y = 0 := by
      rw [← inl_fst_add_inr_snd_eq y, snd_eq_zero_of_mem_trivSqZeroExtGrading hy hp, inr_zero,
        add_zero, integralFrom_inl]
    simp [this]

/-- **The contraction formula** for integration from `a` in the interval factor: in characteristic
zero, `d ∫ₐᵗ z + ∫ₐᵗ d z = z - ι ((id ⊗ ε_a) z)` for every `z ∈ A ⊗ Λ(t, dt)`, where
`ι : A → A ⊗ Λ(t, dt)` is the inclusion `x ↦ x ⊗ 1`. -/
theorem dgTensorDifferential_tensorIntegralFrom_add_tensorIntegralFrom_dgTensorDifferential
    [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K)
    (z : 𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) :
    dgTensorDifferential 𝒜 _ dA (derivative' (R := K)).trivSqZeroExtDifferential
        (tensorIntegralFrom 𝒜 a z) + tensorIntegralFrom 𝒜 a
        (dgTensorDifferential 𝒜 _ dA (derivative' (R := K)).trivSqZeroExtDifferential z) =
      z - dgTensorIncludeLeft hA (isDGAlgebra K) (tensorEval hA a z) := by
  have hdA : LinearMap.IsHomogeneous dA (InternalGrading.ofDecomposition 𝒜).piece
      (InternalGrading.ofDecomposition 𝒜).piece 1 :=
    LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [InternalGrading.ofDecomposition_piece] using
        hA.map_mem (by simpa only [InternalGrading.ofDecomposition_piece] using hx)
  -- This is the left tensor product of `A` with the contraction of the interval onto `a`.
  set c := (linearContraction a).lTensor hdA
  obtain ⟨w, rfl⟩ := (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])).surjective z
  have hw : dgTensorIncludeLeft hA (isDGAlgebra K)
      (tensorEval hA a (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X]) w)) =
      GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X]) (c.incl (c.proj w)) := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      -- The graded pure tensor `x ᵍ⊗ₜ y` is by definition `GradedTensorProduct.of (x ⊗ₜ y)`.
      have hof (x' : A) (y' : PolynomialInterval K) :
          GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X]) (x' ⊗ₜ[K] y') =
            x' ᵍ⊗ₜ[K] y' := (rfl)
      rw [hof, tensorEval_tmul, dgTensorIncludeLeft_apply, ← hof]
      congr 1
      simp [c, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    | add u v hu hv => simp only [map_add, hu, hv]
  -- Through `GradedTensorProduct.of`, the differential of `A ⊗ Λ(t, dt)` is the endomorphism
  -- `dA ⊗ 1 + τ ⊗ d` of the contraction and `∫ₐᵗ` is its homotopy `τ ⊗ ∫ₐᵗ`.
  rw [hw, tensorIntegralFrom_of, dgTensorDifferential_of, dgTensorDifferential_of,
    tensorIntegralFrom_of, ← map_add, ← map_sub]
  exact congrArg _
    (by simpa [c] using LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM w)

/-- The native polynomial path-object homotopy, packaged with its constant inclusion and
evaluation as contraction data. -/
noncomputable def tensorLinearContraction [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    LinearContraction
      (dgTensorDifferential 𝒜 (trivSqZeroExtGrading K K[X] K[X]) dA
        (derivative' (R := K)).trivSqZeroExtDifferential) dA where
  incl := (dgTensorIncludeLeft hA (isDGAlgebra K)).toGradedAlgHom.toAlgHom.toLinearMap
  proj := (tensorEval hA a).toGradedAlgHom.toAlgHom.toLinearMap
  homotopy := tensorIntegralFrom 𝒜 a
  dM_comp_incl := LinearMap.ext fun x => (dgTensorIncludeLeft hA (isDGAlgebra K)).map_d x
  proj_comp_dM := LinearMap.ext fun x => ((tensorEval hA a).map_d x).symm
  proj_comp_incl := by
    apply LinearMap.ext
    intro x
    -- The contraction stores the underlying linear maps of the bundled DG-algebra maps;
    -- exposing their application lets the existing bundled retraction theorem close the goal.
    change tensorEval hA a (dgTensorIncludeLeft hA (isDGAlgebra K) x) = x
    simp
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun z =>
    dgTensorDifferential_tensorIntegralFrom_add_tensorIntegralFrom_dgTensorDifferential hA a z

/-- The inclusion of the polynomial path-object contraction is the constant-family inclusion. -/
@[simp]
theorem tensorLinearContraction_incl [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).incl =
      (dgTensorIncludeLeft hA (isDGAlgebra K)).toGradedAlgHom.toAlgHom.toLinearMap := by
  simp [tensorLinearContraction]

/-- The projection of the polynomial path-object contraction is evaluation at the base point. -/
@[simp]
theorem tensorLinearContraction_proj [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).proj =
      (tensorEval hA a).toGradedAlgHom.toAlgHom.toLinearMap := by
  simp [tensorLinearContraction]

/-- The homotopy of the polynomial path-object contraction is signed interval integration. -/
@[simp]
theorem tensorLinearContraction_homotopy [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).homotopy = tensorIntegralFrom 𝒜 a := by
  simp [tensorLinearContraction]

/-- On cohomology every evaluation `id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A` is a left inverse of the
inclusion `ι : A → A ⊗ Λ(t, dt)`, since `(id ⊗ ε_a) ∘ ι` is the identity. -/
theorem leftInverse_cohomologyMap_tensorEval_dgTensorIncludeLeft (hA : IsDGAlgebra 𝒜 dA)
    (a : K) : Function.LeftInverse (tensorEval hA a).cohomologyMap
      (dgTensorIncludeLeft hA (isDGAlgebra K)).cohomologyMap := fun x ↦ by
  rw [← GradedAlgHom.comp_apply, ← DGAlgHom.cohomologyMap_comp,
    tensorEval_comp_dgTensorIncludeLeft, DGAlgHom.cohomologyMap_id, GradedAlgHom.id_apply]

/-- In characteristic zero the composite `ι ∘ (id ⊗ ε_a)` of an evaluation with the inclusion
`ι : A → A ⊗ Λ(t, dt)` is the identity on cohomology. -/
theorem cohomologyMap_dgTensorIncludeLeft_comp_tensorEval [CharZero K] (hA : IsDGAlgebra 𝒜 dA)
    (a : K) : ((dgTensorIncludeLeft hA (isDGAlgebra K)).comp (tensorEval hA a)).cohomologyMap =
      GradedAlgHom.id K (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)).cohomologyGrading := by
  rw [← DGAlgHom.cohomologyMap_id]
  refine (DGAlgHom.cohomologyMap_eq_of_homotopy _ _
    (tensorLinearContraction hA a).homotopy fun z ↦ ?_).symm
  simp [dgTensorDifferential_tensorIntegralFrom_add_tensorIntegralFrom_dgTensorDifferential hA a z]

/-- In characteristic zero every evaluation `id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A` is a
quasi-isomorphism, with inverse on cohomology induced by the inclusion `x ↦ x ⊗ 1`. -/
theorem tensorEval_cohomologyMap_bijective [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    Function.Bijective (tensorEval hA a).cohomologyMap := by
  have h := cohomologyMap_dgTensorIncludeLeft_comp_tensorEval hA a
  rw [DGAlgHom.cohomologyMap_comp] at h
  exact Function.bijective_iff_has_inverse.mpr
    ⟨(dgTensorIncludeLeft hA (isDGAlgebra K)).cohomologyMap,
      fun x ↦ by simpa using DFunLike.congr_fun h x,
      leftInverse_cohomologyMap_tensorEval_dgTensorIncludeLeft hA a⟩

/-- In characteristic zero the inclusion `A → A ⊗ Λ(t, dt)`, `x ↦ x ⊗ 1`, is a
quasi-isomorphism. -/
theorem dgTensorIncludeLeft_cohomologyMap_bijective [CharZero K] (hA : IsDGAlgebra 𝒜 dA) :
    Function.Bijective (dgTensorIncludeLeft hA (isDGAlgebra K)).cohomologyMap := by
  have hinv := leftInverse_cohomologyMap_tensorEval_dgTensorIncludeLeft hA (0 : K)
  exact ⟨hinv.injective,
    (hinv.rightInverse_of_injective (tensorEval_cohomologyMap_bijective hA 0).1).surjective⟩

/-- In characteristic zero, if `ψ : A → B` is a quasi-isomorphism, then so is
`ψ ⊗ id : A ⊗ Λ(t, dt) → B ⊗ Λ(t, dt)`. Over an arbitrary field the Künneth theorem gives the
same conclusion in the language of cochain complexes
(`TauCeti.quasiIso_toCochainMap_dgTensorMap`). -/
theorem dgTensorMap_id_cohomologyMap_bijective [CharZero K] {B : Type*} [Ring B] [Algebra K B]
    {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ] {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA}
    {hB : IsDGAlgebra ℬ dB} {ψ : DGAlgHom hA hB} (hψ : Function.Bijective ψ.cohomologyMap) :
    Function.Bijective (dgTensorMap ψ (DGAlgHom.id (isDGAlgebra K))).cohomologyMap := by
  -- Both evaluations at `0` are quasi-isomorphisms.
  have h := congrArg DGAlgHom.cohomologyMap (tensorEval_comp_dgTensorMap_id ψ 0)
  rw [DGAlgHom.cohomologyMap_comp, DGAlgHom.cohomologyMap_comp] at h
  refine ((tensorEval_cohomologyMap_bijective hB 0).of_comp_iff' _).1 ?_
  convert hψ.comp (tensorEval_cohomologyMap_bijective hA 0) using 1
  ext x
  exact DFunLike.congr_fun h x

end PolynomialInterval

end TauCeti
