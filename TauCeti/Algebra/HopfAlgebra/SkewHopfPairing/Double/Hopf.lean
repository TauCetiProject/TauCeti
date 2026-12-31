/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.Algebra.Bialgebra.OfAlgHom
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The Hopf algebra structure on the double of a skew-Hopf pairing

Let `φ` be a skew-Hopf pairing of a bialgebra `A` and a Hopf algebra `B`. The double `D_φ(A, B)`
(`TauCeti.SkewHopfPairing.Double`) is an algebra with underlying module `A ⊗ B`. The tensor product
coalgebra structure on `A ⊗ B`, `Δ(a ⊗ b) = Σ (a₁ ⊗ b₁) ⊗ (a₂ ⊗ b₂)`, makes it a bialgebra in which
`A` and `B` are sub-bialgebras. If `A` is a Hopf algebra too, then so is the double, with antipode
`S(a ⊗ b) = (1 ⊗ S b)(S a ⊗ 1)`.

## Main definitions and results

* `TauCeti.SkewHopfPairing.Double.instBialgebra`: the bialgebra structure on the double.
* `TauCeti.SkewHopfPairing.Double.includeABialgHom` and
  `TauCeti.SkewHopfPairing.Double.includeBBialgHom`: the inclusions of `A` and `B` as morphisms of
  bialgebras.
* `TauCeti.SkewHopfPairing.Double.coalgEquivTensor`: the underlying coalgebra is `A ⊗ B`.
* `TauCeti.SkewHopfPairing.Double.instHopfAlgebra`: the Hopf algebra structure on the double.
* `TauCeti.SkewHopfPairing.Double.finrank_eq`: if `A` and `B` are free, the rank of the
  double is the product of their ranks.

## References

* A. Klimyk, K. Schmüdgen, *Quantum Groups and Their Representations*, Springer, 1997, §8.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti.SkewHopfPairing.Double

/-! ### The bialgebra structure -/

noncomputable section Bialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] {φ : SkewHopfPairing R A B}

/-- The double of a skew-Hopf pairing is a bialgebra. Its comultiplication and counit extend those
of `A` and `B`. -/
instance instBialgebra : Bialgebra R (Double φ) :=
  .ofAlgHom
    (lift ((Algebra.TensorProduct.map includeA includeA).comp (Bialgebra.comulAlgHom R A))
      ((Algebra.TensorProduct.map includeB includeB).comp (Bialgebra.comulAlgHom R B))
      (isCompatible_includeA_includeB.map_comp_comul isCompatible_includeA_includeB))
    (lift (Bialgebra.counitAlgHom R A) (Bialgebra.counitAlgHom R B) isCompatible_counitAlgHom)
    -- `by exact` elaborates the proofs outside the exposed body, where private imports are visible.
    (by
      exact algHom_ext
        (AlgHom.coassoc_comp_of_comul _ fun a ↦ by simp)
        (AlgHom.coassoc_comp_of_comul _ fun b ↦ by simp))
    (by
      exact algHom_ext
        (AlgHom.map_counit_id_comp_of_comul _ (fun a ↦ by simp) fun a ↦ by simp)
        (AlgHom.map_counit_id_comp_of_comul _ (fun b ↦ by simp) fun b ↦ by simp))
    (by
      exact algHom_ext
        (AlgHom.map_id_counit_comp_of_comul _ (fun a ↦ by simp) fun a ↦ by simp)
        (AlgHom.map_id_counit_comp_of_comul _ (fun b ↦ by simp) fun b ↦ by simp))

/-- The comultiplication of the double is the algebra map given by its universal property. -/
private theorem comul_eq_lift (x : Double φ) :
    comul (R := R) x =
      lift ((Algebra.TensorProduct.map includeA includeA).comp (Bialgebra.comulAlgHom R A))
        ((Algebra.TensorProduct.map includeB includeB).comp (Bialgebra.comulAlgHom R B))
        (isCompatible_includeA_includeB.map_comp_comul isCompatible_includeA_includeB) x :=
  rfl

/-- The counit of the double is the algebra map given by its universal property. -/
private theorem counit_eq_lift (x : Double φ) :
    counit (R := R) x = lift (Bialgebra.counitAlgHom R A) (Bialgebra.counitAlgHom R B)
      isCompatible_counitAlgHom x :=
  rfl

/-- The comultiplication of the double restricts to that of `A`. -/
@[simp]
theorem comul_includeA (a : A) :
    comul (R := R) (includeA (φ := φ) a) =
      TensorProduct.map includeA.toLinearMap includeA.toLinearMap (comul a) := by
  rw [comul_eq_lift, lift_includeA, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Algebra.TensorProduct.map_apply_eq_map]

/-- The comultiplication of the double restricts to that of `B`. -/
@[simp]
theorem comul_includeB (b : B) :
    comul (R := R) (includeB (φ := φ) b) =
      TensorProduct.map includeB.toLinearMap includeB.toLinearMap (comul b) := by
  rw [comul_eq_lift, lift_includeB, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Algebra.TensorProduct.map_apply_eq_map]

/-- The counit of the double restricts to that of `A`. -/
@[simp]
theorem counit_includeA (a : A) : counit (R := R) (includeA (φ := φ) a) = counit a := by
  rw [counit_eq_lift, lift_includeA, Bialgebra.counitAlgHom_apply]

/-- The counit of the double restricts to that of `B`. -/
@[simp]
theorem counit_includeB (b : B) : counit (R := R) (includeB (φ := φ) b) = counit b := by
  rw [counit_eq_lift, lift_includeB, Bialgebra.counitAlgHom_apply]

/-- The inclusion of `A` in the double, as a morphism of bialgebras. -/
def includeABialgHom : A →ₐc[R] Double φ :=
  .ofAlgHom includeA (AlgHom.ext counit_includeA) (AlgHom.ext fun a ↦ (comul_includeA a).symm)

@[simp]
theorem includeABialgHom_apply (a : A) : (includeABialgHom a : Double φ) = includeA a :=
  (rfl)

/-- The algebra map underlying `includeABialgHom` is `includeA`. -/
@[simp]
theorem coe_includeABialgHom :
    ((includeABialgHom : A →ₐc[R] Double φ) : A →ₐ[R] Double φ) = includeA :=
  (rfl)

/-- The inclusion of `B` in the double, as a morphism of bialgebras. -/
def includeBBialgHom : B →ₐc[R] Double φ :=
  .ofAlgHom includeB (AlgHom.ext counit_includeB) (AlgHom.ext fun b ↦ (comul_includeB b).symm)

@[simp]
theorem includeBBialgHom_apply (b : B) : (includeBBialgHom b : Double φ) = includeB b :=
  (rfl)

/-- The algebra map underlying `includeBBialgHom` is `includeB`. -/
@[simp]
theorem coe_includeBBialgHom :
    ((includeBBialgHom : B →ₐc[R] Double φ) : B →ₐ[R] Double φ) = includeB :=
  (rfl)

/-- The counit of the double is `ε(a ⊗ b) = ε(a) ε(b)`. -/
@[simp]
theorem counit_pure (a : A) (b : B) :
    counit (R := R) (pure (φ := φ) a b) = counit a * counit b := by
  rw [← includeA_mul_includeB, Bialgebra.counit_mul, counit_includeA, counit_includeB]

/-- The comultiplication of the double is `Δ(a ⊗ b) = Σ (a₁ ⊗ b₁) ⊗ (a₂ ⊗ b₂)`, in any
representations of `Δ a` and `Δ b`. -/
theorem comul_pure {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    comul (R := R) (pure (φ := φ) a b) = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      pure (ra.left i) (rb.left j) ⊗ₜ[R] pure (ra.right i) (rb.right j) := by
  rw [← includeA_mul_includeB, Bialgebra.comul_mul, comul_includeA, comul_includeB, ← ra.eq,
    ← rb.eq]
  simp [map_sum, Finset.sum_mul_sum]

variable (φ) in
/-- The underlying coalgebra of the double is the tensor product coalgebra `A ⊗ B`. -/
def coalgEquivTensor : Double φ ≃ₗc[R] A ⊗[R] B where
  __ := linearEquivTensor φ
  counit_comp := by
    ext a b
    simp [mul_comm]
  map_comp_comul := by
    ext a b
    simp [comul_pure (ℛ R a) (ℛ R b), ← ((ℛ R a).tmul (ℛ R b)).eq, map_sum, Finset.sum_product]

@[simp]
theorem coalgEquivTensor_apply (x : Double φ) :
    coalgEquivTensor φ x = linearEquivTensor φ x :=
  (rfl)

@[simp]
theorem coalgEquivTensor_symm_apply (x : A ⊗[R] B) :
    (coalgEquivTensor φ).symm x = (linearEquivTensor φ).symm x :=
  (rfl)

end Bialgebra

/-! ### The antipode -/

noncomputable section HopfAlgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [Semiring B]
  [HopfAlgebra R B] {φ : SkewHopfPairing R A B}

open _root_.HopfAlgebra WithConv

private theorem convMul_id_eq_one {S : Double φ →ₗ[R] Double φ}
    (hS : ∀ a b, S (pure a b) = includeB (antipode R b) * includeA (antipode R a)) :
    toConv S * toConv LinearMap.id = 1 := by
  refine WithConv.ext <| lhom_ext fun a b ↦ ?_
  rw [LinearMap.convMul_apply, comul_pure (ℛ R a) (ℛ R b), Finset.sum_comm]
  -- The sum is `Σ (1 ⊗ S b₁)(S(a₁) a₂ ⊗ 1)(1 ⊗ b₂)`: cancel the leg of `a`, then that of `b`.
  have h (j) : ∑ i ∈ (ℛ R a).index, S (pure ((ℛ R a).left i) ((ℛ R b).left j)) *
      pure ((ℛ R a).right i) ((ℛ R b).right j) =
        counit (R := R) a • includeB (antipode R ((ℛ R b).left j) * (ℛ R b).right j) := by
    rw [map_mul, ← mul_one (includeB (antipode R _)), ← map_one (includeA (φ := φ)),
      ← smul_mul_assoc, ← mul_smul_comm, ← map_smul, ← sum_antipode_mul_eq_smul (ℛ R a)]
    simp only [hS]
    simp only [← includeA_mul_includeB, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, h,
    ← Finset.smul_sum]
  rw [← map_sum, sum_antipode_mul_eq_smul]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul]

private theorem id_convMul_eq_one {S : Double φ →ₗ[R] Double φ}
    (hS : ∀ a b, S (pure a b) = includeB (antipode R b) * includeA (antipode R a)) :
    toConv LinearMap.id * toConv S = 1 := by
  refine WithConv.ext <| lhom_ext fun a b ↦ ?_
  rw [LinearMap.convMul_apply, comul_pure (ℛ R a) (ℛ R b)]
  -- The sum is `Σ (a₁ ⊗ 1)(1 ⊗ b₁ S(b₂))(S(a₂) ⊗ 1)`: cancel the leg of `b`, then that of `a`.
  have h (i) : ∑ j ∈ (ℛ R b).index, pure ((ℛ R a).left i) ((ℛ R b).left j) *
      S (pure ((ℛ R a).right i) ((ℛ R b).right j)) =
        counit (R := R) b • includeA ((ℛ R a).left i * antipode R ((ℛ R a).right i)) := by
    rw [map_mul, ← mul_one (includeA ((ℛ R a).left i)), ← map_one (includeB (φ := φ)),
      ← smul_mul_assoc, ← mul_smul_comm, ← map_smul, ← sum_mul_antipode_eq_smul (ℛ R b)]
    simp only [hS]
    simp only [← includeA_mul_includeB, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, h,
    ← Finset.smul_sum]
  rw [← map_sum, sum_mul_antipode_eq_smul]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

/-- The double of a skew-Hopf pairing of Hopf algebras is a Hopf algebra, with antipode
`S(a ⊗ b) = (1 ⊗ S b)(S a ⊗ 1)`. -/
instance instHopfAlgebra : HopfAlgebra R (Double φ) :=
  .ofConvInverse
    (TensorProduct.lift ((LinearMap.mul R (Double φ)).flip.compl₁₂
      (includeA.toLinearMap ∘ₗ antipode R) (includeB.toLinearMap ∘ₗ antipode R)) ∘ₗ
        (linearEquivTensor φ).toLinearMap)
    -- `by exact` keeps the private lemmas out of the exposed body of the instance.
    (by exact convMul_id_eq_one fun a b ↦ by simp)
    (by exact id_convMul_eq_one fun a b ↦ by simp)

/-- The antipode of the double is `S(a ⊗ b) = (1 ⊗ S b)(S a ⊗ 1)`. -/
@[simp]
theorem antipode_pure (a : A) (b : B) :
    antipode R (pure (φ := φ) a b) = includeB (antipode R b) * includeA (antipode R a) := by
  simp [antipode]

/-- The antipode of the double restricts to that of `A`. -/
@[simp]
theorem antipode_includeA (a : A) :
    antipode R (includeA (φ := φ) a) = includeA (antipode R a) := by
  simp [includeA_eq_pure a]

/-- The antipode of the double restricts to that of `B`. -/
@[simp]
theorem antipode_includeB (b : B) :
    antipode R (includeB (φ := φ) b) = includeB (antipode R b) := by
  simp [includeB_eq_pure b]

end HopfAlgebra

/-! ### The rank -/

section Rank

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] (φ : SkewHopfPairing R A B)

instance [Module.Finite R A] [Module.Finite R B] : Module.Finite R (Double φ) :=
  .equiv (linearEquivTensor φ).symm

instance [Module.Projective R A] [Module.Projective R B] : Module.Projective R (Double φ) :=
  .of_equiv (linearEquivTensor φ).symm

instance [Module.Free R A] [Module.Free R B] : Module.Free R (Double φ) :=
  .of_equiv (linearEquivTensor φ).symm

/-- If `A` and `B` are free, the rank of the double is the product of their ranks. -/
theorem finrank_eq [Module.Free R A] [Module.Free R B] :
    Module.finrank R (Double φ) = Module.finrank R A * Module.finrank R B := by
  cases subsingleton_or_nontrivial R
  · simp only [Module.finrank_subsingleton, mul_one]
  rw [(linearEquivTensor φ).finrank_eq, Module.finrank_tensorProduct]

end Rank

end TauCeti.SkewHopfPairing.Double
