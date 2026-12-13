/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Algebra

/-!
# Base change of the finite dual

The finite dual of a finite projective bialgebra commutes with extension of scalars. More
precisely, for a map of commutative semirings `k → K` and a finite projective `k`-bialgebra `H`,
there is a canonical `K`-bialgebra equivalence

```text
K ⊗[k] ConvolutionDual k H ≃ₐc[K] ConvolutionDual K (K ⊗[k] H).
```

On pure tensors this sends `a ⊗ φ` to the functional taking `b ⊗ x` to
`a * b * algebraMap k K (φ x)`. This is the affine algebraic base-change square needed to
transport Cartier duality for finite locally free commutative group schemes over a general base.

## Main declarations

* `TauCeti.ConvolutionDual.baseChangeBialgEquiv`: finite dualization commutes with extension of
  scalars.
* `TauCeti.ConvolutionDual.baseChangeBialgEquiv_tmul_apply_tmul`: the equivalence's value on pure
  tensors.
* `TauCeti.ConvolutionDual.baseChangeBialgEquiv_naturality`: compatibility with finite-dual maps.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConvolutionDual

universe u v w x

variable {k : Type u} {K : Type v} {H : Type w}
variable [CommSemiring k] [CommSemiring K] [Algebra k K]
variable [Semiring H] [Bialgebra k H]

variable [Module.Finite k H] [Module.Projective k H]

private theorem dualDistribEquiv_ext
    {w z : ConvolutionDual K (K ⊗[k] H) ⊗[K] ConvolutionDual K (K ⊗[k] H)}
    (h : ∀ x y : H,
      dualDistribEquiv K (K ⊗[k] H) w ((1 ⊗ₜ[k] x) ⊗ₜ[K] (1 ⊗ₜ[k] y)) =
        dualDistribEquiv K (K ⊗[k] H) z ((1 ⊗ₜ[k] x) ⊗ₜ[K] (1 ⊗ₜ[k] y))) :
    w = z := by
  apply (dualDistribEquiv K (K ⊗[k] H)).injective
  ext x y
  exact h x y

/-- The base-change algebra equivalence preserves the finite-dual counit. -/
private theorem baseChangeAlgEquiv_counit_comp :
    (Bialgebra.counitAlgHom K (ConvolutionDual K (K ⊗[k] H))).comp
        (baseChangeAlgEquiv k K H).toAlgHom =
      Bialgebra.counitAlgHom K (K ⊗[k] ConvolutionDual k H) := by
  apply AlgHom.ext (R := K) (A := K ⊗[k] ConvolutionDual k H) (B := K)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a φ =>
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply]
      rw [AlgEquiv.coe_toAlgHom, ConvolutionDual.counit_apply,
        Algebra.TensorProduct.one_def, baseChangeAlgEquiv_tmul_apply_tmul]
      simp only [TensorProduct.counit_tmul, ConvolutionDual.counit_apply,
        CommSemiring.counit_apply, Algebra.smul_def, mul_one, mul_comm]

/-- The base-change algebra equivalence preserves the finite-dual comultiplication. -/
private theorem baseChangeAlgEquiv_map_comp_comul :
    (Algebra.TensorProduct.map
        (baseChangeAlgEquiv k K H).toAlgHom
        (baseChangeAlgEquiv k K H).toAlgHom).comp
        (Bialgebra.comulAlgHom K (K ⊗[k] ConvolutionDual k H)) =
      (Bialgebra.comulAlgHom K (ConvolutionDual K (K ⊗[k] H))).comp
        (baseChangeAlgEquiv k K H).toAlgHom := by
  apply AlgHom.ext (R := K) (A := K ⊗[k] ConvolutionDual k H)
    (B := ConvolutionDual K (K ⊗[k] H) ⊗[K] ConvolutionDual K (K ⊗[k] H))
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a φ =>
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      apply dualDistribEquiv_ext
      intro x y
      rw [ConvolutionDual.dualDistribEquiv_comul_apply]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv_tmul_apply_tmul]
      rw [← ConvolutionDual.dualDistribEquiv_comul_apply k H φ x y]
      simp only [TensorProduct.comul_tmul]
      have comul_self : Coalgebra.comul (R := K) a = a ⊗ₜ[K] 1 :=
        calc
          Coalgebra.comul (R := K) a = 1 ⊗ₜ[K] a := CommSemiring.comul_apply K a
          _ = 1 ⊗ₜ[K] (a • (1 : K)) := by rw [smul_eq_mul, mul_one]
          _ = (a • (1 : K)) ⊗ₜ[K] 1 := TensorProduct.tmul_smul _ _ _
          _ = a ⊗ₜ[K] 1 := by
            rw [smul_eq_mul, mul_one]
      generalize Coalgebra.comul (R := k) (A := ConvolutionDual k H) φ = q
      induction q using TensorProduct.inductionOn with
      | add q r hq hr =>
          simp only [TensorProduct.tmul_add, map_add, hq, hr,
            LinearMap.add_apply, mul_add]
      | tmul ψ χ =>
          simp only [comul_self,
            TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
            Algebra.TensorProduct.map_tmul,
            ConvolutionDual.dualDistribEquiv_tmul_apply,
            AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv_tmul_apply_tmul, map_mul]
          ring

/-- Finite dualization commutes with extension of scalars for finite projective bialgebras. -/
noncomputable def baseChangeBialgEquiv (k : Type u) (K : Type v) (H : Type w)
    [CommSemiring k] [CommSemiring K] [Algebra k K]
    [Semiring H] [Bialgebra k H]
    [Module.Finite k H] [Module.Projective k H] :
    K ⊗[k] ConvolutionDual k H ≃ₐc[K] ConvolutionDual K (K ⊗[k] H) :=
  BialgEquiv.ofAlgEquiv
    (R := K) (A := K ⊗[k] ConvolutionDual k H)
    (B := ConvolutionDual K (K ⊗[k] H))
    (baseChangeAlgEquiv k K H)
    baseChangeAlgEquiv_counit_comp baseChangeAlgEquiv_map_comp_comul

/-- The algebra equivalence underlying finite-dual base change is the coalgebra-level
convolution-dual comparison. -/
@[simp]
theorem baseChangeBialgEquiv_toAlgEquiv :
    (baseChangeBialgEquiv k K H).toAlgEquiv = baseChangeAlgEquiv k K H := (rfl)

/-- The base-change equivalence evaluates pure tensors by scalar-extended evaluation. -/
@[simp, grind =]
theorem baseChangeBialgEquiv_tmul_apply_tmul (a b : K)
    (φ : ConvolutionDual k H) (x : H) :
    (baseChangeBialgEquiv k K H (a ⊗ₜ[k] φ)).ofConv
        (b ⊗ₜ[k] x) = a * b * algebraMap k K (φ.ofConv x) := by
  rw [baseChangeBialgEquiv, BialgEquiv.ofAlgEquiv_apply]
  exact baseChangeAlgEquiv_tmul_apply_tmul a b φ x

/-- The finite-dual base-change equivalence is natural in finite projective bialgebras. -/
theorem baseChangeBialgEquiv_naturality {H' : Type x} [Semiring H'] [Bialgebra k H']
    [Module.Finite k H'] [Module.Projective k H'] (f : H →ₐc[k] H') :
    (map K (Bialgebra.TensorProduct.map (BialgHom.id K K) f)).comp
        (baseChangeBialgEquiv k K H').toBialgHom =
      (baseChangeBialgEquiv k K H).toBialgHom.comp
        (Bialgebra.TensorProduct.map (BialgHom.id K K) (map k f)) := by
  apply BialgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a φ =>
      apply WithConv.ext
      refine TensorProduct.AlgebraTensorModule.ext fun b x => ?_
      simp

end TauCeti.ConvolutionDual
