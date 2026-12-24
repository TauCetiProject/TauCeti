/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.Bialgebra.RMatrix

/-!
# The braiding of bialgebra modules defined by an R-matrix

Let `R = Σ aᵢ ⊗ bᵢ` be an R-matrix of a bialgebra `H` over a commutative semiring `k`
(`TauCeti.RMatrix`). For `H`-modules `M` and `N`, the map `M ⊗ N → N ⊗ M`,
`m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m`, is the flip after the action of `R`. It is `H`-linear for the
coproduct actions because `Δᵒᵖ(h) R = R Δ(h)`, and it is invertible, with inverse the action
of `R⁻¹` after the flip. These maps are natural in both modules and satisfy the two hexagon
identities: the identity for `M ⊗ (N ⊗ P)` is `(id ⊗ Δ) R = R₁₃ R₁₂`, and the identity for
`(M ⊗ N) ⊗ P` is `(Δ ⊗ id) R = R₁₃ R₂₃`. No finiteness and no antipode are needed.

These are the components of the braiding on the monoidal category of all `H`-modules, installed
in `TauCeti.Algebra.Category.HopfModuleCat.Braided`.

## Main definitions

* `TauCeti.BialgebraModule.braiding r M N`: the `H`-linear equivalence
  `Tensor k H M N ≃ₗ[H] Tensor k H N M` defined by the R-matrix `r`.

## Main statements

* `TauCeti.BialgebraModule.tensorEquiv_braiding`, `tensorEquiv_braiding_symm`: the braiding and
  its inverse on the underlying tensor products, as the flip after the action of `R` and the
  action of `R⁻¹` after the flip.
* `TauCeti.BialgebraModule.braiding_tmul`: on pure tensors, `m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m`.
* `TauCeti.BialgebraModule.braiding_tensorMap`: naturality.
* `TauCeti.BialgebraModule.braiding_hexagon_forward`, `braiding_hexagon_reverse`: the hexagon
  identities.
* `TauCeti.BialgebraModule.braiding_ofIsCocomm_tmul`: the R-matrix `1` of a cocommutative
  bialgebra gives the flip `m ⊗ n ↦ n ⊗ m`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII
  and Section XIII.1.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

open _root_.Algebra.TensorProduct

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] (r : RMatrix k H)

section Braiding

variable (M N : Type*)
  [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]

/-- The flip after the action of `R` is `H`-linear for the coproduct actions. -/
private theorem comm_tensorPairAction_R_smul (h : H) (x : M ⊗[k] N) :
    TensorProduct.comm k M N (tensorPairAction k M N (r.R : H ⊗[k] H) (tensorAction k H M N h x)) =
      tensorAction k H N M h
        (TensorProduct.comm k M N (tensorPairAction k M N (r.R : H ⊗[k] H) x)) := by
  have e := congrArg (fun t => tensorPairAction k M N t x) (r.comm_comul_mul h)
  simp only [map_mul, mul_apply_eq_comp, Bialgebra.comulAlgHom_apply] at e
  rw [tensorAction_apply, tensorAction_apply, ← e, comm_tensorPairAction]
  nth_rw 1 [← Algebra.TensorProduct.comm_symm]
  rw [AlgEquiv.symm_apply_apply]

/-- The braiding `M ⊗ N ≃ N ⊗ M` defined by an R-matrix `R = Σ aᵢ ⊗ bᵢ`:
`m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m`, the flip after the action of `R`. Its inverse is the action of `R⁻¹`
after the flip. -/
def braiding : Tensor k H M N ≃ₗ[H] Tensor k H N M where
  __ := (tensorEquiv k H M N).trans <|
    (LinearMap.GeneralLinearGroup.toLinearEquiv
      (Units.map (tensorPairAction k M N).toMonoidHom r.R)).trans <|
      (TensorProduct.comm k M N).trans (tensorEquiv k H N M).symm
  map_smul' h x := by
    apply (tensorEquiv k H N M).injective
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, tensorEquiv_smul, RingHom.id_apply]
    exact comm_tensorPairAction_R_smul r M N h _

variable {M N}

/-- On the underlying tensor products, the braiding is the flip after the action of `R`. -/
@[simp]
theorem tensorEquiv_braiding (x : Tensor k H M N) :
    tensorEquiv k H N M (braiding r M N x) =
      TensorProduct.comm k M N (tensorPairAction k M N (r.R : H ⊗[k] H) (tensorEquiv k H M N x)) :=
  LinearEquiv.apply_symm_apply _ _

/-- On the underlying tensor products, the inverse braiding is the action of `R⁻¹` after the
flip. -/
@[simp]
theorem tensorEquiv_braiding_symm (y : Tensor k H N M) :
    tensorEquiv k H M N ((braiding r M N).symm y) =
      tensorPairAction k M N (↑r.R⁻¹ : H ⊗[k] H)
        (TensorProduct.comm k N M (tensorEquiv k H N M y)) :=
  LinearEquiv.apply_symm_apply _ _

/-- For `R = Σ aᵢ ⊗ bᵢ`, the braiding sends `m ⊗ n` to `Σ bᵢ • n ⊗ aᵢ • m`. -/
theorem braiding_tmul (m : M) (n : N) :
    braiding r M N (tmul k H m n) =
      (tensorEquiv k H N M).symm
        (TensorProduct.map ((LinearMap.toSpanSingleton H N n).restrictScalars k)
          ((LinearMap.toSpanSingleton H M m).restrictScalars k)
          (Algebra.TensorProduct.comm k H H r.R)) := by
  rw [LinearEquiv.eq_symm_apply, tensorEquiv_braiding, tensorEquiv_tmul]
  induction (r.R : H ⊗[k] H) using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b => simp

/-- The braiding is natural: `(g ⊗ f) ∘ c_{M,N} = c_{M',N'} ∘ (f ⊗ g)`. -/
theorem braiding_tensorMap {M' N' : Type*}
    [AddCommMonoid M'] [Module k M'] [Module H M'] [IsScalarTower k H M']
    [AddCommMonoid N'] [Module k N'] [Module H N'] [IsScalarTower k H N']
    (f : M →ₗ[H] M') (g : N →ₗ[H] N') (x : Tensor k H M N) :
    tensorMap k H g f (braiding r M N x) = braiding r M' N' (tensorMap k H f g x) := by
  apply (tensorEquiv k H N' M').injective
  simp only [tensorEquiv_tensorMap, tensorEquiv_braiding, ← tensorPairAction_natural,
    TensorProduct.map_comm]

end Braiding

section Hexagon

/-! To check the hexagon identities, both sides are transported to the native threefold tensor
products, where the coproduct actions become actions of elements of `H ⊗[k] (H ⊗[k] H)` or
`(H ⊗[k] H) ⊗[k] H` on pure tensors. The identities `(id ⊗ Δ) R = R₁₃ R₁₂` and
`(Δ ⊗ id) R = R₁₃ R₂₃` then reduce them to the leg-action identities
`assoc_comm_map_mul_map` and `assoc_symm_comm_map_mul_map`, which are bilinear in two copies of
`R`. The transport uses `congr_tensorEquiv_assoc` and `congr_tensorEquiv_tensorMap_lTensor`. -/

variable {M N P : Type*}
  [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]
  [AddCommMonoid P] [Module k P] [Module H P] [IsScalarTower k H P]

/-- The linear map `id ⊗ Δ` agrees with the algebra map `map id Δ` of `RMatrix.comul_right`. -/
private theorem lTensor_comul_apply (t : H ⊗[k] H) :
    (Coalgebra.comul (R := k) (A := H)).lTensor H t =
      map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) t := by
  rw [← AlgHom.toLinearMap_apply, toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    AlgHom.toLinearMap_id, Bialgebra.toLinearMap_comulAlgHom, LinearMap.lTensor_def]

/-- The linear map `Δ ⊗ id` agrees with the algebra map `map Δ id` of `RMatrix.comul_left`. -/
private theorem rTensor_comul_apply (t : H ⊗[k] H) :
    (Coalgebra.comul (R := k) (A := H)).rTensor H t =
      map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) t := by
  rw [← AlgHom.toLinearMap_apply, toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    AlgHom.toLinearMap_id, Bialgebra.toLinearMap_comulAlgHom, LinearMap.rTensor_def]

/-- The forward hexagon identity
`α_{N,P,M} ∘ c_{M,N⊗P} ∘ α_{M,N,P} = (id_N ⊗ c_{M,P}) ∘ α_{N,M,P} ∘ (c_{M,N} ⊗ id_P)`,
a consequence of `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
theorem braiding_hexagon_forward (x : Tensor k H (Tensor k H M N) P) :
    assoc k H N P M (braiding r M (Tensor k H N P) (assoc k H M N P x)) =
      tensorMap k H LinearMap.id (braiding r M P).toLinearMap
        (assoc k H N M P (tensorMap k H (braiding r M N).toLinearMap LinearMap.id x)) := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul y p =>
    induction y using Tensor.inductionOn with
    | hadd y z hy hz => simp only [add_tmul, map_add, hy, hz]
    | htmul m n =>
      apply (tensorEquiv k H N (Tensor k H P M)).injective
      apply (TensorProduct.congr (LinearEquiv.refl k N) (tensorEquiv k H P M)).injective
      rw [congr_tensorEquiv_assoc, congr_tensorEquiv_tensorMap_lTensor k H _
          ((TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P (r.R : H ⊗[k] H))
          (tensorEquiv_braiding r),
        congr_tensorEquiv_assoc, congr_tensorEquiv_tensorMap_rTensor k H _
          ((TensorProduct.comm k M N).toLinearMap ∘ₗ tensorPairAction k M N (r.R : H ⊗[k] H))
          (tensorEquiv_braiding r),
        tensorEquiv_braiding, assoc_tmul, tensorEquiv_tmul]
      have hc (z : M ⊗[k] Tensor k H N P) :
          TensorProduct.congr (tensorEquiv k H N P) (LinearEquiv.refl k M)
              (TensorProduct.comm k M (Tensor k H N P) z) =
            TensorProduct.comm k M (N ⊗[k] P)
              (TensorProduct.congr (LinearEquiv.refl k M) (tensorEquiv k H N P) z) :=
        TensorProduct.map_comm _ _ z
      rw [hc, tensorPairAction_right, lTensor_comul_apply, r.comul_right, assoc_comm_map_mul_map]
      simp

/-- The reverse hexagon identity
`α_{P,M,N}⁻¹ ∘ c_{M⊗N,P} ∘ α_{M,N,P}⁻¹ = (c_{M,P} ⊗ id_N) ∘ α_{M,P,N}⁻¹ ∘ (id_M ⊗ c_{N,P})`,
a consequence of `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
theorem braiding_hexagon_reverse (x : Tensor k H M (Tensor k H N P)) :
    (assoc k H P M N).symm (braiding r (Tensor k H M N) P ((assoc k H M N P).symm x)) =
      tensorMap k H (braiding r M P).toLinearMap LinearMap.id
        ((assoc k H M P N).symm (tensorMap k H LinearMap.id (braiding r N P).toLinearMap x)) := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul m y =>
    induction y using Tensor.inductionOn with
    | hadd y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | htmul n p =>
      apply (tensorEquiv k H (Tensor k H P M) N).injective
      apply (TensorProduct.congr (tensorEquiv k H P M) (LinearEquiv.refl k N)).injective
      rw [congr_tensorEquiv_assoc_symm, congr_tensorEquiv_tensorMap_rTensor k H _
          ((TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P (r.R : H ⊗[k] H))
          (tensorEquiv_braiding r),
        congr_tensorEquiv_assoc_symm, congr_tensorEquiv_tensorMap_lTensor k H _
          ((TensorProduct.comm k N P).toLinearMap ∘ₗ tensorPairAction k N P (r.R : H ⊗[k] H))
          (tensorEquiv_braiding r),
        tensorEquiv_braiding, assoc_symm_tmul, tensorEquiv_tmul]
      have hc (z : Tensor k H M N ⊗[k] P) :
          TensorProduct.congr (LinearEquiv.refl k P) (tensorEquiv k H M N)
              (TensorProduct.comm k (Tensor k H M N) P z) =
            TensorProduct.comm k (M ⊗[k] N) P
              (TensorProduct.congr (tensorEquiv k H M N) (LinearEquiv.refl k P) z) :=
        TensorProduct.map_comm _ _ z
      have hl := assoc_tensorPairAction_left k H M N P m n p (r.R : H ⊗[k] H)
      rw [← LinearEquiv.eq_symm_apply] at hl
      rw [hc, hl, TensorProduct.map_map_assoc, LinearEquiv.symm_apply_apply, rTensor_comul_apply,
        r.comul_left, assoc_symm_comm_map_mul_map]
      simp

end Hexagon

section Cocomm

variable {M N : Type*}
  [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]


/-- The R-matrix `1` of a cocommutative bialgebra gives the flip `m ⊗ n ↦ n ⊗ m`. -/
@[simp]
theorem braiding_ofIsCocomm_tmul [Coalgebra.IsCocomm k H] (m : M) (n : N) :
    braiding (RMatrix.ofIsCocomm k H) M N (tmul k H m n) = tmul k H n m := by
  apply (tensorEquiv k H N M).injective
  simp [Algebra.TensorProduct.one_def]

end Cocomm

end TauCeti.BialgebraModule
