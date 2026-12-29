/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.Bialgebra.RMatrix

import TauCeti.RingTheory.TensorProduct.Maps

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

The double braiding `c_{N,M} ∘ c_{M,N}` is the action of the monodromy `R₂₁ R`. So the braiding of
the reversed R-matrix `R₂₁⁻¹` is `c_{N,M}⁻¹`, and the braiding of a triangular R-matrix, one with
`R₂₁ R = 1`, is symmetric. An R-matrix whose double braiding fixes `1 ⊗ 1` in the regular module
is triangular.

Conversely, these properties characterise R-matrices on the regular module `H`. An element `t` of
`H ⊗[k] H` can be read off from its action on `1 ⊗ 1`, so if the flips after the action of `t` on
tensor products of copies of `H` are `H`-linear and invertible and satisfy the hexagon identities,
then `t` is an R-matrix (`TauCeti.RMatrix.ofFlip`).

## Main definitions

* `TauCeti.BialgebraModule.braiding r M N`: the `H`-linear equivalence
  `Tensor k H M N ≃ₗ[H] Tensor k H N M` defined by the R-matrix `r`.
* `TauCeti.BialgebraModule.flipCoord k e`: for a copy `A` of the regular module, the element
  `Σ aᵢ ⊗ bᵢ` of `H ⊗[k] H` attached to `Σ bᵢ • 1 ⊗ aᵢ • 1` in `A ⊗ A`.
* `TauCeti.RMatrix.ofFlip`: the R-matrix given by an element of `H ⊗[k] H` whose flips on the
  regular module are `H`-linear, invertible and satisfy the hexagon identities.

## Main statements

* `TauCeti.BialgebraModule.tensorEquiv_braiding`, `tensorEquiv_braiding_symm`: the braiding and
  its inverse on the underlying tensor products, as the flip after the action of `R` and the
  action of `R⁻¹` after the flip.
* `TauCeti.BialgebraModule.braiding_tmul`: on pure tensors, `m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m`.
* `TauCeti.BialgebraModule.braiding_tensorMap`: naturality.
* `TauCeti.BialgebraModule.braiding_hexagon_forward`, `braiding_hexagon_reverse`: the hexagon
  identities.
* `TauCeti.BialgebraModule.hexagon_forward_tmul_iff`, `hexagon_reverse_tmul_iff`: for the flips
  after the action of any `t`, the hexagon identities on pure tensors in terms of `(id ⊗ Δ) t` and
  `(Δ ⊗ id) t`.
* `TauCeti.BialgebraModule.tensorEquiv_tensorMap_eq_flipCoord`: images of an element of `A ⊗ A`
  under maps out of the regular module, as flips after the action of its `flipCoord`.
* `TauCeti.BialgebraModule.tensorEquiv_braiding_braiding`: the double braiding is the action of
  `R₂₁ R`.
* `TauCeti.BialgebraModule.braiding_reverse`: the braiding of `R₂₁⁻¹` is `c_{N,M}⁻¹`.
* `TauCeti.RMatrix.IsTriangular.braiding_symm`: for triangular `R`, `c_{M,N}⁻¹ = c_{N,M}`.
* `TauCeti.RMatrix.isTriangular_of_braiding_braiding_tmul`: `R` is triangular if its double braiding
  fixes `1 ⊗ 1` in the regular module.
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
  exact congrArg (fun t => tensorPairAction k N M t _)
    ((Algebra.TensorProduct.comm k H H).symm_apply_apply _)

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
`(H ⊗[k] H) ⊗[k] H` on pure tensors. For flips after the action of an arbitrary `t : H ⊗[k] H`, the
two hexagon identities on a pure tensor compare the actions of `(id ⊗ Δ) t` and `t₁₃ t₁₂`, and of
`(Δ ⊗ id) t` and `t₁₃ t₂₃`; the leg-action identities `assoc_comm_map_mul_map` and
`assoc_symm_comm_map_mul_map` identify the second element of each pair. The transport uses
`congr_tensorEquiv_assoc` and `congr_tensorEquiv_tensorMap_lTensor`. -/

variable {M N P : Type*}
  [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]
  [AddCommMonoid P] [Module k P] [Module H P] [IsScalarTower k H P]

/-- Let `c₁ : M ⊗ (N ⊗ P) → (N ⊗ P) ⊗ M`, `c₂ : M ⊗ P → P ⊗ M` and `c₃ : M ⊗ N → N ⊗ M` be the flips
after the action of `t : H ⊗[k] H`. The forward hexagon identity holds for them on `(m ⊗ n) ⊗ p`
exactly when `(id ⊗ Δ) t` and `t₁₃ t₁₂` act in the same way on `m ⊗ (n ⊗ p)`. -/
theorem hexagon_forward_tmul_iff {t : H ⊗[k] H}
    {c₁ : Tensor k H M (Tensor k H N P) →ₗ[H] Tensor k H (Tensor k H N P) M}
    {c₂ : Tensor k H M P →ₗ[H] Tensor k H P M} {c₃ : Tensor k H M N →ₗ[H] Tensor k H N M}
    (h₁ : ∀ x, tensorEquiv k H (Tensor k H N P) M (c₁ x) = TensorProduct.comm k M (Tensor k H N P)
      (tensorPairAction k M (Tensor k H N P) t (tensorEquiv k H M (Tensor k H N P) x)))
    (h₂ : ∀ x, tensorEquiv k H P M (c₂ x) =
      TensorProduct.comm k M P (tensorPairAction k M P t (tensorEquiv k H M P x)))
    (h₃ : ∀ x, tensorEquiv k H N M (c₃ x) =
      TensorProduct.comm k M N (tensorPairAction k M N t (tensorEquiv k H M N x)))
    (m : M) (n : N) (p : P) :
    assoc k H N P M (c₁ (assoc k H M N P (tmul k H (tmul k H m n) p))) =
        tensorMap k H LinearMap.id c₂
          (assoc k H N M P (tensorMap k H c₃ LinearMap.id (tmul k H (tmul k H m n) p))) ↔
      TensorProduct.map ((LinearMap.toSpanSingleton H M m).restrictScalars k)
          (TensorProduct.map ((LinearMap.toSpanSingleton H N n).restrictScalars k)
            ((LinearMap.toSpanSingleton H P p).restrictScalars k))
          (map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) t) =
        TensorProduct.map ((LinearMap.toSpanSingleton H M m).restrictScalars k)
          (TensorProduct.map ((LinearMap.toSpanSingleton H N n).restrictScalars k)
            ((LinearMap.toSpanSingleton H P p).restrictScalars k))
          (map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) t *
            map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) t) := by
  have hc (z : M ⊗[k] Tensor k H N P) :
      TensorProduct.congr (tensorEquiv k H N P) (LinearEquiv.refl k M)
          (TensorProduct.comm k M (Tensor k H N P) z) =
        TensorProduct.comm k M (N ⊗[k] P)
          (TensorProduct.congr (LinearEquiv.refl k M) (tensorEquiv k H N P) z) :=
    TensorProduct.map_comm _ _ z
  have hx : TensorProduct.congr (tensorEquiv k H M N) (LinearEquiv.refl k P)
      (tensorEquiv k H (Tensor k H M N) P (tmul k H (tmul k H m n) p)) = (m ⊗ₜ[k] n) ⊗ₜ[k] p := by
    simp
  rw [← (tensorEquiv k H N (Tensor k H P M)).injective.eq_iff,
    ← (TensorProduct.congr (LinearEquiv.refl k N) (tensorEquiv k H P M)).injective.eq_iff,
    congr_tensorEquiv_assoc, congr_tensorEquiv_tensorMap_lTensor k H _
      ((TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P t) h₂,
    congr_tensorEquiv_assoc, congr_tensorEquiv_tensorMap_rTensor k H _
      ((TensorProduct.comm k M N).toLinearMap ∘ₗ tensorPairAction k M N t) h₃,
    h₁, hx, ← assoc_comm_map_mul_map]
  simp only [assoc_tmul, tensorEquiv_tmul, hc, tensorPairAction_right,
    EmbeddingLike.apply_eq_iff_eq, ← Bialgebra.toLinearMap_comulAlgHom,
    AlgHom.lTensor_toLinearMap_apply]

/-- Let `c₁ : (M ⊗ N) ⊗ P → P ⊗ (M ⊗ N)`, `c₂ : M ⊗ P → P ⊗ M` and `c₃ : N ⊗ P → P ⊗ N` be the flips
after the action of `t : H ⊗[k] H`. The reverse hexagon identity holds for them on `m ⊗ (n ⊗ p)`
exactly when `(Δ ⊗ id) t` and `t₁₃ t₂₃` act in the same way on `(m ⊗ n) ⊗ p`. -/
theorem hexagon_reverse_tmul_iff {t : H ⊗[k] H}
    {c₁ : Tensor k H (Tensor k H M N) P →ₗ[H] Tensor k H P (Tensor k H M N)}
    {c₂ : Tensor k H M P →ₗ[H] Tensor k H P M} {c₃ : Tensor k H N P →ₗ[H] Tensor k H P N}
    (h₁ : ∀ x, tensorEquiv k H P (Tensor k H M N) (c₁ x) = TensorProduct.comm k (Tensor k H M N) P
      (tensorPairAction k (Tensor k H M N) P t (tensorEquiv k H (Tensor k H M N) P x)))
    (h₂ : ∀ x, tensorEquiv k H P M (c₂ x) =
      TensorProduct.comm k M P (tensorPairAction k M P t (tensorEquiv k H M P x)))
    (h₃ : ∀ x, tensorEquiv k H P N (c₃ x) =
      TensorProduct.comm k N P (tensorPairAction k N P t (tensorEquiv k H N P x)))
    (m : M) (n : N) (p : P) :
    (assoc k H P M N).symm (c₁ ((assoc k H M N P).symm (tmul k H m (tmul k H n p)))) =
        tensorMap k H c₂ LinearMap.id
          ((assoc k H M P N).symm (tensorMap k H LinearMap.id c₃ (tmul k H m (tmul k H n p)))) ↔
      TensorProduct.map
          (TensorProduct.map ((LinearMap.toSpanSingleton H M m).restrictScalars k)
            ((LinearMap.toSpanSingleton H N n).restrictScalars k))
          ((LinearMap.toSpanSingleton H P p).restrictScalars k)
          (map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) t) =
        TensorProduct.map
          (TensorProduct.map ((LinearMap.toSpanSingleton H M m).restrictScalars k)
            ((LinearMap.toSpanSingleton H N n).restrictScalars k))
          ((LinearMap.toSpanSingleton H P p).restrictScalars k)
          (map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) t *
            map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) t) := by
  have hc (z : Tensor k H M N ⊗[k] P) :
      TensorProduct.congr (LinearEquiv.refl k P) (tensorEquiv k H M N)
          (TensorProduct.comm k (Tensor k H M N) P z) =
        TensorProduct.comm k (M ⊗[k] N) P
          (TensorProduct.congr (tensorEquiv k H M N) (LinearEquiv.refl k P) z) :=
    TensorProduct.map_comm _ _ z
  have hx : TensorProduct.congr (LinearEquiv.refl k M) (tensorEquiv k H N P)
      (tensorEquiv k H M (Tensor k H N P) (tmul k H m (tmul k H n p))) = m ⊗ₜ[k] (n ⊗ₜ[k] p) := by
    simp
  have hl := assoc_tensorPairAction_left k H M N P m n p t
  rw [← LinearEquiv.eq_symm_apply] at hl
  rw [← (tensorEquiv k H (Tensor k H P M) N).injective.eq_iff,
    ← (TensorProduct.congr (tensorEquiv k H P M) (LinearEquiv.refl k N)).injective.eq_iff,
    congr_tensorEquiv_assoc_symm, congr_tensorEquiv_tensorMap_rTensor k H _
      ((TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P t) h₂,
    congr_tensorEquiv_assoc_symm, congr_tensorEquiv_tensorMap_lTensor k H _
      ((TensorProduct.comm k N P).toLinearMap ∘ₗ tensorPairAction k N P t) h₃,
    h₁, hx, ← assoc_symm_comm_map_mul_map]
  simp only [assoc_symm_tmul, tensorEquiv_tmul, hc, hl, TensorProduct.map_map_assoc,
    LinearEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
    ← Bialgebra.toLinearMap_comulAlgHom, AlgHom.rTensor_toLinearMap_apply]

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
      exact (hexagon_forward_tmul_iff (c₁ := (braiding r M (Tensor k H N P)).toLinearMap)
        (tensorEquiv_braiding r) (tensorEquiv_braiding r) (tensorEquiv_braiding r) m n p).2
        (congrArg _ r.comul_right)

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
      exact (hexagon_reverse_tmul_iff (c₁ := (braiding r (Tensor k H M N) P).toLinearMap)
        (tensorEquiv_braiding r) (tensorEquiv_braiding r) (tensorEquiv_braiding r) m n p).2
        (congrArg _ r.comul_left)

end Hexagon

section Regular

/-! ### Recovering the R-matrix on the regular module

Let `A` be a copy of the regular module, given by an `H`-linear equivalence `e : H ≃ A`. An element
of `H ⊗[k] H` is determined by its action on `e 1 ⊗ e 1`, so the properties of the flips after the
action of `t` on tensor products of copies of `A` are identities between elements of tensor powers
of `H`. -/

variable {A : Type*} [AddCommMonoid A] [Module k A] [Module H A] [IsScalarTower k H A]
  (e : H ≃ₗ[H] A)

/-- On a copy of the regular module, `t : H ⊗[k] H` acts on `e 1 ⊗ e 1` as `(e ⊗ e) t`. -/
theorem tensorPairAction_map_one_tmul_map_one (t : H ⊗[k] H) :
    tensorPairAction k A A t (e 1 ⊗ₜ[k] e 1) =
      TensorProduct.congr (e.restrictScalars k) (e.restrictScalars k) t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b => simp [← map_smul]

variable (k) in
/-- For `y : A ⊗ A` with `A` a copy of the regular module, the element `t = Σ aᵢ ⊗ bᵢ` of
`H ⊗[k] H` with `y = Σ bᵢ • e 1 ⊗ aᵢ • e 1`: the flip of `y` in the coordinates given by `e`. -/
def flipCoord : Tensor k H A A ≃ₗ[k] H ⊗[k] H :=
  (tensorEquiv k H A A).trans <| (TensorProduct.comm k A A).trans <|
    (TensorProduct.congr (e.restrictScalars k) (e.restrictScalars k)).symm

/-- `flipCoord k e` sends `e b ⊗ e a` to `a ⊗ b`. -/
@[simp]
theorem flipCoord_tmul (a b : H) : flipCoord k e (tmul k H (e b) (e a)) = a ⊗ₜ[k] b := by
  simp [flipCoord]

/-- `flipCoord k e y` is the element `t` for which `y` is the flip after the action of `t` on
`e 1 ⊗ e 1`. -/
theorem flipCoord_eq_iff {y : Tensor k H A A} {t : H ⊗[k] H} :
    flipCoord k e y = t ↔ tensorEquiv k H A A y =
      TensorProduct.comm k A A (tensorPairAction k A A t (e 1 ⊗ₜ[k] e 1)) := by
  rw [tensorPairAction_map_one_tmul_map_one, flipCoord, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, ← LinearEquiv.eq_symm_apply,
    TensorProduct.comm_symm]

/-- The images of `y : A ⊗ A` under tensor products of maps out of the regular module are flips
after the action of `flipCoord k e y`. -/
theorem tensorEquiv_tensorMap_eq_flipCoord {M N : Type*}
    [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
    [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]
    (f : A →ₗ[H] M) (g : A →ₗ[H] N) (y : Tensor k H A A) :
    tensorEquiv k H N M (tensorMap k H g f y) =
      TensorProduct.comm k M N
        (tensorPairAction k M N (flipCoord k e y) (f (e 1) ⊗ₜ[k] g (e 1))) := by
  rw [tensorEquiv_tensorMap, (flipCoord_eq_iff e).1 rfl, TensorProduct.map_comm,
    tensorPairAction_natural, TensorProduct.map_tmul, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply]

/-- Suppose that the flips `c`, `c₁` and `c₂` after the action of `t : H ⊗[k] H` on `A ⊗ A`,
`A ⊗ (A ⊗ A)` and `(A ⊗ A) ⊗ A` are `H`-linear, where `A` is a copy of the regular module, that `c`
is bijective, and that the two hexagon identities hold for them. Then `t` is an R-matrix. -/
def _root_.TauCeti.RMatrix.ofFlip (t : H ⊗[k] H) (c : Tensor k H A A ≃ₗ[H] Tensor k H A A)
    (c₁ : Tensor k H A (Tensor k H A A) →ₗ[H] Tensor k H (Tensor k H A A) A)
    (c₂ : Tensor k H (Tensor k H A A) A →ₗ[H] Tensor k H A (Tensor k H A A))
    (hc : ∀ x, tensorEquiv k H A A (c x) =
      TensorProduct.comm k A A (tensorPairAction k A A t (tensorEquiv k H A A x)))
    (hc₁ : ∀ x, tensorEquiv k H (Tensor k H A A) A (c₁ x) =
      TensorProduct.comm k A (Tensor k H A A)
        (tensorPairAction k A (Tensor k H A A) t (tensorEquiv k H A (Tensor k H A A) x)))
    (hc₂ : ∀ x, tensorEquiv k H A (Tensor k H A A) (c₂ x) =
      TensorProduct.comm k (Tensor k H A A) A
        (tensorPairAction k (Tensor k H A A) A t (tensorEquiv k H (Tensor k H A A) A x)))
    (forward : ∀ x, assoc k H A A A (c₁ (assoc k H A A A x)) =
      tensorMap k H LinearMap.id c.toLinearMap
        (assoc k H A A A (tensorMap k H c.toLinearMap LinearMap.id x)))
    (reverse : ∀ x, (assoc k H A A A).symm (c₂ ((assoc k H A A A).symm x)) =
      tensorMap k H c.toLinearMap LinearMap.id
        ((assoc k H A A A).symm (tensorMap k H LinearMap.id c.toLinearMap x))) :
    RMatrix k H :=
  let E := TensorProduct.congr (e.restrictScalars k) (e.restrictScalars k)
  have he : (LinearMap.toSpanSingleton H A (e 1)).restrictScalars k = e.restrictScalars k := by
    ext h
    simp [← map_smul]
  have hE (s u : H ⊗[k] H) : tensorPairAction k A A s (E u) = E (s * u) := by
    rw [← tensorPairAction_map_one_tmul_map_one, ← tensorPairAction_map_one_tmul_map_one,
      map_mul, mul_apply_eq_comp]
  have hunit : IsUnit t := by
    have h : (t * ·) = E.symm ∘ (TensorProduct.comm k A A).symm ∘ tensorEquiv k H A A ∘ c ∘
        (tensorEquiv k H A A).symm ∘ E := by
      ext s
      simp [hc, hE]
    rw [IsUnit.isUnit_iff_mulLeft_bijective, h]
    exact E.symm.bijective.comp <| (LinearEquiv.bijective _).comp <|
      (LinearEquiv.bijective _).comp <| c.bijective.comp <|
        (LinearEquiv.bijective _).comp E.bijective
  { R := hunit.unit
    comm_comul_mul h := by
      have key := congrArg (tensorEquiv k H A A) (c.map_smul h (tmul k H (e 1) (e 1)))
      rw [hc, tensorEquiv_smul, tensorEquiv_smul, hc, tensorAction_apply, tensorAction_apply,
        tensorEquiv_tmul, tensorPairAction_map_one_tmul_map_one,
        tensorPairAction_map_one_tmul_map_one, hE] at key
      have hflip (s : H ⊗[k] H) :
          Algebra.TensorProduct.comm k H H s = TensorProduct.comm k H H s := by
        rw [← Algebra.TensorProduct.comm_toLinearEquiv, AlgEquiv.toLinearEquiv_apply]
      have hcomm := comm_tensorPairAction k A A (TensorProduct.comm k H H (Coalgebra.comul h)) (E t)
      rw [TensorProduct.comm_comm, hE] at hcomm
      rw [Bialgebra.comulAlgHom_apply, hflip]
      exact E.injective ((TensorProduct.comm k A A).injective (hcomm.trans key.symm))
    comul_left := by
      have key := (hexagon_reverse_tmul_iff hc₂ hc hc (e 1) (e 1) (e 1)).1 (reverse _)
      rw [he, ← TensorProduct.toLinearMap_congr, ← TensorProduct.toLinearMap_congr] at key
      exact (TensorProduct.congr E (e.restrictScalars k)).injective key
    comul_right := by
      have key := (hexagon_forward_tmul_iff hc₁ hc hc (e 1) (e 1) (e 1)).1 (forward _)
      rw [he, ← TensorProduct.toLinearMap_congr, ← TensorProduct.toLinearMap_congr] at key
      exact (TensorProduct.congr (e.restrictScalars k) E).injective key }

/-- The R-matrix of `RMatrix.ofFlip` is the given element of `H ⊗[k] H`. -/
@[simp]
theorem _root_.TauCeti.RMatrix.ofFlip_R (t : H ⊗[k] H) (c : Tensor k H A A ≃ₗ[H] Tensor k H A A)
    (c₁ c₂ hc hc₁ hc₂ forward reverse) :
    ((RMatrix.ofFlip e t c c₁ c₂ hc hc₁ hc₂ forward reverse).R : H ⊗[k] H) = t := (rfl)

end Regular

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

section Triangular

/-! ### The double braiding, the reversed braiding and triangular R-matrices -/

variable {M N : Type*}
  [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]

/-- The double braiding `c_{N,M} ∘ c_{M,N}` is the action of the monodromy `R₂₁ R`. -/
theorem tensorEquiv_braiding_braiding (x : Tensor k H M N) :
    tensorEquiv k H M N (braiding r N M (braiding r M N x)) =
      tensorPairAction k M N (r.monodromy : H ⊗[k] H) (tensorEquiv k H M N x) := by
  rw [tensorEquiv_braiding, tensorEquiv_braiding, comm_tensorPairAction, TensorProduct.comm_comm,
    RMatrix.coe_monodromy, map_mul, mul_apply_eq_comp, ← Algebra.TensorProduct.comm_toLinearEquiv,
    AlgEquiv.toLinearEquiv_apply]

/-- The braiding of the reversed R-matrix `R₂₁⁻¹` is the inverse of the braiding of `R` with the
two factors exchanged: `c'_{M,N} = c_{N,M}⁻¹`. -/
theorem braiding_reverse : braiding r.reverse M N = (braiding r N M).symm := by
  ext x
  apply (tensorEquiv k H N M).injective
  rw [tensorEquiv_braiding, tensorEquiv_braiding_symm, comm_tensorPairAction,
    RMatrix.coe_reverse_R, ← Algebra.TensorProduct.comm_toLinearEquiv, AlgEquiv.toLinearEquiv_apply,
    Algebra.TensorProduct.comm_comm]

/-- For a triangular R-matrix, the braiding is symmetric: `c_{M,N}⁻¹ = c_{N,M}`. -/
theorem _root_.TauCeti.RMatrix.IsTriangular.braiding_symm {r : RMatrix k H}
    (hr : r.IsTriangular) : (braiding r M N).symm = braiding r N M := by
  rw [← braiding_reverse, (r.isTriangular_iff_reverse_eq.1 hr)]

/-- For a triangular R-matrix, the double braiding `c_{N,M} ∘ c_{M,N}` is the identity. -/
theorem _root_.TauCeti.RMatrix.IsTriangular.braiding_braiding {r : RMatrix k H}
    (hr : r.IsTriangular) (x : Tensor k H M N) : braiding r N M (braiding r M N x) = x := by
  rw [← hr.braiding_symm, LinearEquiv.symm_apply_apply]

variable {A : Type*} [AddCommMonoid A] [Module k A] [Module H A] [IsScalarTower k H A]

/-- An R-matrix is triangular as soon as the double braiding fixes `e 1 ⊗ e 1` for a copy `A` of the
regular module, given by `e : H ≃ A`. -/
theorem _root_.TauCeti.RMatrix.isTriangular_of_braiding_braiding_tmul (e : H ≃ₗ[H] A)
    (h : braiding r A A (braiding r A A (tmul k H (e 1) (e 1))) = tmul k H (e 1) (e 1)) :
    r.IsTriangular := by
  have h' := congrArg (tensorEquiv k H A A) h
  rw [tensorEquiv_braiding_braiding, tensorEquiv_tmul, tensorPairAction_map_one_tmul_map_one] at h'
  have h₁ : TensorProduct.congr (e.restrictScalars k) (e.restrictScalars k) (1 : H ⊗[k] H) =
      e 1 ⊗ₜ[k] e 1 := by
    simp [Algebra.TensorProduct.one_def]
  rw [RMatrix.isTriangular_iff, ← RMatrix.coe_monodromy]
  exact (TensorProduct.congr _ _).injective (h'.trans h₁.symm)

end Triangular

end TauCeti.BialgebraModule
