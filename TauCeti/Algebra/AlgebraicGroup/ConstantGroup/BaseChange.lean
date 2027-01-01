/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Algebra.Pi

/-!
# Base change of the coordinate ring of a finite constant group

For a finite group `G`, the coordinate ring of the constant group over `k` is the algebra of
functions `G → k`, realised as the finite dual of the group algebra `k[G]`
(`TauCeti.ConstantGroup.coordinateRing`). Its formation commutes with extension of scalars along
any map of commutative rings `k → K`:

```text
K ⊗[k] (G → k) ≅ (G → K),   a ⊗ f ↦ (g ↦ a * f g),
```

as Hopf algebras over `K`. The underlying algebra isomorphism is Mathlib's
`Algebra.TensorProduct.piScalarRight`, read through the identifications
`TauCeti.ConstantGroup.functionAlgEquiv` of the coordinate rings with function algebras; it
respects the counit and comultiplication for any finite monoid `G`. It is the coordinate form of
the statement that the constant group scheme over `Spec K` is the base change of the constant
group scheme over `Spec k`.

More generally, for a finite set `Γ` and an algebra `H`, tensoring `H` with the coordinate
ring of `Γ` in either order gives the algebra of functions `Γ → H`.

## Main declarations

* `TauCeti.ConstantGroup.tensorCoordinateRingAlgEquiv`: the identification with `H` on the left.
* `TauCeti.ConstantGroup.coordinateRingTensorAlgEquiv`: the identification with `H` on the right.
* `TauCeti.ConstantGroup.lift_ofId_comp_eval` and `TauCeti.ConstantGroup.lift_ofId_comp_eval_left`:
  evaluation at one component in each tensor order.
* `TauCeti.ConstantGroup.lift_eq_sum` and `TauCeti.ConstantGroup.lift_eq_sum_left`: a homomorphism
  from the tensor product, as a sum over the components, in each tensor order.
* `TauCeti.ConstantGroup.tensorCoordinateRingAlgEquiv_map_coordinateMap` and
  `TauCeti.ConstantGroup.coordinateRingTensorAlgEquiv_map_coordinateMap`: naturality in the group,
  in each tensor order.
* `TauCeti.ConstantGroup.tensorCoordinateRingAlgEquiv_map_algHom` and
  `TauCeti.ConstantGroup.coordinateRingTensorAlgEquiv_map_algHom`: naturality in the algebra `H`,
  in each tensor order.
* `TauCeti.ConstantGroup.baseChangeCoordinateBialgEquiv`: the bialgebra equivalence
  `K ⊗[k] (G → k) ≃ (G → K)`.
* `TauCeti.ConstantGroup.functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul`: it sends `a ⊗ f`
  to the function `g ↦ a * f g`.
* `TauCeti.ConstantGroup.baseChangeCoordinateBialgEquiv_one_tmul_delta`: it sends indicator
  functions to indicator functions, and
  `TauCeti.ConstantGroup.baseChangeCoordinateBialgEquiv_symm_delta`: so does its inverse.
* `TauCeti.ConstantGroup.baseChangeCoordinateHopfAlgebraIso`: the same equivalence as an
  isomorphism of commutative Hopf algebras over `K`.
* `TauCeti.ConstantGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality`: it is natural in
  the group.
-/
public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ConstantGroup

universe u v w

/-- Tensoring with functions on a finite set gives functions valued in the algebra. -/
noncomputable def tensorCoordinateRingAlgEquiv (R S : Type*) [CommRing R] [CommSemiring S]
    [Algebra R S] (H Γ : Type*) [Semiring H] [Algebra R H] [Algebra S H]
    [IsScalarTower R S H] [Finite Γ] :
    H ⊗[R] coordinateRing R Γ ≃ₐ[S] (Γ → H) := by
  classical
  letI := Fintype.ofFinite Γ
  exact (Algebra.TensorProduct.congr AlgEquiv.refl (functionAlgEquiv R Γ)).trans
    (Algebra.TensorProduct.piScalarRight R S H Γ)

@[simp]
theorem tensorCoordinateRingAlgEquiv_tmul {R : Type*} (S : Type*) [CommRing R] [CommSemiring S]
    [Algebra R S] {H Γ : Type*} [Semiring H] [Algebra R H] [Algebra S H]
    [IsScalarTower R S H] [Finite Γ] (h : H) (f : coordinateRing R Γ) (γ : Γ) :
    tensorCoordinateRingAlgEquiv R S H Γ (h ⊗ₜ[R] f) γ = functionAlgEquiv R Γ f γ • h := by
  classical
  let := Fintype.ofFinite Γ
  simp [tensorCoordinateRingAlgEquiv]

/-- The identification of `H ⊗ O(Γ_R)` with the functions `Γ → H` is natural in the group: the map
`O(Γ_R) → O(Δ_R)` given by `j : Δ → Γ` becomes composition with `j`. -/
theorem tensorCoordinateRingAlgEquiv_map_coordinateMap {R : Type*} (S : Type*) [CommRing R]
    [CommSemiring S] [Algebra R S] {H Γ Δ : Type*} [Semiring H] [Algebra R H] [Algebra S H]
    [IsScalarTower R S H] [Finite Γ] [Group Γ] [Finite Δ] [Group Δ] (j : Δ →* Γ)
    (t : H ⊗[R] coordinateRing R Γ) (δ : Δ) :
    tensorCoordinateRingAlgEquiv R S H Δ
        (Algebra.TensorProduct.map (AlgHom.id S H) (coordinateMap R Δ Γ j) t) δ =
      tensorCoordinateRingAlgEquiv R S H Γ t (j δ) := by
  induction t with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x a =>
    rw [Algebra.TensorProduct.map_tmul, tensorCoordinateRingAlgEquiv_tmul,
      tensorCoordinateRingAlgEquiv_tmul, functionAlgEquiv_coordinateMap_apply, AlgHom.id_apply]

/-- The identification of `H ⊗ O(Γ_R)` with the functions `Γ → H` is natural in the algebra `H`. -/
theorem tensorCoordinateRingAlgEquiv_map_algHom {R : Type*} (S : Type*) [CommRing R]
    [CommSemiring S] [Algebra R S] {H H' Γ : Type*} [Semiring H] [Algebra R H] [Algebra S H]
    [IsScalarTower R S H] [Semiring H'] [Algebra R H'] [Algebra S H'] [IsScalarTower R S H']
    [Finite Γ] (φ : H →ₐ[S] H') (t : H ⊗[R] coordinateRing R Γ) (γ : Γ) :
    tensorCoordinateRingAlgEquiv R S H' Γ (Algebra.TensorProduct.map φ (AlgHom.id R _) t) γ =
      φ (tensorCoordinateRingAlgEquiv R S H Γ t γ) := by
  induction t with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x a =>
    rw [Algebra.TensorProduct.map_tmul, tensorCoordinateRingAlgEquiv_tmul,
      tensorCoordinateRingAlgEquiv_tmul, AlgHom.id_apply]
    exact ((φ.restrictScalars R).map_smul_of_tower _ _).symm

/-- Lifting a point and evaluation at `γ` amounts to applying the point to the `γ`-component. -/
theorem lift_ofId_comp_eval {R Γ H A : Type*} [CommRing R] [Finite Γ] [Semiring H]
    [Algebra R H] [CommSemiring A] [Algebra R A] (n : H →ₐ[R] A) (γ : Γ) :
    Algebra.TensorProduct.lift n ((Algebra.ofId R A).comp (eval R Γ γ)) (fun _ _ ↦ .all _ _) =
      (n.comp (Pi.evalAlgHom R (fun _ ↦ H) γ)).comp
        (tensorCoordinateRingAlgEquiv R R H Γ).toAlgHom := by
  ext x <;> simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The homomorphism from `H ⊗ O(Γ_R)` with components `n` and `g` sends the element that
corresponds to a function `f : Γ → H` to the sum of the products `g (δ γ) * n (f γ)` over `γ`,
where `δ γ` is the indicator function of `γ`. -/
theorem lift_eq_sum {R Γ H A : Type*} [CommRing R] [Fintype Γ] [Semiring H] [Algebra R H]
    [CommSemiring A] [Algebra R A] (n : H →ₐ[R] A) (g : coordinateRing R Γ →ₐ[R] A)
    (t : H ⊗[R] coordinateRing R Γ) :
    Algebra.TensorProduct.lift n g (fun _ _ ↦ .all _ _) t =
      ∑ γ, g (delta R Γ γ) * n (tensorCoordinateRingAlgEquiv R R H Γ t γ) := by
  induction t with
  | add x y hx hy => simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy]
  | tmul h f =>
    rw [Algebra.TensorProduct.lift_tmul]
    conv_lhs => rw [eq_sum_smul_delta R Γ f, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [tensorCoordinateRingAlgEquiv_tmul, map_smul, map_smul, mul_smul_comm, mul_smul_comm,
      mul_comm]

/-- The tensor product with the coordinate ring of a finite constant group is an algebra of
functions. -/
noncomputable def coordinateRingTensorAlgEquiv (R Γ H : Type*) [CommRing R] [Finite Γ] [Semiring H]
    [Algebra R H] : coordinateRing R Γ ⊗[R] H ≃ₐ[R] (Γ → H) :=
  (Algebra.TensorProduct.comm R _ _).trans (tensorCoordinateRingAlgEquiv R R H Γ)

@[simp]
theorem coordinateRingTensorAlgEquiv_tmul {R Γ H : Type*} [CommRing R] [Finite Γ]
    [Semiring H] [Algebra R H]
    (f : coordinateRing R Γ) (h : H) (γ : Γ) :
    coordinateRingTensorAlgEquiv R Γ H (f ⊗ₜ[R] h) γ = functionAlgEquiv R Γ f γ • h := by
  simp [coordinateRingTensorAlgEquiv]

/-- The identification of `O(Γ_R) ⊗ H` with the functions `Γ → H` is natural in the group: the map
`O(Γ_R) → O(Δ_R)` given by `j : Δ → Γ` becomes composition with `j`. -/
theorem coordinateRingTensorAlgEquiv_map_coordinateMap {R Γ Δ H : Type*} [CommRing R] [Finite Γ]
    [Group Γ] [Finite Δ] [Group Δ] [Semiring H] [Algebra R H] (j : Δ →* Γ)
    (t : coordinateRing R Γ ⊗[R] H) (δ : Δ) :
    coordinateRingTensorAlgEquiv R Δ H
        (Algebra.TensorProduct.map (coordinateMap R Δ Γ j) (AlgHom.id R H) t) δ =
      coordinateRingTensorAlgEquiv R Γ H t (j δ) := by
  rw [coordinateRingTensorAlgEquiv, coordinateRingTensorAlgEquiv, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, Algebra.TensorProduct.comm_comp_map_apply,
    tensorCoordinateRingAlgEquiv_map_coordinateMap]

/-- The identification of `O(Γ_R) ⊗ H` with the functions `Γ → H` is natural in the algebra `H`. -/
theorem coordinateRingTensorAlgEquiv_map_algHom {R Γ H H' : Type*} [CommRing R] [Finite Γ]
    [Semiring H] [Algebra R H] [Semiring H'] [Algebra R H'] (φ : H →ₐ[R] H')
    (t : coordinateRing R Γ ⊗[R] H) (γ : Γ) :
    coordinateRingTensorAlgEquiv R Γ H' (Algebra.TensorProduct.map (AlgHom.id R _) φ t) γ =
      φ (coordinateRingTensorAlgEquiv R Γ H t γ) := by
  rw [coordinateRingTensorAlgEquiv, coordinateRingTensorAlgEquiv, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, Algebra.TensorProduct.comm_comp_map_apply,
    tensorCoordinateRingAlgEquiv_map_algHom]

/-- Evaluation with the coordinate ring as the first tensor factor. -/
theorem lift_ofId_comp_eval_left {R Γ H A : Type*} [CommRing R] [Finite Γ] [Semiring H]
    [Algebra R H] [CommSemiring A] [Algebra R A] (n : H →ₐ[R] A) (γ : Γ) :
    Algebra.TensorProduct.lift ((Algebra.ofId R A).comp (eval R Γ γ)) n (fun _ _ ↦ .all _ _) =
      (n.comp (Pi.evalAlgHom R (fun _ ↦ H) γ)).comp
        (coordinateRingTensorAlgEquiv R Γ H).toAlgHom := by
  refine Eq.trans ?_ (congrArg
    (fun f ↦ AlgHom.comp f (Algebra.TensorProduct.comm R (coordinateRing R Γ) H).toAlgHom)
    (lift_ofId_comp_eval n γ))
  ext <;> simp

/-- The version of `lift_eq_sum` for `O(Γ_R) ⊗ H`. -/
theorem lift_eq_sum_left {R Γ H A : Type*} [CommRing R] [Fintype Γ] [Semiring H] [Algebra R H]
    [CommSemiring A] [Algebra R A] (n : H →ₐ[R] A) (g : coordinateRing R Γ →ₐ[R] A)
    (t : coordinateRing R Γ ⊗[R] H) :
    Algebra.TensorProduct.lift g n (fun _ _ ↦ .all _ _) t =
      ∑ γ, g (delta R Γ γ) * n (coordinateRingTensorAlgEquiv R Γ H t γ) := by
  rw [coordinateRingTensorAlgEquiv, AlgEquiv.trans_apply, ← lift_eq_sum]
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f h => simp [mul_comm]


section BialgEquiv

variable (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K] (G : Type w) [Finite G]

/-- The algebra equivalence `K ⊗[k] (G → k) ≃ (G → K)` underlying
`baseChangeCoordinateBialgEquiv`: Mathlib's `Algebra.TensorProduct.piScalarRight`, read through
the identifications `functionAlgEquiv` of the coordinate rings with function algebras. -/
private noncomputable def baseChangeCoordinateAlgEquiv :
    K ⊗[k] coordinateRing k G ≃ₐ[K] coordinateRing K G :=
  (tensorCoordinateRingAlgEquiv k K K G).trans (functionAlgEquiv K G).symm

private theorem functionAlgEquiv_baseChangeCoordinateAlgEquiv_tmul (a : K)
    (f : coordinateRing k G) (g : G) :
    functionAlgEquiv K G (baseChangeCoordinateAlgEquiv k K G (a ⊗ₜ[k] f)) g =
      a * algebraMap k K (functionAlgEquiv k G f g) := by
  simp [baseChangeCoordinateAlgEquiv, Algebra.smul_def, mul_comm,
    -functionAlgEquiv_apply]

private theorem ofConv_baseChangeCoordinateAlgEquiv_tmul_single (a : K)
    (f : coordinateRing k G) (g : G) :
    (baseChangeCoordinateAlgEquiv k K G (a ⊗ₜ[k] f)).ofConv (MonoidAlgebra.single g 1) =
      a * algebraMap k K (f.ofConv (MonoidAlgebra.single g 1)) := by
  simpa using functionAlgEquiv_baseChangeCoordinateAlgEquiv_tmul k K G a f g

variable [Monoid G]

private theorem baseChangeCoordinateAlgEquiv_counit_comp :
    (Bialgebra.counitAlgHom K (coordinateRing K G)).comp
        (baseChangeCoordinateAlgEquiv k K G).toAlgHom =
      Bialgebra.counitAlgHom K (K ⊗[k] coordinateRing k G) := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
      AlgEquiv.coe_toAlgHom, counit_apply, functionAlgEquiv_baseChangeCoordinateAlgEquiv_tmul,
      TensorProduct.counit_tmul, counit_apply]
    simp [Algebra.smul_def, mul_comm]

private theorem baseChangeCoordinateAlgEquiv_map_comp_comul :
    (Algebra.TensorProduct.map (baseChangeCoordinateAlgEquiv k K G).toAlgHom
        (baseChangeCoordinateAlgEquiv k K G).toAlgHom).comp
        (Bialgebra.comulAlgHom K (K ⊗[k] coordinateRing k G)) =
      (Bialgebra.comulAlgHom K (coordinateRing K G)).comp
        (baseChangeCoordinateAlgEquiv k K G).toAlgHom := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    apply (ConvolutionDual.dualDistribEquiv K (MonoidAlgebra K G)).injective
    ext g h
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, LinearMap.coe_restrictScalars]
    rw [comul_apply, AlgEquiv.coe_toAlgHom, functionAlgEquiv_baseChangeCoordinateAlgEquiv_tmul,
      ← comul_apply, TensorProduct.comul_tmul]
    generalize Coalgebra.comul (R := k) f = q
    induction q using TensorProduct.inductionOn with
    | add q r hq hr =>
      simp only [TensorProduct.tmul_add, map_add, hq, hr, LinearMap.add_apply, mul_add]
    | tmul ψ χ =>
      simp [ofConv_baseChangeCoordinateAlgEquiv_tmul_single]
      ring

/-- **The coordinate ring of a finite constant monoid commutes with base change**:
`K ⊗[k] (G → k) ≃ (G → K)` as bialgebras over `K`. -/
noncomputable def baseChangeCoordinateBialgEquiv :
    K ⊗[k] coordinateRing k G ≃ₐc[K] coordinateRing K G :=
  BialgEquiv.ofAlgEquiv (R := K) (A := K ⊗[k] coordinateRing k G) (B := coordinateRing K G)
    (baseChangeCoordinateAlgEquiv k K G)
    (baseChangeCoordinateAlgEquiv_counit_comp k K G)
    (baseChangeCoordinateAlgEquiv_map_comp_comul k K G)

/-- `baseChangeCoordinateBialgEquiv` sends `a ⊗ f` to the function `g ↦ a * f g`. -/
-- Not `@[simp]`: the left-hand side is not in simp normal form, since `functionAlgEquiv_apply`
-- rewrites it to an evaluation at `MonoidAlgebra.single g 1`; use it by name.
theorem functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul (a : K) (f : coordinateRing k G)
    (g : G) :
    functionAlgEquiv K G (baseChangeCoordinateBialgEquiv k K G (a ⊗ₜ[k] f)) g =
      a * algebraMap k K (functionAlgEquiv k G f g) := by
  rw [baseChangeCoordinateBialgEquiv, BialgEquiv.ofAlgEquiv_apply]
  exact functionAlgEquiv_baseChangeCoordinateAlgEquiv_tmul k K G a f g

/-- `baseChangeCoordinateBialgEquiv` sends `1 ⊗ δ_g` to `δ_g`, for `δ_g` the indicator function of
`g`. -/
@[simp]
theorem baseChangeCoordinateBialgEquiv_one_tmul_delta (g : G) :
    baseChangeCoordinateBialgEquiv k K G (1 ⊗ₜ[k] delta k G g) = delta K G g := by
  classical
  apply (functionAlgEquiv K G).injective
  funext h
  rw [functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul, functionAlgEquiv_delta,
    functionAlgEquiv_delta, one_mul]
  exact congrFun (Pi.single_one_eq_algebraMap_comp k (A := K) g).symm h

/-- The inverse of `baseChangeCoordinateBialgEquiv` sends `δ_g` to `1 ⊗ δ_g`, for `δ_g` the
indicator function of `g`. -/
@[simp]
theorem baseChangeCoordinateBialgEquiv_symm_delta (g : G) :
    (baseChangeCoordinateBialgEquiv k K G).symm (delta K G g) = 1 ⊗ₜ[k] delta k G g := by
  rw [← baseChangeCoordinateBialgEquiv_one_tmul_delta k K, BialgEquiv.symm_apply_apply]

end BialgEquiv

section HopfAlgebra

variable (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
  (G H : Type u) [Group G] [Finite G] [Group H] [Finite H]

/-- The base-change equivalence `K ⊗[k] (G → k) ≅ (G → K)` as an isomorphism of commutative Hopf
algebras over `K`. It is an abbreviation so that the lemmas about
`baseChangeCoordinateBialgEquiv` apply to its forward map. -/
noncomputable abbrev baseChangeCoordinateHopfAlgebraIso :
    CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k (coordinateRing k G)) ≅
      _root_.CommHopfAlgCat.of K (coordinateRing K G) :=
  _root_.CommHopfAlgCat.isoMk (baseChangeCoordinateBialgEquiv k K G)

/-- The forward map of `baseChangeCoordinateHopfAlgebraIso` is `baseChangeCoordinateBialgEquiv`. -/
theorem baseChangeCoordinateHopfAlgebraIso_hom_apply (x : K ⊗[k] coordinateRing k G) :
    (baseChangeCoordinateHopfAlgebraIso k K G).hom.hom x = baseChangeCoordinateBialgEquiv k K G x :=
  (rfl)

variable {G H} in
/-- The isomorphism `K ⊗[k] (G → k) ≅ (G → K)` is natural in `G`: it intertwines the scalar
extension of the pullback of functions along `f : G →* H` with the pullback of functions over
`K`. -/
@[reassoc]
theorem baseChangeCoordinateHopfAlgebraIso_hom_naturality (f : G →* H) :
    CommHopfAlgCat.baseChangeMap (K := K)
        (_root_.CommHopfAlgCat.ofHom (coordinateBialgHom k G H f)) ≫
        (baseChangeCoordinateHopfAlgebraIso k K G).hom =
      (baseChangeCoordinateHopfAlgebraIso k K H).hom ≫
        _root_.CommHopfAlgCat.ofHom (coordinateBialgHom K G H f) := by
  ext x : 2
  apply (functionAlgEquiv K G).injective
  funext g
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp_all
  | tmul a φ =>
    simp only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
      BialgHom.comp_apply, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
      coordinateBialgHom_apply]
    rw [baseChangeCoordinateHopfAlgebraIso_hom_apply, baseChangeCoordinateHopfAlgebraIso_hom_apply,
      functionAlgEquiv_coordinateMap_apply, functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul,
      functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul, functionAlgEquiv_coordinateMap_apply]

end HopfAlgebra

end TauCeti.ConstantGroup
