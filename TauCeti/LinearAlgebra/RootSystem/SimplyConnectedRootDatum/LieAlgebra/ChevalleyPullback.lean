/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Torus.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Representation
import TauCeti.Algebra.Lie.Chevalley.Serre
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Pulling representations of a Chevalley Lie algebra back to the pinned Lie algebra

Let `P` be a root datum with Chevalley Lie algebra `L` over `ℚ`, and let `σ` number some roots of
`P` whose root vectors satisfy the Serre relations of a Dynkin type `t`. The Serre presentation
gives a homomorphism from the pinned semisimple Lie algebra of type `t` to `L`, and so every
representation of `L` is one of the pinned Lie algebra. This file transports weight vectors,
lattices stable under the Kostant form, and the shift of weights by root vectors along this
construction.

Such a numbering `σ` comes from a morphism from `P` to the pinned simply connected root datum of
type `t` (`RootPairing.Hom.isSerreSystem_tmul_root`). The root datum `P` may have a central torus,
so its weights carry more information than those of the pinned Lie algebra.

## Main definitions

* `TauCeti.DynkinType.chevalleyPullback`: the pulled back representation.

## Main results

* `RootPairing.Hom.isSerreSystem_tmul_root`: the Serre relations for the roots of `P` that
  correspond to the simple roots of type `t`.
* `TauCeti.DynkinType.isCartanWeightVector_chevalleyPullback`: a vector of weight `x` has in the
  pulled back representation the weight given by the values of `x` on the coroots `σ i`.
* `TauCeti.DynkinType.chevalleyPullback_kostantForm_mem`: a lattice stable under the Kostant form
  of `P` is stable under the pinned Kostant form.
* `TauCeti.DynkinType.weight_eq_add_of_repr_kostantRootOperator_chevalleyPullback_ne_zero`: a
  nonzero matrix entry of a pinned simple root vector shifts the weights of `P` by the corresponding
  root.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§18 and 27.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 2 and 3.
-/

public section

open Module RootPairing TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Matrix

/-- The root vectors of the roots of `P` that correspond to the simple roots of type `t` under a
morphism to the pinned simply connected root datum satisfy the Serre relations of type `t`. -/
theorem RootPairing.Hom.isSerreSystem_tmul_root {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} {t : DynkinType} {ht : t.Valid}
    (f : P.Hom (t.simplyConnectedRootDatum ht)) (c : P.ChevalleyConstants) (A : Type*)
    [CommRing A] :
    IsSerreSystem A t.cartanMatrixᵀ
      (fun i ↦ (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c
        (P.coroot (f.indexEquiv.symm (t.simpleIndex ht i))))
      (fun i ↦ (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (f.indexEquiv.symm (t.simpleIndex ht i)))
      (fun i ↦ (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c
        (P.reflectionPerm (f.indexEquiv.symm (t.simpleIndex ht i))
          (f.indexEquiv.symm (t.simpleIndex ht i)))) := by
  have he (i j) : P.pairing (f.indexEquiv.symm i) (f.indexEquiv.symm j) =
      (t.simplyConnectedRootDatum ht).pairing i j := by
    simpa using (f.pairing (i := f.indexEquiv.symm i) (j := f.indexEquiv.symm j)).symm
  let b : P.Base := (t.simplyConnectedBase ht).mapOfPairingIn f.indexEquiv.symm
    (pairingIn_eq_of_pairing_eq he)
  let s (i : Fin t.rank) : b.support := ⟨f.indexEquiv.symm (t.simpleIndex ht i), by simp [b]⟩
  have hs : Function.Injective s := fun i j h ↦ by simpa [s] using h
  have hA : b.cartanMatrixᵀ.submatrix s s = t.cartanMatrixᵀ := by
    ext i j
    simp [Base.cartanMatrix, Base.cartanMatrixIn_def, s, he]
  simpa [hA, Function.comp_def, s] using (b.isSerreSystem_tmul_root c A).submatrix hs

namespace TauCeti.DynkinType

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} (ht : t.Valid)
  {ι X Y V : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {c : P.ChevalleyConstants} {σ : Fin t.rank → ι}
  [AddCommGroup V] [Module ℚ V]
  (hσ : IsSerreSystem ℚ t.cartanMatrixᵀ
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot (σ i)))
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (σ i))
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))))
  (ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ] Module.End ℚ V)

/-- The pullback of a representation of the Chevalley Lie algebra of `P` to the pinned Lie algebra,
along the homomorphism given by the Serre system `hσ`. -/
noncomputable def chevalleyPullback :
    _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V :=
  serreRepresentation ht rfl (ρ.comp (UniversalEnvelopingAlgebra.map ℚ (TauCeti.serreLift hσ)))

/-- The pulled back representation is the transport of the representation of the Serre algebra that
`hσ` defines. -/
theorem chevalleyPullback_def : chevalleyPullback ht hσ ρ = serreRepresentation ht rfl
    (ρ.comp (UniversalEnvelopingAlgebra.map ℚ (TauCeti.serreLift hσ))) :=
  (rfl)

/-- A pinned Cartan generator acts as the corresponding coroot of `P`. -/
@[simp↓]
theorem chevalleyPullback_ι_lieBasis_h (i : Fin t.rank) :
    chevalleyPullback ht hσ ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h i)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ
        ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot (σ i)))) := by
  rw [chevalleyPullback, serreRepresentation_ι_lieBasis_h, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.map_ι, TauCeti.serreLift_serreH]

/-- A pinned positive generator acts as the corresponding root vector of `P`. -/
@[simp↓]
theorem chevalleyPullback_ι_lieBasis_e (i : Fin t.rank) :
    chevalleyPullback ht hσ ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).e i)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ
        ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (σ i))) := by
  rw [chevalleyPullback, serreRepresentation_ι_lieBasis_e, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.map_ι, TauCeti.serreLift_serreE]

/-- A pinned negative generator acts as the root vector of the negative of the corresponding root of
`P`. -/
@[simp↓]
theorem chevalleyPullback_ι_lieBasis_f (i : Fin t.rank) :
    chevalleyPullback ht hσ ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).f i)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ
        ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i)))) := by
  rw [chevalleyPullback, serreRepresentation_ι_lieBasis_f, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.map_ι, TauCeti.serreLift_serreF]

/-- The simple root vectors of the pinned Lie algebra act as root vectors of `P`. -/
@[simp↓]
theorem chevalleyPullback_ι_rootGenerator (i : Fin t.rank ⊕ Fin t.rank) :
    chevalleyPullback ht hσ ρ
        (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator i)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c
        (i.elim σ fun i ↦ P.reflectionPerm (σ i) (σ i)))) := by
  cases i with
  | inl i => rw [LieAlgebra.Basis.rootGenerator_inl, chevalleyPullback_ι_lieBasis_e, Sum.elim_inl]
  | inr i => rw [LieAlgebra.Basis.rootGenerator_inr, chevalleyPullback_ι_lieBasis_f, Sum.elim_inr]

/-- A vector of weight `x : X` has, under the pinned Cartan generators, the weight given by the
values of `x` on the coroots `σ i`. -/
theorem isCartanWeightVector_chevalleyPullback {x : X} {v : V}
    (hv : IsCartanWeightVector (fun y : Y ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y) ρ
      (P.toLinearMap x) v) :
    IsCartanWeightVector (t.lieBasis ht).h (chevalleyPullback ht hσ ρ)
      (fun i ↦ P.coroot' (σ i) x) v :=
  (isCartanWeightVector_iff _ _).mpr fun i ↦ by
    rw [chevalleyPullback_ι_lieBasis_h, LinearMap.flip_apply]
    exact (isCartanWeightVector_iff _ _).mp hv (P.coroot (σ i))

/-- A lattice stable under the Kostant form of `P` is stable under the pinned Kostant form. -/
theorem chevalleyPullback_kostantForm_mem {J : Type*} (bY : Basis J ℤ Y) (M : AddSubgroup V)
    (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j)), ∀ v ∈ M, ρ u v ∈ M) :
    ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm (t.lieBasis ht).rootGenerator (t.lieBasis ht).h,
      ∀ v ∈ M, chevalleyPullback ht hσ ρ u v ∈ M := by
  refine serreRepresentation_kostantForm_mem ht rfl _ M fun u hu v hv ↦ hM _ ?_ v hv
  have hle : (serreKostantForm t.cartanMatrixᵀ).map
      (UniversalEnvelopingAlgebra.map ℚ (TauCeti.serreLift hσ)).toRingHom ≤
      UniversalEnvelopingAlgebra.kostantForm
        (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
        (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j)) := by
    rw [serreKostantForm_def, map_kostantForm, UniversalEnvelopingAlgebra.kostantForm_le_iff]
    refine ⟨fun i n ↦ ?_, fun i n ↦ ?_⟩
    · cases i <;> simpa using UniversalEnvelopingAlgebra.dividedPower_mem_kostantForm _ _ _ n
    · simpa using ChevalleyLieAlgebra.ringChoose_cartan_mem_kostantForm c bY (P.coroot (σ i)) n
  exact hle (Subring.mem_map.mpr ⟨u, hu, rfl⟩)

/-- A nonzero matrix entry of a pinned simple root vector in a weight basis shifts the weight in `X`
by the corresponding root of `P`. -/
theorem weight_eq_add_of_repr_kostantRootOperator_chevalleyPullback_ne_zero {η : Type*}
    (M : AddSubgroup V)
    (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
      (t.lieBasis ht).rootGenerator (t.lieBasis ht).h,
        ∀ v ∈ M, chevalleyPullback ht hσ ρ u v ∈ M)
    (B : Basis η ℤ M) (μ : η → X)
    (hB : ∀ j, IsCartanWeightVector (fun y : Y ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y) ρ
      (P.toLinearMap (μ j)) (B j : V))
    (i : Fin t.rank ⊕ Fin t.rank) (j k : η)
    (h : B.repr (kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      (chevalleyPullback ht hσ ρ) M hM i (B j)) k ≠ 0) :
    μ k = μ j + Sum.elim (fun i ↦ P.root (σ i)) (fun i ↦ -P.root (σ i)) i := by
  -- The operator is the first divided power of a root vector of `P`, which shifts weights.
  simp only [kostantRootOperator_def, chevalleyPullback_ι_rootGenerator] at h
  have hk := weight_eq_add_of_repr_integralDividedPower_ne_zero
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) _ ρ M B
    (fun j ↦ ⇑(P.toLinearMap (μ j))) hB (α := ⇑(P.toLinearMap (P.root _)))
    (fun y ↦ ChevalleyLieAlgebra.tmul_cartan_lie_tmul_root c y _) 1 _ h
  have hk' : P.toLinearMap (μ k) =
      P.toLinearMap (μ j + P.root (i.elim σ fun i ↦ P.reflectionPerm (σ i) (σ i))) := by
    rw [map_add]
    exact DFunLike.coe_injective (by simpa using hk)
  rw [P.toLinearMap.toPerfPair.injective hk']
  cases i <;> simp

end TauCeti.DynkinType
