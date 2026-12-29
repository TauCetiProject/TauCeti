/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffineDual.Basic
public import TauCeti.Algebra.Lie.Current.AffinePoisson
import TauCeti.Algebra.Lie.Current.ContinuousCohomology
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# The affine Poisson bracket as a Lie–Poisson bracket

Let `L` be a Lie algebra over a commutative ring `k` with a basis `b`, let `κ` be an invariant
symmetric bilinear form on `L`, and let `ĝ = L((t)) ⊕ k K` be the central extension of the formal
currents of level `κ`, as in `TauCeti.Algebra.Lie.Current.AffineDual.Basic`. That file attaches to
a formal connection `d + A dt` a continuous functional on `ĝ` of level one, and shows that these are
all of them if `k` is discrete, `L` is finitely presented and `κ` identifies `L` with its dual. This
file describes the functions on connections, and their affine Poisson bracket, in terms of `ĝ`.

An element `v = x + a K` of `ĝ` is a linear function on the dual of `ĝ`, and its restriction to the
hyperplane of level one is the function

`H_v(A) = Res κ(A, x) dt + a`

on connections (`TauCeti.CurrentAlgebra.affineHamiltonian`). It takes `K` to the constant `1`, and

`{H_v, H_w} = H_⁅v, w⁆`

(`TauCeti.CurrentAlgebra.affinePoisson_affineHamiltonian_affineHamiltonian`). So the affine Poisson
bracket is the restriction of the Lie–Poisson bracket of the dual of `ĝ` to the hyperplane `K = 1`.

The coordinate algebra of connections is the universal algebra of functions on the hyperplane: the
continuous linear maps `ℓ` from `ĝ` to a complete Hausdorff linearly topologized commutative
`k`-algebra `S` with `ℓ K = 1` are the restrictions along `v ↦ H_v` of the continuous algebra
homomorphisms to `S`, each of exactly one (`TauCeti.CurrentAlgebra.levelOneLiftEquiv`). This needs
none of the three hypotheses above. If `κ` identifies `L` with its dual, it follows that the
connections `d + A dt` over any commutative `k`-algebra `S` are the `S`-valued continuous linear
functionals on `ĝ` of level one (`TauCeti.CurrentAlgebra.connectionFunctional_bijective`), for the
discrete topology on `S`. The functional of such a connection does not depend on the basis `b`, and
it is defined for every `L` (`TauCeti.CurrentAlgebra.connectionFunctional`).

## Main definitions

* `TauCeti.CurrentAlgebra.affineHamiltonian`: the function `H_v` of an element `v` of `ĝ`.
* `TauCeti.CurrentAlgebra.levelOneLiftEquiv`: the universal property of the functions on
  connections.
* `TauCeti.CurrentAlgebra.connectionFunctional`: the functional on `ĝ` of a connection over a
  commutative `k`-algebra.

## Main results

* `TauCeti.CurrentAlgebra.affinePoisson_affineHamiltonian_affineHamiltonian`: the affine Poisson
  bracket is the Lie–Poisson bracket.
* `TauCeti.CurrentAlgebra.evalConnection_affineHamiltonian`: the value of `H_v` at `d + A dt` is the
  value at `v` of the functional of `d + A dt`, over every commutative `k`-algebra.
* `TauCeti.CurrentAlgebra.connectionFunctional_bijective`: if `κ` identifies `L` with its dual, the
  connections over `S` are the `S`-valued functionals of level one.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open Module LieModule.Cohomology
open LieAlgebra (ofProd)
open LieAlgebra.ofTwoCocycle (centralElement proj inl)
open scoped TensorProduct LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra

variable {ι k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (b : Basis ι k L)
  {κ : LinearMap.BilinForm k L} (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

local notation "C" => currentAlgebra k L
local notation "cκ" => twoCocycleOfBilinear k L (-κ) hκ.neg hκs.neg
local notation "ĝ" => LieAlgebra.ofTwoCocycle cκ

/-! ### The linear functions on the hyperplane -/

/-- The function `H_v(A) = Res κ(A, x) dt + a` on connections of an element `v = x + a K` of the
central extension of level `κ`: the restriction of the linear function `v` on the dual of the
extension to the hyperplane of level one. -/
def affineHamiltonian : ĝ →L[k] LaurentCoordinateAlgebra ι k where
  toLinearMap := hamiltonian b ∘ₗ (proj cκ : ĝ →ₗ[k] C) +
    Algebra.linearMap k _ ∘ₗ centralCoordinateForm (-κ) hκ.neg hκs.neg 1
  cont := (((continuous_hamiltonian b).comp
    (LieAlgebra.ofTwoCocycle.continuous_ofProd_symm_fst cκ)).add
      ((LieAlgebra.ofTwoCocycle.isLocallyConstant_snd cκ).comp
        fun a ↦ algebraMap k _ (TrivialLieModule.equiv k C k a)).continuous).congr fun v ↦ by
          simp [centralCoordinateForm_apply]

/-- The function of an element of the extension in terms of its two coordinates. -/
theorem affineHamiltonian_apply (v : ĝ) :
    affineHamiltonian b hκ hκs v = hamiltonian b (proj cκ v) +
      algebraMap k _ (TrivialLieModule.equiv k C k ((ofProd cκ).symm v).2) := by
  simp [affineHamiltonian, centralCoordinateForm_apply]

/-- The function of `x + a K` is `H_x + a`. -/
@[simp]
theorem affineHamiltonian_ofProd (x : C) (a : TrivialLieModule k C k) :
    affineHamiltonian b hκ hκs (ofProd cκ (x, a)) =
      hamiltonian b x + algebraMap k _ (TrivialLieModule.equiv k C k a) := by
  simp [affineHamiltonian_apply]

/-- The function of the central element `K` is the constant `1`. -/
@[simp]
theorem affineHamiltonian_centralElement :
    affineHamiltonian b hκ hκs (centralElement cκ) = 1 := by
  simp [affineHamiltonian_apply]

/-- **The affine Poisson bracket is the Lie–Poisson bracket** of the dual of the central extension,
restricted to the hyperplane of level one: `{H_v, H_w} = H_⁅v, w⁆`. -/
@[simp]
theorem affinePoisson_affineHamiltonian_affineHamiltonian (v w : ĝ) :
    affinePoisson b hκ hκs (affineHamiltonian b hκ hκs v) (affineHamiltonian b hκ hκs w) =
      affineHamiltonian b hκ hκs ⁅v, w⁆ := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (ofProd cκ).surjective v
  obtain ⟨⟨y, c⟩, rfl⟩ := (ofProd cκ).surjective w
  simp [LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero, sub_eq_add_neg]

/-! ### The universal property of the functions on connections -/

section Lift

/-- Continuous homomorphisms from the functions on connections to a Hausdorff algebra are determined
by their values on the functions `H_v`. -/
theorem algHom_ext_of_forall_affineHamiltonian {S : Type*} [Semiring S] [Algebra k S]
    [TopologicalSpace S] [T2Space S] {φ ψ : LaurentCoordinateAlgebra ι k →ₐ[k] S}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ v, φ (affineHamiltonian b hκ hκs v) = ψ (affineHamiltonian b hκ hκs v)) : φ = ψ :=
  algHom_ext_of_forall_hamiltonian b hφ hψ fun x ↦ by simpa using h (ofProd cκ (x, 0))

variable {S : Type*} [CommRing S] [Algebra k S] [UniformSpace S] [IsUniformAddGroup S]
  [IsLinearTopology S S] [CompleteSpace S] [IsTopologicalRing S] [T2Space S]

/-- If a continuous linear map `ℓ` on the central extension has level one, then the extension of its
restriction to the currents along `x ↦ H_x` extends `ℓ` itself: it takes `H_v` to `ℓ v`. -/
@[simp]
theorem hamiltonianLift_comp_inl_affineHamiltonian {ℓ : ĝ →L[k] S}
    (hℓ : ℓ (centralElement cκ) = 1) (v : ĝ) :
    hamiltonianLift b (ℓ.comp (inl cκ)) (affineHamiltonian b hκ hκs v) = ℓ v := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (ofProd cκ).surjective v
  rw [LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement cκ x a]
  simp [hℓ]

/-- **The universal property of the functions on connections.** The continuous linear maps of level
one from the central extension to a complete Hausdorff linearly topologized commutative `k`-algebra
`S` correspond to the continuous algebra homomorphisms from the functions on connections to `S`, by
restriction along `v ↦ H_v`. -/
def levelOneLiftEquiv : {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1} ≃
    {φ : LaurentCoordinateAlgebra ι k →ₐ[k] S // Continuous φ} where
  toFun ℓ := ⟨hamiltonianLift b (ℓ.val.comp (inl cκ)), continuous_hamiltonianLift b _⟩
  invFun φ := ⟨(ContinuousAlgHom.mk φ.val φ.property).toContinuousLinearMap.comp
    (affineHamiltonian b hκ hκs), by simp⟩
  left_inv ℓ := Subtype.ext <| ContinuousLinearMap.ext <|
    hamiltonianLift_comp_inl_affineHamiltonian b hκ hκs ℓ.property
  right_inv φ := Subtype.ext <| algHom_ext_of_forall_affineHamiltonian b hκ hκs
    (continuous_hamiltonianLift b _) φ.property <|
      hamiltonianLift_comp_inl_affineHamiltonian b hκ hκs (by simp)

/-- The homomorphism of a linear map `ℓ` of level one is the extension of the restriction of `ℓ` to
the currents. -/
@[simp]
theorem coe_levelOneLiftEquiv_apply (ℓ : {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1}) :
    (levelOneLiftEquiv b hκ hκs ℓ : LaurentCoordinateAlgebra ι k →ₐ[k] S) =
      hamiltonianLift b (ℓ.val.comp (inl cκ)) := by
  rw [levelOneLiftEquiv, Equiv.coe_fn_mk]

/-- The linear map of a homomorphism is its restriction along `v ↦ H_v`. -/
@[simp]
theorem coe_levelOneLiftEquiv_symm_apply
    (φ : {φ : LaurentCoordinateAlgebra ι k →ₐ[k] S // Continuous φ}) (v : ĝ) :
    ((levelOneLiftEquiv b hκ hκs).symm φ : ĝ →L[k] S) v = φ.val (affineHamiltonian b hκ hκs v) := by
  simp [levelOneLiftEquiv]

end Lift

/-! ### Connections over a commutative algebra -/

section Points

variable {S : Type*} [CommRing S] [Algebra k S] [TopologicalSpace S]

/-- The functional of level one on the central extension of a connection `d + A dt` over a
commutative `k`-algebra `S`: it takes `x + a K` to `Res κ(A, x) dt + a`, for the `S((t))`-bilinear
extension of `κ`. For `S = k` it is `TauCeti.CurrentAlgebra.affineFunctional` of the pair `(A, 1)`
(`TauCeti.CurrentAlgebra.connectionFunctional_eq_affineFunctional`). -/
def connectionFunctional (A : S⸨X⸩ ⊗[k] L) : ĝ →L[k] S where
  toLinearMap := HahnSeries.coeff.linearMap (-1) ∘ₗ
      (LinearMap.BilinForm.baseChange S⸨X⸩ κ A).restrictScalars k ∘ₗ
        (HahnSeries.mapAlgHom (Algebra.ofId k S)).toLinearMap.rTensor L ∘ₗ (proj cκ : ĝ →ₗ[k] C) +
    Algebra.linearMap k S ∘ₗ centralCoordinateForm (-κ) hκ.neg hκs.neg 1
  cont := (((isLocallyConstant_coeff_baseChange_rTensor κ A).comp_continuous
    (LieAlgebra.ofTwoCocycle.continuous_proj cκ)).add
      ((LieAlgebra.ofTwoCocycle.isLocallyConstant_snd cκ).comp
        fun a ↦ algebraMap k S (TrivialLieModule.equiv k C k a))).continuous.congr fun v ↦ by
          simp [centralCoordinateForm_apply]

/-- The functional of a connection in terms of the two coordinates of the extension. -/
theorem connectionFunctional_apply (A : S⸨X⸩ ⊗[k] L) (v : ĝ) :
    connectionFunctional hκ hκs A v = (LinearMap.BilinForm.baseChange S⸨X⸩ κ A
        ((HahnSeries.mapAlgHom (Algebra.ofId k S)).toLinearMap.rTensor L (proj cκ v))).coeff (-1) +
      algebraMap k S (TrivialLieModule.equiv k C k ((ofProd cκ).symm v).2) := by
  simp [connectionFunctional, ContinuousLinearMap.coe_mk', centralCoordinateForm_apply]

/-- The value of the functional of `d + A dt` at `x + a K` is `Res κ(A, x) dt + a`. -/
@[simp]
theorem connectionFunctional_ofProd (A : S⸨X⸩ ⊗[k] L) (x : C) (a : TrivialLieModule k C k) :
    connectionFunctional hκ hκs A (ofProd cκ (x, a)) = (LinearMap.BilinForm.baseChange S⸨X⸩ κ A
        ((HahnSeries.mapAlgHom (Algebra.ofId k S)).toLinearMap.rTensor L x)).coeff (-1) +
      algebraMap k S (TrivialLieModule.equiv k C k a) := by
  simp [connectionFunctional_apply]

/-- The functional of a connection has level one. -/
@[simp]
theorem connectionFunctional_centralElement (A : S⸨X⸩ ⊗[k] L) :
    connectionFunctional hκ hκs A (centralElement cκ) = 1 := by
  simp [connectionFunctional_apply]

/-- **The value of `H_v` at a connection** `d + A dt` over a commutative `k`-algebra is the value at
`v` of the functional of the connection. -/
@[simp]
theorem evalConnection_affineHamiltonian (A : S⸨X⸩ ⊗[k] L) (v : ĝ) :
    evalConnection b κ A (affineHamiltonian b hκ hκs v) = connectionFunctional hκ hκs A v := by
  simp [affineHamiltonian_apply, connectionFunctional_apply,
    evalConnection_hamiltonian_eq_coeff_baseChange]

/-- Over the base ring the functional of a connection is the functional of the pair `(A, 1)`. -/
theorem connectionFunctional_eq_affineFunctional [TopologicalSpace k] [ContinuousAdd k]
    [ContinuousConstSMul k k] (A : C) :
    connectionFunctional hκ hκs A = affineFunctional hκ hκs (A, 1) := by
  ext v
  simp [connectionFunctional_apply, affineFunctional_apply, HahnSeries.mapAlgHom_id,
    residueProductPairing_apply_eq_coeff_baseChange]

/-- The functional of a connection is natural in the coefficient algebra. -/
theorem connectionFunctional_map {T : Type*} [CommRing T] [Algebra k T] [TopologicalSpace T]
    (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) (v : ĝ) :
    connectionFunctional hκ hκs ((HahnSeries.mapAlgHom g).toLinearMap.rTensor L A) v =
      g (connectionFunctional hκ hκs A v) := by
  have h : Algebra.ofId k T = g.comp (Algebra.ofId k S) := Subsingleton.elim _ _
  rw [connectionFunctional_apply, connectionFunctional_apply, h, HahnSeries.mapAlgHom_comp,
    AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply,
    LinearMap.BilinForm.baseChange_rTensor_rTensor, HahnSeries.coeff_mapAlgHom, map_add,
    AlgHom.commutes]

/-- **Connections are the functionals of level one**, over every commutative `k`-algebra `S`. If `L`
is free and `κ` identifies it with its dual, then the connections `d + A dt` over `S` correspond to
the linear maps of level one from the central extension to `S` which are continuous for the discrete
topology on `S`. The hypothesis on `κ` forces `L` to have finite rank. -/
theorem connectionFunctional_bijective [Module.Free k L] [DiscreteTopology S]
    (hκb : Function.Bijective κ) :
    Function.Bijective fun A : S⸨X⸩ ⊗[k] L ↦
      (⟨connectionFunctional hκ hκs A, connectionFunctional_centralElement hκ hκs A⟩ :
        {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1}) := by
  obtain rfl : ‹TopologicalSpace S› = ⊥ := DiscreteTopology.eq_bot
  let : UniformSpace S := ⊥
  have : IsUniformAddGroup S := inferInstance
  have : IsLinearTopology S S := inferInstance
  let b := Module.Free.chooseBasis k L
  convert (levelOneLiftEquiv (S := S) b hκ hκs).symm.bijective.comp
    (evalConnection_bijective (S := S) b hκb) using 3 with A
  ext v
  simp

end Points

end TauCeti.CurrentAlgebra
