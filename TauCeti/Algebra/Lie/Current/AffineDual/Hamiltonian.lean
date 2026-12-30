/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffineDual.Basic
public import TauCeti.Algebra.Lie.Current.AffinePoisson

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
none of the three hypotheses above.

The value of `H_v` at a connection over any commutative `k`-algebra `S` is the value at `v` of the
`S`-valued functional of the connection
(`TauCeti.CurrentAlgebra.evalConnection_affineHamiltonian`).

## Main definitions

* `TauCeti.CurrentAlgebra.affineHamiltonian`: the function `H_v` of an element `v` of `ĝ`.
* `TauCeti.CurrentAlgebra.levelOneLiftEquiv`: the universal property of the functions on
  connections.

## Main results

* `TauCeti.CurrentAlgebra.affinePoisson_affineHamiltonian_affineHamiltonian`: the affine Poisson
  bracket is the Lie–Poisson bracket.
* `TauCeti.CurrentAlgebra.evalConnection_affineHamiltonian`: the value of `H_v` at `d + A dt` is the
  value at `v` of the functional of `d + A dt`, over every commutative `k`-algebra.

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
open LieAlgebra.ofTwoCocycle (centralElement proj inl extendLinearMap_apply
  extendContinuousLinearMap extendContinuousLinearMap_comp_inl)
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
def affineHamiltonian : ĝ →L[k] LaurentCoordinateAlgebra ι k :=
  extendContinuousLinearMap cκ ⟨hamiltonian b, continuous_hamiltonian b⟩ 1

/-- The function of an element of the extension in terms of its two coordinates. -/
theorem affineHamiltonian_apply (v : ĝ) :
    affineHamiltonian b hκ hκs v = hamiltonian b (proj cκ v) +
      algebraMap k _ (TrivialLieModule.equiv k C k ((ofProd cκ).symm v).2) := by
  simp [affineHamiltonian, extendLinearMap_apply, Algebra.algebraMap_eq_smul_one]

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

/-- The restriction of `v ↦ H_v` to the currents is `x ↦ H_x`. -/
@[simp]
theorem affineHamiltonian_comp_inl :
    (affineHamiltonian b hκ hκs).comp (inl cκ) = ⟨hamiltonian b, continuous_hamiltonian b⟩ :=
  extendContinuousLinearMap_comp_inl cκ _ _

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
  [IsLinearTopology S S] [CompleteSpace S] [T2Space S]

/-- If a continuous linear map `ℓ` on the central extension has level one, then the extension of its
restriction to the currents along `x ↦ H_x` extends `ℓ` itself: it takes `H_v` to `ℓ v`. -/
@[simp]
theorem hamiltonianLift_comp_inl_affineHamiltonian {ℓ : ĝ →L[k] S}
    (hℓ : ℓ (centralElement cκ) = 1) (v : ĝ) :
    hamiltonianLift b (ℓ.comp (inl cκ)) (affineHamiltonian b hκ hκs v) = ℓ v := by
  have h : (hamiltonianLift b (ℓ.comp (inl cκ))).toLinearMap ∘ₗ
      (affineHamiltonian b hκ hκs).toLinearMap = ℓ.toLinearMap := by
    ext : 1
    · exact LinearMap.ext fun x ↦ by simp
    · simp [hℓ]
  simpa using LinearMap.congr_fun h v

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

/-! ### The values at connections -/

/-- **The value of `H_v` at a connection** `d + A dt` over a commutative `k`-algebra is the value at
`v` of the functional of the connection. -/
@[simp]
theorem evalConnection_affineHamiltonian {S : Type*} [CommRing S] [Algebra k S]
    [TopologicalSpace S] [ContinuousAdd S] [ContinuousConstSMul S S] (A : S⸨X⸩ ⊗[k] L) (v : ĝ) :
    evalConnection b κ A (affineHamiltonian b hκ hκs v) = affineFunctional hκ hκs (A, 1) v := by
  simp [affineHamiltonian_apply, affineFunctional_apply, Algebra.algebraMap_eq_smul_one]

end TauCeti.CurrentAlgebra
