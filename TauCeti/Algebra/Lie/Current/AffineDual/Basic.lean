/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ContinuousDual
public import TauCeti.Algebra.Lie.Current.MaurerCartan.Lift
public import TauCeti.Algebra.Lie.Current.Positive
public import TauCeti.Algebra.Lie.Extension.Topology
public import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Formal connections and the dual of the affine central extension

Let `L` be a Lie algebra over a commutative ring `k`, let `κ` be an invariant symmetric bilinear
form on `L`, and let `ĝ = L((t)) ⊕ k K` be the central extension of the formal currents of level
`κ`, whose bracket is

`⁅x, y⁆ = [x, y] - Res κ(x dy) K`

for currents `x` and `y`. It is the extension `LieAlgebra.ofTwoCocycle` by the residue cocycle
`TauCeti.CurrentAlgebra.twoCocycleOfBilinear` of the form `-κ`, and it carries the product of the
order topology on the currents and the discrete topology on `k`.

A current `A` and a scalar `c` define the operator `c d + A dt` on the punctured disc, a formal
connection when `c = 1`, and also the continuous linear functional

`λ_(A, c)(x + a K) = Res κ(A, x) dt + a c`

on `ĝ` (`TauCeti.CurrentAlgebra.affineFunctional`). Its value `c` at the central element `K` is its
level. If `L` is finitely presented as a `k`-module, `κ` identifies `L` with its dual, and `k` is
discrete, then these are all the continuous functionals on `ĝ`, each for exactly one pair `(A, c)`.
In particular the connections `d + A dt` are then the hyperplane of the functionals of level one in
the continuous dual of `ĝ` (`TauCeti.CurrentAlgebra.levelHyperplaneEquiv`, for `c = 1`).

On these functionals the coadjoint action of `ĝ` is the infinitesimal gauge action, without these
hypotheses. For `v ∈ ĝ` over the current `x`,

`⁅v, λ_(A, c)⁆ = λ_([x, A] - c x', 0)`

(`TauCeti.CurrentAlgebra.lie_affineFunctional`), and for `c = 1` the current `[x, A] - x'` is the
motion of `d + A dt` under the infinitesimal left gauge transformation `x`. The same holds for the
automorphisms of `ĝ` which lift a Maurer–Cartan pair `(φ, θ)`, such as the adjoint action and the
logarithmic derivative of a loop preserving `κ`: they carry `λ_(A, c)` to `λ_(φ A - c θ, c)`
(`TauCeti.CurrentAlgebra.affineFunctional_maurerCartanLiftEquiv`).

## Main definitions

* `TauCeti.CurrentAlgebra.affineFunctional`: the functional `λ_(A, c)`.
* `TauCeti.CurrentAlgebra.affineFunctionalEquiv`: the continuous dual of `ĝ` is `L((t)) × k`, if `L`
  is finitely presented and self-dual under `κ`, and `k` is discrete.
* `TauCeti.CurrentAlgebra.levelHyperplaneEquiv`: under the same hypotheses, the functionals of level
  `c` are the operators `c d + A dt`.

## Main results

* `TauCeti.CurrentAlgebra.affineFunctional_lie`: `λ_(A, c)(⁅v, w⁆) = Res κ(c x' + [A, x], y) dt` for
  `v` over `x` and `w` over `y`.
* `TauCeti.CurrentAlgebra.lie_affineFunctional`: the coadjoint action.
* `TauCeti.CurrentAlgebra.affineFunctional_maurerCartanLiftEquiv`: the action of the lifts of
  Maurer–Cartan pairs.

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

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] {κ : LinearMap.BilinForm k L}
  (hκ : κ.lieInvariant L) (hκs : κ.IsSymm) [TopologicalSpace k]

local notation "C" => currentAlgebra k L
local notation "cκ" => twoCocycleOfBilinear k L (-κ) hκ.neg hκs.neg
local notation "ĝ" => LieAlgebra.ofTwoCocycle cκ

/-! ### The functionals -/

section Functional

variable [ContinuousAdd k] [ContinuousConstSMul k k]

/-- The continuous linear functional `x + a K ↦ Res κ(A, x) dt + a c` on the central extension of
level `κ`, attached to a current `A` and a scalar `c`. For `c = 1` it is the functional of the
formal connection `d + A dt`. -/
def affineFunctional : C × k →ₗ[k] (ĝ →L[k] k) where
  toFun p :=
    { toLinearMap := residueProductPairing k L κ p.1 ∘ₗ (proj cκ : ĝ →ₗ[k] C) +
        centralCoordinateForm (-κ) hκ.neg hκs.neg p.2
      cont := (((residueFunctional κ p.1).continuous.comp
        (LieAlgebra.ofTwoCocycle.continuous_ofProd_symm_fst cκ)).add
          ((LieAlgebra.ofTwoCocycle.isLocallyConstant_snd cκ).comp
            fun a ↦ p.2 * TrivialLieModule.equiv k C k a).continuous).congr fun v ↦ by
              simp [centralCoordinateForm_apply] }
  map_add' p q := by ext v; simp [centralCoordinateForm_apply, add_mul]; ring
  map_smul' r p := by ext v; simp [centralCoordinateForm_apply, mul_assoc, mul_add]

/-- The functional of `(A, c)` in terms of the two coordinates of the extension. -/
theorem affineFunctional_apply (p : C × k) (v : ĝ) :
    affineFunctional hκ hκs p v = residueProductPairing k L κ p.1 (proj cκ v) +
      p.2 * TrivialLieModule.equiv k C k ((ofProd cκ).symm v).2 := by
  simp [affineFunctional, centralCoordinateForm_apply]

/-- The value of the functional of `(A, c)` at `x + a K` is `Res κ(A, x) dt + a c`. -/
@[simp]
theorem affineFunctional_ofProd (p : C × k) (x : C) (a : TrivialLieModule k C k) :
    affineFunctional hκ hκs p (ofProd cκ (x, a)) =
      residueProductPairing k L κ p.1 x + p.2 * TrivialLieModule.equiv k C k a := by
  simp [affineFunctional_apply]

/-- The level of the functional of `(A, c)`, its value at the central element `K`, is `c`. -/
@[simp]
theorem affineFunctional_centralElement (p : C × k) :
    affineFunctional hκ hκs p (centralElement cκ) = p.2 := by
  simp [affineFunctional_apply]

/-- The functional of `(A, c)` determines its level `c`, and it determines `A` as soon as the
functional `x ↦ Res κ(A, x) dt` on the currents does. -/
private theorem affineFunctional_injective_of_residueFunctional
    (h : Function.Injective (residueFunctional κ)) :
    Function.Injective (affineFunctional hκ hκs) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ Prod.ext (h ?_) ?_
  · ext x
    simpa using DFunLike.congr_fun hp (ofProd cκ (x, 0))
  · simpa using DFunLike.congr_fun hp (centralElement cκ)

/-- The pair `(A, c)` is determined by its functional if `κ` is injective as a map to the dual and
the currents are separated, for instance if `L` is projective. -/
theorem affineFunctional_injective [T0Space C] (hκi : Function.Injective κ) :
    Function.Injective (affineFunctional hκ hκs) :=
  affineFunctional_injective_of_residueFunctional hκ hκs (residueFunctional_injective hκi)

end Functional

/-! ### The continuous dual of the extension -/

section Dual

variable [DiscreteTopology k] [Module.FinitePresentation k L] (hκb : Function.Bijective κ)

include hκb in
/-- If `L` is finitely presented and `κ` identifies it with its dual, then every continuous
functional on the central extension, for the discrete topology on `k`, is the functional of exactly
one pair `(A, c)`. -/
theorem affineFunctional_bijective : Function.Bijective (affineFunctional hκ hκs) := by
  have hb := residueFunctional_bijective hκb
  refine ⟨affineFunctional_injective_of_residueFunctional hκ hκs hb.1, fun ℓ ↦ ?_⟩
  obtain ⟨A, hA⟩ := hb.2 (ℓ.comp (inl cκ))
  refine ⟨(A, ℓ (centralElement cκ)), ContinuousLinearMap.ext fun v ↦ ?_⟩
  obtain ⟨⟨x, a⟩, rfl⟩ := (ofProd cκ).surjective v
  have hx : residueProductPairing k L κ A x = ℓ (ofProd cκ (x, 0)) := by
    simpa using DFunLike.congr_fun hA x
  rw [affineFunctional_ofProd, LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement cκ x a,
    map_add, map_smul, smul_eq_mul, mul_comm, hx]

/-- **The continuous dual of the affine central extension.** If `L` is finitely presented, `κ`
identifies it with its dual and `k` is discrete, then `(A, c) ↦ (x + a K ↦ Res κ(A, x) dt + a c)`
identifies the pairs of a current and a scalar with the continuous linear functionals on the central
extension of level `κ`. -/
def affineFunctionalEquiv : (C × k) ≃ₗ[k] (ĝ →L[k] k) :=
  LinearEquiv.ofBijective _ (affineFunctional_bijective hκ hκs hκb)

/-- The description of the continuous dual sends a pair to its functional. -/
@[simp]
theorem affineFunctionalEquiv_apply (p : C × k) :
    affineFunctionalEquiv hκ hκs hκb p = affineFunctional hκ hκs p :=
  (rfl)

/-- The pair of a continuous functional represents it. -/
@[simp]
theorem affineFunctional_affineFunctionalEquiv_symm (ℓ : ĝ →L[k] k) :
    affineFunctional hκ hκs ((affineFunctionalEquiv hκ hκs hκb).symm ℓ) = ℓ :=
  (affineFunctionalEquiv hκ hκs hκb).apply_symm_apply ℓ

/-- The pair representing the functional of `(A, c)` is `(A, c)`. -/
@[simp]
theorem affineFunctionalEquiv_symm_affineFunctional (p : C × k) :
    (affineFunctionalEquiv hκ hκs hκb).symm (affineFunctional hκ hκs p) = p :=
  (affineFunctionalEquiv hκ hκs hκb).symm_apply_apply p

/-- The scalar of a continuous functional is its level, the value at the central element. -/
@[simp]
theorem affineFunctionalEquiv_symm_snd (ℓ : ĝ →L[k] k) :
    ((affineFunctionalEquiv hκ hκs hκb).symm ℓ).2 = ℓ (centralElement cκ) := by
  rw [← affineFunctional_centralElement hκ hκs, affineFunctional_affineFunctionalEquiv_symm]

/-- The current of a continuous functional represents its restriction to the currents. -/
@[simp]
theorem affineFunctionalEquiv_symm_fst (ℓ : ĝ →L[k] k) :
    ((affineFunctionalEquiv hκ hκs hκb).symm ℓ).1 =
      (residueFunctionalEquiv hκb).symm (ℓ.comp (inl cκ)) := by
  rw [LinearEquiv.eq_symm_apply, residueFunctionalEquiv_apply]
  ext x
  have h := DFunLike.congr_fun
    (affineFunctional_affineFunctionalEquiv_symm hκ hκs hκb ℓ) (ofProd cκ (x, 0))
  rw [affineFunctional_ofProd] at h
  simpa using h

/-- **Connections are a hyperplane in the dual of the affine central extension.** If `L` is finitely
presented, `κ` identifies it with its dual and `k` is discrete, then for every scalar `c` the map
`A ↦ (x + a K ↦ Res κ(A, x) dt + a c)` is a bijection from the formal currents, that is from the
operators `c d + A dt`, onto the continuous functionals of level `c`, those with value `c` at the
central element `K`. For `c = 1` these are the formal connections `d + A dt` and the hyperplane of
level one. -/
def levelHyperplaneEquiv (c : k) : C ≃ {ℓ : ĝ →L[k] k // ℓ (centralElement cκ) = c} where
  toFun A := ⟨affineFunctional hκ hκs (A, c), by simp⟩
  invFun ℓ := ((affineFunctionalEquiv hκ hκs hκb).symm ℓ).1
  left_inv A := by simp
  right_inv ℓ := Subtype.ext <| by
    have h : (((affineFunctionalEquiv hκ hκs hκb).symm ℓ).1, c) =
        (affineFunctionalEquiv hκ hκs hκb).symm ℓ :=
      Prod.ext rfl (by rw [affineFunctionalEquiv_symm_snd, ℓ.property])
    dsimp only
    rw [h, affineFunctional_affineFunctionalEquiv_symm]

/-- The functional of the operator `c d + A dt`. -/
@[simp]
theorem coe_levelHyperplaneEquiv_apply (c : k) (A : C) :
    (levelHyperplaneEquiv hκ hκs hκb c A : ĝ →L[k] k) = affineFunctional hκ hκs (A, c) :=
  (rfl)

/-- The operator of a functional of level `c` is given by the current which represents the
restriction of the functional to the currents. -/
theorem levelHyperplaneEquiv_symm_apply (c : k) (ℓ : {ℓ : ĝ →L[k] k // ℓ (centralElement cκ) = c}) :
    (levelHyperplaneEquiv hκ hκs hκb c).symm ℓ =
      (residueFunctionalEquiv hκb).symm (ℓ.val.comp (inl cκ)) := by
  rw [levelHyperplaneEquiv, Equiv.coe_fn_symm_mk, affineFunctionalEquiv_symm_fst]

/-- The operator of a functional of level `c` represents it. -/
@[simp]
theorem affineFunctional_levelHyperplaneEquiv_symm (c : k)
    (ℓ : {ℓ : ĝ →L[k] k // ℓ (centralElement cκ) = c}) :
    affineFunctional hκ hκs ((levelHyperplaneEquiv hκ hκs hκb c).symm ℓ, c) = ℓ := by
  rw [← coe_levelHyperplaneEquiv_apply hκ hκs hκb, Equiv.apply_symm_apply]

/-- The operator representing the functional of `c d + A dt` is given by `A`. -/
@[simp]
theorem levelHyperplaneEquiv_symm_mk_affineFunctional (c : k) (A : C)
    (h : affineFunctional hκ hκs (A, c) (centralElement cκ) = c) :
    (levelHyperplaneEquiv hκ hκs hκb c).symm ⟨affineFunctional hκ hκs (A, c), h⟩ = A :=
  (levelHyperplaneEquiv hκ hκs hκb c).symm_apply_eq.2 (Subtype.ext (by simp))

end Dual

/-! ### The coadjoint action -/

section Coadjoint

variable [ContinuousAdd k] [ContinuousConstSMul k k]

/-- **The functional of `(A, c)` on a bracket.** For `v` over the current `x` and `w` over the
current `y`, the value at `⁅v, w⁆` is `Res κ(c x' + [A, x], y) dt`. For `c = 1` the current
`x' + [A, x]` is the covariant derivative of `x`. -/
theorem affineFunctional_lie (p : C × k) (v w : ĝ) :
    affineFunctional hκ hκs p ⁅v, w⁆ =
      residueProductPairing k L κ
        (p.2 • vectorFieldDerivation k L 1 (proj cκ v) + ⁅p.1, proj cκ v⁆) (proj cκ w) := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (ofProd cκ).surjective v
  obtain ⟨⟨y, b⟩, rfl⟩ := (ofProd cκ).surjective w
  rw [residueProductPairing_smul_vectorFieldDerivation_add_lie_left hκ]
  simp [affineFunctional_apply, LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero, sub_eq_add_neg]

/-- **The coadjoint action is the infinitesimal gauge action.** An element `v` of the central
extension over the current `x` carries the functional of `(A, c)` to that of `([x, A] - c x', 0)`.
For `c = 1` the current `[x, A] - x'` is the motion of the connection `d + A dt` under the
infinitesimal left gauge transformation `x`. -/
theorem lie_affineFunctional (p : C × k) (v : ĝ) :
    ⁅v, (affineFunctional hκ hκs p : Dual k ĝ)⁆ =
      affineFunctional hκ hκs
        (⁅proj cκ v, p.1⁆ - p.2 • vectorFieldDerivation k L 1 (proj cκ v), 0) := by
  ext w
  have h : residueProductPairing k L κ ⁅p.1, proj cκ v⁆ (proj cκ w) =
      -residueProductPairing k L κ ⁅proj cκ v, p.1⁆ (proj cκ w) := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply]
  rw [Dual.lie_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    affineFunctional_lie, affineFunctional_apply]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, h, zero_mul]
  ring

/-- **The lift of a Maurer–Cartan pair acts by a gauge transformation.** Let `(φ, θ)` be a
Maurer–Cartan pair for `-κ`, such as the adjoint action and the logarithmic derivative of a loop
preserving `κ`. The value of the functional of `(φ A - c θ, c)` at the image of `v` under the lift
of the pair to the central extension is the value of the functional of `(A, c)` at `v`. -/
theorem affineFunctional_maurerCartanLiftEquiv {φ : C ≃ₗ⁅k⁆ C} {θ : C}
    (h : IsMaurerCartanPair (-κ) φ θ) (p : C × k) (v : ĝ) :
    affineFunctional hκ hκs (φ p.1 - p.2 • θ, p.2) (maurerCartanLiftEquiv hκ.neg hκs.neg h v) =
      affineFunctional hκ hκs p v := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (ofProd cκ).surjective v
  have hφ : residueProductPairing k L κ (φ p.1) (φ x) = residueProductPairing k L κ p.1 x := by
    simpa using h.residueProductPairing_map_map p.1 x
  simp [hφ]
  ring

end Coadjoint

end TauCeti.CurrentAlgebra
