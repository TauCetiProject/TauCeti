/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ContinuousDual
public import TauCeti.Algebra.Lie.Current.MaurerCartan.Lift
public import TauCeti.Algebra.Lie.Extension.Topology
public import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import TauCeti.LinearAlgebra.PerfectPairing.Finite

/-!
# Formal connections and the dual of the affine central extension

Let `L` be a Lie algebra over a commutative ring `k`, let `κ` be an invariant symmetric bilinear
form on `L`, and let `ĝ = L((t)) ⊕ k K` be the central extension of the formal currents of level
`κ`, whose bracket is

`⁅x, y⁆ = [x, y] - Res κ(x dy) K`

for currents `x` and `y`. It is the extension `LieAlgebra.ofTwoCocycle` by the residue cocycle
`TauCeti.CurrentAlgebra.twoCocycleOfBilinear` of the form `-κ`, and it carries the product of the
order topology on the currents and the discrete topology on `k`.

Let `S` be a commutative `k`-algebra, for instance `k` itself. A current `A ∈ S((t)) ⊗ L` over `S`
and a scalar `c ∈ S` define the operator `c d + A dt` on the punctured disc over `S`, a formal
connection when `c = 1`, and also the `S`-valued continuous linear functional

`λ_(A, c)(x + a K) = Res κ(A, x) dt + a c`

on `ĝ` (`TauCeti.CurrentAlgebra.affineFunctional`), for the `S((t))`-bilinear extension of `κ`. Its
value `c` at the central element `K` is its level. If the extension of `κ` identifies `S((t)) ⊗ L`
with its dual and `S` is discrete, then these are all the continuous linear maps from `ĝ` to `S`,
each for exactly one pair `(A, c)`. In particular the connections `d + A dt` over `S` are then the
hyperplane of level one (`TauCeti.CurrentAlgebra.levelHyperplaneEquiv`, for `c = 1`).

For `S = k` the hypothesis on `κ` holds if `L` is finitely presented as a `k`-module and `κ`
identifies it with its dual (`TauCeti.CurrentAlgebra.bijective_baseChange_of_bijective`), and the
connections are then the hyperplane of level one in the continuous dual of `ĝ`. It holds for every
`S` if `L` is projective and `κ` identifies it with its dual; then `L` is finitely generated
(`TauCeti.CurrentAlgebra.affineFunctional_bijective_of_bijective`).

Over `S = k` the coadjoint action of `ĝ` on these functionals is the infinitesimal gauge action,
without these hypotheses. For `v ∈ ĝ` over the current `x`,

`⁅v, λ_(A, c)⁆ = λ_([x, A] - c x', 0)`

(`TauCeti.CurrentAlgebra.lie_affineFunctional`), and for `c = 1` the current `[x, A] - x'` is the
motion of `d + A dt` under the infinitesimal left gauge transformation `x`. The same holds for the
automorphisms of `ĝ` which lift a Maurer–Cartan pair `(φ, θ)`, such as the adjoint action and the
logarithmic derivative of a loop preserving `κ`: they carry `λ_(A, c)` to `λ_(φ A - c θ, c)`
(`TauCeti.CurrentAlgebra.affineFunctional_maurerCartanLiftEquiv`).

## Main definitions

* `TauCeti.CurrentAlgebra.affineFunctional`: the functional `λ_(A, c)`.
* `TauCeti.CurrentAlgebra.affineFunctionalEquiv`: the continuous linear maps from `ĝ` to a discrete
  `S` are the pairs `(A, c)`, if the `S((t))`-bilinear extension of `κ` identifies `S((t)) ⊗ L` with
  its dual.
* `TauCeti.CurrentAlgebra.levelHyperplaneEquiv`: under the same hypotheses, the functionals of level
  `c` are the operators `c d + A dt`.

## Main results

* `TauCeti.CurrentAlgebra.affineFunctional_map`: the functional is natural in the algebra `S`.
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
open LieAlgebra.ofTwoCocycle (centralElement proj inl extendLinearMap extendLinearMap_apply
  extendLinearMap_add extendLinearMap_smul continuous_extendLinearMap)
open scoped TensorProduct LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] {κ : LinearMap.BilinForm k L}
  (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

local notation "C" => currentAlgebra k L
local notation "cκ" => twoCocycleOfBilinear k L (-κ) hκ.neg hκs.neg
local notation "ĝ" => LieAlgebra.ofTwoCocycle cκ

/-! ### The functionals -/

section Functional

variable {S : Type*} [CommRing S] [Algebra k S] [TopologicalSpace S] [ContinuousAdd S]
  [ContinuousConstSMul S S]

/-- The continuous linear functional `x + a K ↦ Res κ(A, x) dt + a c` on the central extension of
level `κ`, with values in a commutative `k`-algebra `S`, attached to a current `A` over `S` and a
scalar `c` of `S`. For `c = 1` it is the functional of the formal connection `d + A dt` over `S`. -/
def affineFunctional : (S⸨X⸩ ⊗[k] L) × S →ₗ[S] (ĝ →L[k] S) where
  toFun p :=
    ⟨extendLinearMap cκ (residueFunctional κ S p.1).toLinearMap p.2,
      continuous_extendLinearMap cκ (residueFunctional κ S p.1).continuous p.2⟩
  map_add' p q := ContinuousLinearMap.coe_injective <| by simp [extendLinearMap_add]
  map_smul' r p := ContinuousLinearMap.coe_injective <| by simp [← extendLinearMap_smul]

/-- The functional of `(A, c)` in terms of the two coordinates of the extension. -/
theorem affineFunctional_apply (p : (S⸨X⸩ ⊗[k] L) × S) (v : ĝ) :
    affineFunctional hκ hκs p v = relativeResidueProductPairing κ S p.1 (proj cκ v) +
      TrivialLieModule.equiv k C k ((ofProd cκ).symm v).2 • p.2 := by
  simp [affineFunctional, extendLinearMap_apply]

/-- The value of the functional of `(A, c)` at `x + a K` is `Res κ(A, x) dt + a c`. -/
@[simp]
theorem affineFunctional_ofProd (p : (S⸨X⸩ ⊗[k] L) × S) (x : C) (a : TrivialLieModule k C k) :
    affineFunctional hκ hκs p (ofProd cκ (x, a)) =
      relativeResidueProductPairing κ S p.1 x + TrivialLieModule.equiv k C k a • p.2 := by
  simp [affineFunctional_apply]

/-- The level of the functional of `(A, c)`, its value at the central element `K`, is `c`. -/
@[simp]
theorem affineFunctional_centralElement (p : (S⸨X⸩ ⊗[k] L) × S) :
    affineFunctional hκ hκs p (centralElement cκ) = p.2 := by
  simp [affineFunctional_apply]

/-- The functional is natural in the coefficient algebra. -/
@[simp]
theorem affineFunctional_map {T : Type*} [CommRing T] [Algebra k T] [TopologicalSpace T]
    [ContinuousAdd T] [ContinuousConstSMul T T] (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) (c : S) (v : ĝ) :
    affineFunctional hκ hκs
        (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A, g c) v =
      g (affineFunctional hκ hκs (A, c) v) := by
  simp [affineFunctional_apply]

/-- The functional of a connection `d + A dt` is natural in the coefficient algebra. -/
@[simp]
theorem affineFunctional_map_one {T : Type*} [CommRing T] [Algebra k T] [TopologicalSpace T]
    [ContinuousAdd T] [ContinuousConstSMul T T] (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) (v : ĝ) :
    affineFunctional hκ hκs
        (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A, 1) v =
      g (affineFunctional hκ hκs (A, 1) v) := by
  rw [← affineFunctional_map, map_one]

/-- The pair `(A, c)` is determined by its functional if the `S((t))`-bilinear extension of `κ` is
injective as a map to the dual. -/
theorem affineFunctional_injective
    (hκi : Function.Injective (LinearMap.BilinForm.baseChange S⸨X⸩ κ)) :
    Function.Injective (affineFunctional (S := S) hκ hκs) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦
    Prod.ext ((injective_iff_map_eq_zero _).1 (residueFunctional_injective hκi) _ ?_) ?_
  · ext x
    simpa using DFunLike.congr_fun hp (ofProd cκ (x, 0))
  · simpa using DFunLike.congr_fun hp (centralElement cκ)

/-- **The functional of `(A, c)` on a bracket.** For `v` over the current `x` and `w` over the
current `y`, the value at `⁅v, w⁆` is `Res κ(c x' + [A, x], y) dt`, where `x` and `x'` are regarded
as currents over `S`. For `c = 1` the current `x' + [A, x]` is the covariant derivative of `x`. -/
theorem affineFunctional_lie (p : (S⸨X⸩ ⊗[k] L) × S) (v w : ĝ) :
    affineFunctional hκ hκs p ⁅v, w⁆ =
      relativeResidueProductPairing κ S
        (p.2 • LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId k S)) LieHom.id
            (vectorFieldDerivation k L 1 (proj cκ v)) +
          ⁅p.1, LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId k S)) LieHom.id
            (proj cκ v)⁆) (proj cκ w) := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (ofProd cκ).surjective v
  obtain ⟨⟨y, b⟩, rfl⟩ := (ofProd cκ).surjective w
  rw [relativeResidueProductPairing_smul_vectorFieldDerivation_add_lie_left hκ]
  simp [affineFunctional_apply, LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero, sub_eq_add_neg,
    mul_comm p.2, Algebra.smul_def]

end Functional

/-! ### The continuous dual of the extension -/

section Dual

variable {S : Type*} [CommRing S] [Algebra k S] [TopologicalSpace S] [DiscreteTopology S]
  (hκb : Function.Bijective (LinearMap.BilinForm.baseChange S⸨X⸩ κ))

include hκb in
/-- If the `S((t))`-bilinear extension of `κ` identifies `S((t)) ⊗ L` with its dual, then every
continuous linear map from the central extension to `S`, for the discrete topology on `S`, is the
functional of exactly one pair `(A, c)`. The form `κ` need not identify `L` with its dual, as for
`κ(x, y) = 2 x y` on `L = k = ℤ` and `S = ℚ`. -/
theorem affineFunctional_bijective : Function.Bijective (affineFunctional (S := S) hκ hκs) := by
  refine ⟨affineFunctional_injective hκ hκs hκb.1, fun ℓ ↦ ?_⟩
  obtain ⟨A, hA⟩ := (residueFunctional_bijective hκb).2 (ℓ.comp (inl cκ))
  refine ⟨(A, ℓ (centralElement cκ)), ?_⟩
  ext : 1
  · rw [← hA]
    ext x
    simp
  · simp

/-- If `L` is projective and `κ` identifies it with its dual, then over every commutative
`k`-algebra `S` the continuous linear maps from the central extension to `S`, for the discrete
topology on `S`, are the functionals of the pairs `(A, c)`, each of exactly one. The module `L` is
then finitely generated, since `κ` is a perfect pairing of projective modules. -/
theorem affineFunctional_bijective_of_bijective [Module.Projective k L]
    (h : Function.Bijective κ) : Function.Bijective (affineFunctional (S := S) hκ hκs) :=
  have : κ.IsPerfPair := ⟨h, by
    rwa [← LinearMap.isSymm_iff_eq_flip.1 (LinearMap.BilinForm.isSymm_iff.1 hκs)]⟩
  have := LinearMap.IsPerfPair.finite_right_of_projective κ
  affineFunctional_bijective hκ hκs (LinearMap.IsPerfPair.bijective_left _)

/-- **The continuous dual of the affine central extension.** If the `S((t))`-bilinear extension of
`κ` identifies `S((t)) ⊗ L` with its dual and `S` is discrete, then
`(A, c) ↦ (x + a K ↦ Res κ(A, x) dt + a c)` identifies the pairs of a current over `S` and a scalar
of `S` with the continuous linear maps from the central extension of level `κ` to `S`. For `S = k`
this is the continuous dual, and the hypothesis holds if `L` is finitely presented and `κ`
identifies it with its dual, by `TauCeti.CurrentAlgebra.bijective_baseChange_of_bijective`. -/
def affineFunctionalEquiv : ((S⸨X⸩ ⊗[k] L) × S) ≃ₗ[S] (ĝ →L[k] S) :=
  LinearEquiv.ofBijective _ (affineFunctional_bijective hκ hκs hκb)

/-- The description of the continuous functionals sends a pair to its functional. -/
@[simp]
theorem affineFunctionalEquiv_apply (p : (S⸨X⸩ ⊗[k] L) × S) :
    affineFunctionalEquiv hκ hκs hκb p = affineFunctional hκ hκs p := by
  rw [affineFunctionalEquiv, LinearEquiv.ofBijective_apply]

/-- The pair of a continuous functional represents it. -/
@[simp]
theorem affineFunctional_affineFunctionalEquiv_symm (ℓ : ĝ →L[k] S) :
    affineFunctional hκ hκs ((affineFunctionalEquiv hκ hκs hκb).symm ℓ) = ℓ := by
  rw [← affineFunctionalEquiv_apply hκ hκs hκb, LinearEquiv.apply_symm_apply]

/-- The pair representing the functional of `(A, c)` is `(A, c)`. -/
@[simp]
theorem affineFunctionalEquiv_symm_affineFunctional (p : (S⸨X⸩ ⊗[k] L) × S) :
    (affineFunctionalEquiv hκ hκs hκb).symm (affineFunctional hκ hκs p) = p := by
  rw [← affineFunctionalEquiv_apply hκ hκs hκb, LinearEquiv.symm_apply_apply]

/-- The scalar of a continuous functional is its level, the value at the central element. -/
@[simp]
theorem affineFunctionalEquiv_symm_snd (ℓ : ĝ →L[k] S) :
    ((affineFunctionalEquiv hκ hκs hκb).symm ℓ).2 = ℓ (centralElement cκ) := by
  rw [← affineFunctional_centralElement hκ hκs, affineFunctional_affineFunctionalEquiv_symm]

/-- The current of a continuous functional represents its restriction to the currents. -/
@[simp]
theorem affineFunctionalEquiv_symm_fst (ℓ : ĝ →L[k] S) :
    ((affineFunctionalEquiv hκ hκs hκb).symm ℓ).1 =
      (residueFunctionalEquiv hκb).symm (ℓ.comp (inl cκ)) := by
  rw [LinearEquiv.eq_symm_apply, residueFunctionalEquiv_apply]
  ext x
  have h := DFunLike.congr_fun
    (affineFunctional_affineFunctionalEquiv_symm hκ hκs hκb ℓ) (ofProd cκ (x, 0))
  rw [affineFunctional_ofProd] at h
  simpa using h

/-- **Connections are a hyperplane in the dual of the affine central extension.** If the
`S((t))`-bilinear extension of `κ` identifies `S((t)) ⊗ L` with its dual and `S` is discrete, then
for every scalar `c` of `S` the map `A ↦ (x + a K ↦ Res κ(A, x) dt + a c)` is a bijection from the
currents over `S`, that is from the operators `c d + A dt`, onto the continuous linear maps to `S`
of level `c`, those with value `c` at the central element `K`. For `c = 1` these are the formal
connections `d + A dt` over `S` and the hyperplane of level one. For `S = k` the hypothesis holds if
`L` is finitely presented and `κ` identifies it with its dual, by
`TauCeti.CurrentAlgebra.bijective_baseChange_of_bijective`. -/
def levelHyperplaneEquiv (c : S) :
    S⸨X⸩ ⊗[k] L ≃ {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = c} where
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
theorem coe_levelHyperplaneEquiv_apply (c : S) (A : S⸨X⸩ ⊗[k] L) :
    (levelHyperplaneEquiv hκ hκs hκb c A : ĝ →L[k] S) = affineFunctional hκ hκs (A, c) :=
  (rfl)

/-- The operator of a functional of level `c` is given by the current which represents the
restriction of the functional to the currents. -/
theorem levelHyperplaneEquiv_symm_apply (c : S) (ℓ : {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = c}) :
    (levelHyperplaneEquiv hκ hκs hκb c).symm ℓ =
      (residueFunctionalEquiv hκb).symm (ℓ.val.comp (inl cκ)) := by
  rw [levelHyperplaneEquiv, Equiv.coe_fn_symm_mk, affineFunctionalEquiv_symm_fst]

/-- The operator of a functional of level `c` represents it. -/
@[simp]
theorem affineFunctional_levelHyperplaneEquiv_symm (c : S)
    (ℓ : {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = c}) :
    affineFunctional hκ hκs ((levelHyperplaneEquiv hκ hκs hκb c).symm ℓ, c) = ℓ := by
  rw [← coe_levelHyperplaneEquiv_apply hκ hκs hκb, Equiv.apply_symm_apply]

/-- The operator representing the functional of `c d + A dt` is given by `A`. -/
@[simp]
theorem levelHyperplaneEquiv_symm_mk_affineFunctional (c : S) (A : S⸨X⸩ ⊗[k] L)
    (h : affineFunctional hκ hκs (A, c) (centralElement cκ) = c) :
    (levelHyperplaneEquiv hκ hκs hκb c).symm ⟨affineFunctional hκ hκs (A, c), h⟩ = A :=
  (levelHyperplaneEquiv hκ hκs hκb c).symm_apply_eq.2 (Subtype.ext (by simp))

end Dual

/-! ### The coadjoint action -/

section Coadjoint

variable [TopologicalSpace k] [ContinuousAdd k] [ContinuousConstSMul k k]

/-- **The coadjoint action is the infinitesimal gauge action.** An element `v` of the central
extension over the current `x` carries the functional of `(A, c)` to that of `([x, A] - c x', 0)`.
For `c = 1` the current `[x, A] - x'` is the motion of the connection `d + A dt` under the
infinitesimal left gauge transformation `x`. -/
theorem lie_affineFunctional (p : C × k) (v : ĝ) :
    ⁅v, (affineFunctional hκ hκs p : Dual k ĝ)⁆ =
      affineFunctional hκ hκs
        (⁅proj cκ v, p.1⁆ - p.2 • vectorFieldDerivation k L 1 (proj cκ v), 0) := by
  refine LinearMap.ext fun w ↦ ?_
  have h : residueProductPairing k L κ ⁅p.1, proj cκ v⁆ (proj cκ w) =
      -residueProductPairing k L κ ⁅proj cκ v, p.1⁆ (proj cκ w) := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply]
  rw [Dual.lie_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    affineFunctional_lie, affineFunctional_apply]
  simp [-LieAlgebra.ofTwoCocycle.proj_apply, LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor,
    HahnSeries.mapAlgHom_id, h, sub_eq_add_neg]

/-- **The lift of a Maurer–Cartan pair acts by a gauge transformation.** Let `(φ, θ)` be a
Maurer–Cartan pair for `-κ`, such as the adjoint action and the logarithmic derivative of a loop
preserving `κ`. The value of the functional of `(φ A - c θ, c)` at the image of `v` under the lift
of the pair to the central extension is the value of the functional of `(A, c)` at `v`. -/
theorem affineFunctional_maurerCartanLiftEquiv {φ : C ≃ₗ⁅k⁆ C} {θ : C}
    (h : IsMaurerCartanPair (-κ) φ θ) (A : C) (c : k) (v : ĝ) :
    affineFunctional hκ hκs (φ A - c • θ, c) (maurerCartanLiftEquiv hκ.neg hκs.neg h v) =
      affineFunctional hκ hκs (A, c) v := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (ofProd cκ).surjective v
  have hφ : residueProductPairing k L κ (φ A) (φ x) = residueProductPairing k L κ A x := by
    simpa using h.residueProductPairing_map_map A x
  simp [hφ]
  ring

end Coadjoint

end TauCeti.CurrentAlgebra
