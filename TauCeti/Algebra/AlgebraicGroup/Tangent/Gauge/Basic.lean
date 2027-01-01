/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import TauCeti.RingTheory.Derivation.Convolution
import TauCeti.Algebra.Coalgebra.Convolution.Ideal

/-!
# Logarithmic derivatives of points and the gauge action

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, and
let `D` be an `R`-derivation of a commutative `R`-algebra `B`. A point `g ∈ G(B)`, an algebra map
`H → B`, can be differentiated along `D`: the composite `D ∘ g` is a derivation of `H` at the
point `g`. Translating it back to the identity by the convolution inverse gives the **right
logarithmic derivative**

`dlog g = (D ∘ g) ⋆ g⁻¹`,

a derivation of `H` at the counit, that is, a tangent vector in `Lie(G) (B)`
(`Derivation.pointRightLogDeriv`). For `G = GLₙ` this is the matrix `(Dg) g⁻¹`
(`TauCeti.GeneralLinear.tangentMatrix_pointRightLogDeriv`), and for `G = 𝔾ₘ` it is `Du / u`
(`TauCeti.MultiplicativeGroup.tangentLinearEquiv_pointRightLogDeriv`).

The logarithmic derivative is a crossed homomorphism for the adjoint action,
`dlog (g h) = dlog g + Ad g (dlog h)`, and it vanishes exactly on the horizontal points, those
with `D ∘ g = 0`. Twisting the adjoint action by it gives the **gauge action**

`gauge g A = Ad g A - dlog g`

of `G(B)` on tangent vectors `A`, which read as the connections `D + A` on the trivial
`G`-torsor over `B` (`Derivation.pointGauge`). It is a left action,
`gauge (g h) A = gauge g (gauge h A)`, and `g` carries `A` to `A'` exactly when `g` solves the
linear differential equation `D ∘ g = g ⋆ A - A' ⋆ g`. Both constructions are natural in `B`
along algebra maps intertwining the derivations, and in `G` along homomorphisms of affine groups.

For `B = R⸨t⸩` and `D = d/dt`, this is the gauge action of the formal loop group `G(R⸨t⸩)` on
connections `d + A dt` on the punctured formal disc, over every coefficient algebra `R`,
nonreduced ones included.

## Main definitions

* `Derivation.pointRightLogDeriv D g`: the right logarithmic derivative `(D ∘ g) ⋆ g⁻¹`.
* `Derivation.pointRightLogDerivLinearMap g`: the same as a `B`-linear map in `D`.
* `Derivation.pointGauge D g A`: the gauge action `Ad g A - dlog g`.
* `Derivation.pointGaugeMulAction D`: the gauge action as a `MulAction`, installed locally.
* `Derivation.pointGaugeStabilizer D A`: the stabilizer of the connection `D + A`.

## Main results

* `Derivation.pointRightLogDeriv_mul`: the crossed-homomorphism law.
* `Derivation.pointRightLogDeriv_smul`, `Derivation.zero_pointRightLogDeriv`: compatibility with
  rescaling the derivation, and vanishing for the zero derivation.
* `Derivation.toConv_comp_toLinearMap_inv`: the derivative of the inverse of a point.
* `Derivation.pointRightLogDeriv_eq_zero_iff`: `dlog g = 0` exactly when `D ∘ g = 0`.
* `Derivation.pointRightLogDeriv_mapValue_ofId`: `dlog g = 0` for a constant point `g`.
* `Derivation.algEquivSelf_pointRightLogDeriv_apply_mem`: if `D` maps the coordinates of `g` into
  an ideal, then `dlog g` has its values in that ideal.
* `Derivation.pointRightLogDeriv_mem_lieSubalgebra`: the logarithmic derivative of a point of a
  closed subgroup lies in the Lie algebra of the subgroup.
* `Derivation.pointGauge_mem_lieSubalgebra`: the gauge action of a closed subgroup preserves the
  connection forms with values in its Lie algebra.
* `Derivation.mapValue_pointRightLogDeriv`, `Derivation.mapValue_pointGauge`: naturality in
  the coefficient algebra.
* `Derivation.derivationComp_pointRightLogDeriv`, `Derivation.derivationComp_pointGauge`:
  naturality in the group.
* `Derivation.pointGauge_one`, `Derivation.pointGauge_mul`: the gauge action is a left action.
* `Derivation.pointGauge_smul_smul`: compatibility with rescaling the derivation.
* `Derivation.zero_pointGauge`: for the zero derivation the gauge action is the adjoint action.
* `Derivation.pointGauge_eq_iff`: gauge transformations are the solutions of a linear
  differential equation.
* `Derivation.pointGauge_mapDomain_eq_iff`, `Derivation.comap_pointGaugeStabilizer_derivationComp`,
  `Derivation.ker_mapDomain_le_pointGaugeStabilizer`: a group homomorphism with injective
  differential detects gauge transformations, and its kernel fixes every connection.
* `Derivation.mul_mul_inv_mem_pointGaugeStabilizer`: gauge transformations of two connections to
  the same connection conjugate the arrows between them into its stabilizer.
* `Derivation.pointGauge_of_isCocomm`: for a commutative group the gauge action is translation
  by `-dlog g`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4, (1.2-4), and §1.2.6, (1.2-7).
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §1.1, (1.2). The derivative term is printed there as `g⁻¹ · d(g)`, a left logarithmic
  derivative. This file uses the right logarithmic derivative `(Dg) g⁻¹`, as in (1.2-4) of the
  first reference.
-/

public section

open TauCeti WithConv

namespace Derivation

section CommSemiring

variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommSemiring B] [Algebra R B] (D : Derivation R B B)

/-- The convolution `(D ∘ g) ⋆ g⁻¹` satisfies the Leibniz rule at the counit:
composed with the multiplication of `H` it is `1 ⊠ δ + δ ⊠ 1`. -/
private lemma toConv_dlog_comp_mul' (g : WithConv (H →ₐ[R] B)) :
    toConv ((toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv ∘ₗ LinearMap.mul' R H) =
      mulTensor 1 (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
          toConv (g⁻¹).ofConv.toLinearMap) +
        mulTensor (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
          toConv (g⁻¹).ofConv.toLinearMap) 1 := by
  have h := LinearMap.convMul_comp_coalgHom_distrib
    (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)) (toConv ((g⁻¹).ofConv.toLinearMap))
    (_root_.Bialgebra.mulCoalgHom R H)
  have hmul : (_root_.Bialgebra.mulCoalgHom R H).toLinearMap = LinearMap.mul' R H :=
    _root_.Bialgebra.toLinearMap_mulCoalgHom
  rw [hmul] at h
  rw [h, toConv_ofConv, ofConv_toConv, LinearMap.comp_assoc,
    D.toConv_comp_toLinearMap_comp_mul' g.ofConv,
    ofConv_toConv, AlgHom.toConv_toLinearMap_comp_mul' (g⁻¹).ofConv, add_mul,
    WithConv.mulTensor_convMul, WithConv.mulTensor_convMul, algHom_toConv_mul_toConv_inv]

/-- **The right logarithmic derivative of a point** `g ∈ G(B)` along a derivation `D` of `B`:
the tangent vector `dlog g = (D ∘ g) ⋆ g⁻¹` at the identity, obtained by translating the
derivative `D ∘ g` of `g` back to the identity by the convolution inverse of `g`. -/
noncomputable def pointRightLogDeriv (g : WithConv (H →ₐ[R] B)) :
    Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  ofConvLeibnizOfApplyOneEqZero
    (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap)
    -- Both factors evaluate at `1` factorwise since `comul 1 = 1 ⊗ 1`, and `D 1 = 0`.
    (by simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def])
    (toConv_dlog_comp_mul' D g)

/-- The right logarithmic derivative is the convolution `(D ∘ g) ⋆ g⁻¹`, transported into the
counit algebra. -/
theorem pointRightLogDeriv_apply (g : WithConv (H →ₐ[R] B)) (a : H) :
    D.pointRightLogDeriv g a = (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm
      ((toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv a) :=
  ofConvLeibnizOfApplyOneEqZero_apply _ _ _ a

/-- The right logarithmic derivative, valuewise in the coefficient algebra. -/
theorem algEquivSelf_pointRightLogDeriv_apply (g : WithConv (H →ₐ[R] B)) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B (D.pointRightLogDeriv g a) =
      (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv a := by
  rw [pointRightLogDeriv_apply, AlgEquiv.apply_symm_apply]

/-- If `D` maps all coordinates of the point `g` into an ideal `I`, then the logarithmic derivative
`dlog g = (D ∘ g) ⋆ g⁻¹` has all its values in `I`. -/
theorem algEquivSelf_pointRightLogDeriv_apply_mem {I : Ideal B} {g : WithConv (H →ₐ[R] B)}
    (hg : ∀ a, D (g.ofConv a) ∈ I) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B (D.pointRightLogDeriv g a) ∈ I := by
  rw [algEquivSelf_pointRightLogDeriv_apply]
  exact Ideal.mul_top I ▸ LinearMap.convMul_apply_mem_ideal_mul (I := I) (J := ⊤) hg
    (fun _ ↦ Submodule.mem_top) a

/-- The right logarithmic derivative, read in the coefficient algebra, is the convolution
`(D ∘ g) ⋆ g⁻¹`. -/
theorem toConv_algEquivSelf_comp_pointRightLogDeriv (g : WithConv (H →ₐ[R] B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        ↑(D.pointRightLogDeriv g)) =
      toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
    algEquivSelf_pointRightLogDeriv_apply]

/-- Two tangent vectors agree exactly when they agree after identifying the counit algebra with
the coefficient algebra. -/
private lemma toConv_algEquivSelf_comp_inj
    {d d' : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (d : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (d' : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) ↔ d = d' :=
  ⟨fun h => Derivation.ext fun a => (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    (LinearMap.congr_fun (congrArg ofConv h) a), fun h => h ▸ rfl⟩

/-- The adjoint action of a point `g ∈ G(B)`, read in the coefficient algebra, is the
convolution conjugation `g ⋆ d ⋆ g⁻¹`. -/
theorem toConv_algEquivSelf_comp_adDerivation (g : WithConv (H →ₐ[R] B))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        ↑(adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) d)) =
      toConv g.ofConv.toLinearMap *
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ ↑d) *
          toConv (g⁻¹).ofConv.toLinearMap := by
  -- The distributivity lemma is stated for the linear map of an `AlgHom`, so first
  -- rewrite the linear map of the `AlgEquiv` as that of its underlying `AlgHom`.
  rw [coe_adDerivation_linearMap, ← map_inv, ← AlgEquiv.toLinearEquiv_toLinearMap,
    ← AlgEquiv.toAlgHom_toLinearMap, LinearMap.algHom_comp_convMul_distrib, ofConv_toConv,
    LinearMap.algHom_comp_convMul_distrib, ofConv_toConv, toConv_ofConv]
  simp only [AlgEquiv.toAlgHom_toLinearMap, WithConv.algEquivSelf_comp_pointsMulEquiv_symm]

/-- The convolution powers of `Ad g d`, read in the coefficient algebra, are the convolution
conjugates `g ⋆ dⁿ ⋆ g⁻¹` of the convolution powers of `d`. -/
theorem toConv_algEquivSelf_comp_adDerivation_pow (g : WithConv (H →ₐ[R] B))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) (n : ℕ) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        ↑(adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) d)) ^ n =
      toConv g.ofConv.toLinearMap *
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ ↑d) ^ n *
          toConv (g⁻¹).ofConv.toLinearMap := by
  let c : (WithConv (H →ₗ[R] B))ˣ :=
    ⟨toConv g.ofConv.toLinearMap, toConv (g⁻¹).ofConv.toLinearMap,
      algHom_toConv_mul_toConv_inv g, algHom_toConv_inv_mul_toConv g⟩
  rw [toConv_algEquivSelf_comp_adDerivation]
  simpa only [c, Units.val_mk, Units.inv_mk] using c.conj_pow _ n

/-- Rescaling the derivation rescales the right logarithmic derivative. -/
theorem pointRightLogDeriv_smul (b : B) (g : WithConv (H →ₐ[R] B)) :
    (b • D).pointRightLogDeriv g = b • D.pointRightLogDeriv g := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  have h : toConv (((b • D : Derivation R B B) : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) =
      b • toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) := by
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, toConv_smul]
  rw [algEquivSelf_derivation_smul_apply, algEquivSelf_pointRightLogDeriv_apply,
    algEquivSelf_pointRightLogDeriv_apply, h, smul_mul_assoc, ofConv_smul, LinearMap.smul_apply,
    smul_eq_mul]

/-- The right logarithmic derivative is additive in the derivation. -/
theorem add_pointRightLogDeriv (D' : Derivation R B B) (g : WithConv (H →ₐ[R] B)) :
    (D + D').pointRightLogDeriv g = D.pointRightLogDeriv g + D'.pointRightLogDeriv g := by
  apply toConv_algEquivSelf_comp_inj.mp
  rw [Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add,
    toConv_algEquivSelf_comp_pointRightLogDeriv, toConv_algEquivSelf_comp_pointRightLogDeriv,
    toConv_algEquivSelf_comp_pointRightLogDeriv, Derivation.coe_add_linearMap, LinearMap.add_comp,
    toConv_add, add_mul]

/-- The right logarithmic derivative of a fixed point `g ∈ G(B)`, as a `B`-linear map in the
derivation: the pullback along `g` of the right-invariant Maurer–Cartan form of `G`. -/
noncomputable def pointRightLogDerivLinearMap (g : WithConv (H →ₐ[R] B)) :
    Derivation R B B →ₗ[B] Derivation R H (Bialgebra.CounitAlgebra R H B) where
  toFun D := D.pointRightLogDeriv g
  map_add' D D' := D.add_pointRightLogDeriv D' g
  map_smul' b D := D.pointRightLogDeriv_smul b g

@[simp]
theorem pointRightLogDerivLinearMap_apply (g : WithConv (H →ₐ[R] B)) :
    pointRightLogDerivLinearMap g D = D.pointRightLogDeriv g :=
  (rfl)

/-- The identity point has zero logarithmic derivative. -/
@[simp]
theorem pointRightLogDeriv_one : D.pointRightLogDeriv (1 : WithConv (H →ₐ[R] B)) = 0 := by
  have h : toConv ((D : B →ₗ[R] B) ∘ₗ (1 : WithConv (H →ₐ[R] B)).ofConv.toLinearMap) = 0 := by
    refine ofConv_injective (LinearMap.ext fun a => ?_)
    simp [AlgHom.convOne_apply]
  apply toConv_algEquivSelf_comp_inj.mp
  rw [toConv_algEquivSelf_comp_pointRightLogDeriv, h, zero_mul]
  simp

/-- **The logarithmic derivative is a crossed homomorphism** for the adjoint action:
`dlog (g h) = dlog g + Ad g (dlog h)`. -/
theorem pointRightLogDeriv_mul (g h : WithConv (H →ₐ[R] B)) :
    D.pointRightLogDeriv (g * h) =
      D.pointRightLogDeriv g +
        adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
          (D.pointRightLogDeriv h) := by
  apply toConv_algEquivSelf_comp_inj.mp
  have hgh : (g * h).ofConv.toLinearMap =
      (toConv g.ofConv.toLinearMap * toConv h.ofConv.toLinearMap).ofConv := by
    rw [← AlgHom.toLinearMap_convMul, ofConv_toConv]
  rw [Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add,
    toConv_algEquivSelf_comp_adDerivation, toConv_algEquivSelf_comp_pointRightLogDeriv,
    toConv_algEquivSelf_comp_pointRightLogDeriv, toConv_algEquivSelf_comp_pointRightLogDeriv,
    hgh, Derivation.toConv_comp_convMul, toConv_ofConv, toConv_ofConv, mul_inv_rev,
    AlgHom.toLinearMap_convMul]
  set tg := toConv g.ofConv.toLinearMap
  set th := toConv h.ofConv.toLinearMap
  calc (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * th +
          tg * toConv ((D : B →ₗ[R] B) ∘ₗ h.ofConv.toLinearMap)) *
        (toConv (h⁻¹).ofConv.toLinearMap * toConv (g⁻¹).ofConv.toLinearMap)
      = toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
            (th * toConv (h⁻¹).ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap +
          tg * (toConv ((D : B →ₗ[R] B) ∘ₗ h.ofConv.toLinearMap) *
            toConv (h⁻¹).ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap := by
        simp only [add_mul, mul_assoc]
    _ = _ := by rw [algHom_toConv_mul_toConv_inv, mul_one]

/-- **Horizontal points**: the logarithmic derivative of `g` vanishes exactly when `g` is
killed by `D`, that is, when every coordinate of `g` is a constant for `D`. -/
theorem pointRightLogDeriv_eq_zero_iff (g : WithConv (H →ₐ[R] B)) :
    D.pointRightLogDeriv g = 0 ↔ (D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap = 0 := by
  constructor
  · intro h0
    have h := toConv_algEquivSelf_comp_pointRightLogDeriv D g
    rw [h0, Derivation.coe_zero_linearMap, LinearMap.comp_zero, toConv_zero] at h
    apply toConv_injective
    calc toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)
        = toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap *
            toConv g.ofConv.toLinearMap := by
          rw [mul_assoc, algHom_toConv_inv_mul_toConv, mul_one]
      _ = 0 := by rw [← h, zero_mul]
  · intro h0
    apply toConv_algEquivSelf_comp_inj.mp
    rw [toConv_algEquivSelf_comp_pointRightLogDeriv, h0, toConv_zero, zero_mul,
      Derivation.coe_zero_linearMap, LinearMap.comp_zero, toConv_zero]

/-- The logarithmic derivative of a constant point, one with coordinates in `R`, vanishes. -/
theorem pointRightLogDeriv_mapValue_ofId (g : WithConv (H →ₐ[R] R)) :
    D.pointRightLogDeriv (AlgHom.mapValue (Algebra.ofId R B) g) = 0 :=
  (D.pointRightLogDeriv_eq_zero_iff _).2 (LinearMap.ext fun x ↦ by simp)

/-- The logarithmic derivative along the zero derivation vanishes. -/
@[simp]
theorem zero_pointRightLogDeriv (g : WithConv (H →ₐ[R] B)) :
    (0 : Derivation R B B).pointRightLogDeriv g = 0 := by
  rw [pointRightLogDeriv_eq_zero_iff, Derivation.coe_zero_linearMap, LinearMap.zero_comp]

section Naturality

variable {C : Type*} [CommSemiring C] [Algebra R C]

/-- The convolution `(D ∘ g) ⋆ g⁻¹` is natural in the coefficient algebra, along an algebra map
`φ : B → C` intertwining the derivations `D` of `B` and `D'` of `C`. -/
private lemma toConv_comp_convMul_inv (φ : B →ₐ[R] C) (D' : Derivation R C C)
    (hφ : ∀ b, D' (φ b) = φ (D b)) (g : WithConv (H →ₐ[R] B)) :
    toConv (φ.toLinearMap ∘ₗ (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv) =
      toConv ((D' : C →ₗ[R] C) ∘ₗ (AlgHom.mapValue φ g).ofConv.toLinearMap) *
        toConv ((AlgHom.mapValue φ g)⁻¹).ofConv.toLinearMap := by
  rw [LinearMap.algHom_comp_convMul_distrib, toConv_ofConv, ← map_inv]
  exact congrArg₂ (· * ·) (congrArg toConv (LinearMap.ext fun x => by simp [hφ]))
    (congrArg toConv (LinearMap.ext fun x => by simp))

/-- **Naturality of the logarithmic derivative** in the coefficient algebra: along an algebra
map `φ : B → C` intertwining the derivations `D` of `B` and `D'` of `C`, the logarithmic
derivative of the image of `g` is the image of the logarithmic derivative of `g`. -/
theorem mapValue_pointRightLogDeriv (φ : B →ₐ[R] C) (D' : Derivation R C C)
    (hφ : ∀ b, D' (φ b) = φ (D b)) (g : WithConv (H →ₐ[R] B)) :
    mapValue φ (D.pointRightLogDeriv g) = D'.pointRightLogDeriv (AlgHom.mapValue φ g) := by
  ext a
  have h := LinearMap.congr_fun (congrArg ofConv (toConv_comp_convMul_inv D φ D' hφ g)) a
  rw [ofConv_toConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H C).injective
  rw [algEquivSelf_pointRightLogDeriv_apply, mapValue_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_map, algEquivSelf_pointRightLogDeriv_apply, h]

variable {H' : Type*} [CommSemiring H'] [HopfAlgebra R H']

/-- **Naturality of the logarithmic derivative** in the group: the differential of the group
homomorphism `Spec H → Spec H'` given by `φ : H' →ₐc[R] H` sends `dlog g` to the logarithmic
derivative of the image of `g`. -/
@[simp]
theorem derivationComp_pointRightLogDeriv (φ : H' →ₐc[R] H) (g : WithConv (H →ₐ[R] B)) :
    derivationComp (B := B) φ (D.pointRightLogDeriv g) =
      D.pointRightLogDeriv (BialgHom.mapDomain φ g) := by
  have hφ (f : WithConv (H →ₐ[R] B)) : (BialgHom.mapDomain φ f).ofConv.toLinearMap =
      f.ofConv.toLinearMap ∘ₗ φ.toCoalgHom.toLinearMap :=
    LinearMap.ext fun x => BialgHom.mapDomain_apply_apply φ f x
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H' B).injective
  rw [algEquivSelf_derivationComp_apply, algEquivSelf_pointRightLogDeriv_apply,
    algEquivSelf_pointRightLogDeriv_apply, ← map_inv, hφ, hφ]
  simpa only [ofConv_toConv, LinearMap.comp_assoc, LinearMap.comp_apply,
    CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom, BialgHom.coe_toAlgHom] using
    LinearMap.congr_fun (LinearMap.convMul_comp_coalgHom_distrib
      (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)) (toConv (g⁻¹).ofConv.toLinearMap)
      φ.toCoalgHom) a

end Naturality

end CommSemiring

section CommRing

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- Differentiating the inverse of a point: `D ∘ g⁻¹ = -(g⁻¹ ⋆ (D ∘ g) ⋆ g⁻¹)`. -/
theorem toConv_comp_toLinearMap_inv (g : WithConv (H →ₐ[R] B)) :
    toConv ((D : B →ₗ[R] B) ∘ₗ (g⁻¹).ofConv.toLinearMap) =
      -(toConv (g⁻¹).ofConv.toLinearMap * (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap)) := by
  -- `D` kills the identity point, whose values are scalars.
  have hD1 : toConv ((D : B →ₗ[R] B) ∘ₗ (1 : WithConv (H →ₗ[R] B)).ofConv) = 0 := by
    refine ofConv_injective (LinearMap.ext fun a => ?_)
    simp [LinearMap.convOne_apply]
  -- Differentiate `g ⋆ g⁻¹ = 1` and multiply by `g⁻¹` on the left.
  have h := Derivation.toConv_comp_convMul D (toConv g.ofConv.toLinearMap)
    (toConv (g⁻¹).ofConv.toLinearMap)
  rw [WithConv.algHom_toConv_mul_toConv_inv, hD1, ofConv_toConv, ofConv_toConv] at h
  rw [← one_mul (toConv ((D : B →ₗ[R] B) ∘ₗ (g⁻¹).ofConv.toLinearMap)),
    ← WithConv.algHom_toConv_inv_mul_toConv g, mul_assoc, eq_neg_of_add_eq_zero_right h.symm,
    mul_neg]

/-- The logarithmic derivative of an inverse: `dlog g⁻¹ = -Ad g⁻¹ (dlog g)`. -/
theorem pointRightLogDeriv_inv (g : WithConv (H →ₐ[R] B)) :
    D.pointRightLogDeriv g⁻¹ =
      -adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g⁻¹)
        (D.pointRightLogDeriv g) := by
  have h := D.pointRightLogDeriv_mul g⁻¹ g
  rw [inv_mul_cancel, pointRightLogDeriv_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **The logarithmic derivative of a point of a closed subgroup is tangent to the subgroup.** If
`g ∈ G(B)` lies in the closed subgroup defined by the Hopf ideal `I`, that is, `g` kills `I`, then
`dlog g` lies in the Lie algebra of that subgroup. -/
theorem pointRightLogDeriv_mem_lieSubalgebra {I : HopfIdeal R H} {g : WithConv (H →ₐ[R] B)}
    (hg : ∀ x ∈ I, g.ofConv x = 0) :
    D.pointRightLogDeriv g ∈ I.lieSubalgebra (B := B) := by
  -- The point `g` is the image of a point `g'` of the subgroup, whose coordinate ring is `H ⧸ I`,
  -- so `dlog g` is the image of `dlog g'`.
  obtain ⟨g', rfl⟩ := I.mem_range_mapDomain_mkBialgHom_iff.mpr hg
  rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range]
  exact ⟨D.pointRightLogDeriv g', by
    rw [HopfIdeal.quotientLieHom_apply, derivationComp_pointRightLogDeriv]⟩

/-- **The gauge action** of a point `g ∈ G(B)` on a tangent vector `A`, read as the connection
`D + A` on the trivial `G`-torsor over `B`: `gauge g A = Ad g A - dlog g`. -/
noncomputable def pointGauge (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) A -
    D.pointRightLogDeriv g

theorem pointGauge_def (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g A =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) A -
        D.pointRightLogDeriv g :=
  (rfl)

/-- The gauge transform of the trivial connection `D` by `g` is `D - dlog g`. -/
@[simp]
theorem pointGauge_zero (g : WithConv (H →ₐ[R] B)) :
    D.pointGauge g 0 = -D.pointRightLogDeriv g := by
  rw [pointGauge_def, ← adRepresentation_apply, map_zero, zero_sub]

/-- The gauge action is affine: adding a tangent vector `X` to the connection adds `Ad g X` to its
gauge transform. -/
theorem pointGauge_add (g : WithConv (H →ₐ[R] B))
    (A X : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g (A + X) = D.pointGauge g A +
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) X := by
  simp only [pointGauge_def, ← adRepresentation_apply, map_add, add_sub_right_comm]

/-- **The gauge action and rescaling**: multiplying both the derivation and the connection form by
`b` multiplies the gauge transform by `b`. -/
theorem pointGauge_smul_smul (b : B) (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (b • D).pointGauge g (b • A) = b • D.pointGauge g A := by
  rw [pointGauge_def, pointGauge_def, pointRightLogDeriv_smul, smul_sub,
    ← adRepresentation_apply, ← adRepresentation_apply, LinearMap.map_smul]

/-- For the zero derivation the gauge action is the adjoint action. -/
@[simp]
theorem zero_pointGauge (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (0 : Derivation R B B).pointGauge g A =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) A := by
  rw [pointGauge_def, (pointRightLogDeriv_eq_zero_iff _ g).2 (by
    rw [Derivation.coe_zero_linearMap, LinearMap.zero_comp]), sub_zero]

/-- The gauge action of a closed subgroup preserves its Lie algebra: if `g` is a point of the
closed subgroup defined by the Hopf ideal `I` and the connection `D + A` has its connection form
in the Lie algebra of that subgroup, then so does the gauge transform. -/
theorem pointGauge_mem_lieSubalgebra {I : HopfIdeal R H} {g : WithConv (H →ₐ[R] B)}
    (hg : ∀ x ∈ I, g.ofConv x = 0) {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hA : A ∈ I.lieSubalgebra (B := B)) : D.pointGauge g A ∈ I.lieSubalgebra (B := B) := by
  rw [pointGauge_def]
  refine sub_mem (I.adDerivation_mem_lieSubalgebra (fun x hx ↦ ?_) hA)
    (D.pointRightLogDeriv_mem_lieSubalgebra hg)
  rw [Bialgebra.CounitAlgebra.pointsMulEquiv_symm_apply, hg x hx, map_zero]

/-- For a cocommutative Hopf algebra the adjoint action is trivial, so the gauge action is the
translation `A ↦ A - dlog g`. -/
theorem pointGauge_of_isCocomm [_root_.Coalgebra.IsCocomm R H] (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g A = A - D.pointRightLogDeriv g := by
  rw [pointGauge_def, adDerivation_eq_self_of_isCocomm]

/-- The identity point acts trivially by gauge transformations. -/
@[simp]
theorem pointGauge_one (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge 1 A = A := by
  rw [pointGauge_def, map_one, ← adRepresentation_apply, map_one, pointRightLogDeriv_one,
    sub_zero, one_apply_eq_self]

/-- **The gauge action is a left action**: `gauge (g h) A = gauge g (gauge h A)`. -/
theorem pointGauge_mul (g h : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge (g * h) A = D.pointGauge g (D.pointGauge h A) := by
  simp only [pointGauge_def, ← adRepresentation_apply, map_mul, pointRightLogDeriv_mul,
    mul_apply_eq_comp, map_sub]
  abel

@[simp]
theorem pointGauge_inv_pointGauge (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g⁻¹ (D.pointGauge g A) = A := by
  rw [← pointGauge_mul, inv_mul_cancel, pointGauge_one]

@[simp]
theorem pointGauge_pointGauge_inv (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g (D.pointGauge g⁻¹ A) = A := by
  rw [← pointGauge_mul, mul_inv_cancel, pointGauge_one]

/-- **Gauge transformations solve a linear differential equation**: `g` carries `A` to `A'`
exactly when `D ∘ g = g ⋆ A - A' ⋆ g`, with `A` and `A'` read in the coefficient algebra. -/
theorem pointGauge_eq_iff {g : WithConv (H →ₐ[R] B)}
    {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    D.pointGauge g A = A' ↔
      toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) =
        toConv g.ofConv.toLinearMap *
            toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
              (A : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) -
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
              (A' : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
            toConv g.ofConv.toLinearMap := by
  rw [← toConv_algEquivSelf_comp_inj, pointGauge_def, Derivation.coe_sub_linearMap,
    LinearMap.comp_sub, toConv_sub, toConv_algEquivSelf_comp_adDerivation,
    toConv_algEquivSelf_comp_pointRightLogDeriv]
  set tg := toConv g.ofConv.toLinearMap
  set tgi := toConv (g⁻¹).ofConv.toLinearMap
  set Dg := toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)
  constructor
  · intro h
    rw [← h, sub_mul, mul_assoc (tg * _), algHom_toConv_inv_mul_toConv, mul_one, mul_assoc Dg,
      algHom_toConv_inv_mul_toConv, mul_one, sub_sub_cancel]
  · intro h
    rw [h, sub_mul, mul_assoc _ tg, algHom_toConv_mul_toConv_inv, mul_one, sub_sub_cancel]

/-- **Naturality of the gauge action** in the coefficient algebra, along an algebra map
`φ : B → C` intertwining the derivations `D` of `B` and `D'` of `C`. -/
theorem mapValue_pointGauge {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (D' : Derivation R C C) (hφ : ∀ b, D' (φ b) = φ (D b)) (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValue φ (D.pointGauge g A) = D'.pointGauge (AlgHom.mapValue φ g) (mapValue φ A) := by
  rw [pointGauge_def, pointGauge_def, map_sub, mapValue_adDerivation,
    Bialgebra.CounitAlgebra.mapValue_pointsMulEquiv_symm_apply,
    mapValue_pointRightLogDeriv D φ D' hφ]

/-- **Naturality of the gauge action** in the group: the differential of the group homomorphism
`Spec H → Spec H'` given by `φ : H' →ₐc[R] H` intertwines the gauge action of `g` with that of the
image of `g`. -/
@[simp]
theorem derivationComp_pointGauge {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    (φ : H' →ₐc[R] H) (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    derivationComp (B := B) φ (D.pointGauge g A) =
      D.pointGauge (BialgHom.mapDomain φ g) (derivationComp (B := B) φ A) := by
  rw [pointGauge_def, pointGauge_def, map_sub, derivationComp_adDerivation,
    derivationComp_pointRightLogDeriv,
    Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply]

/-- The gauge action of `G(B)` on the connections `D + A`, packaged as a multiplicative action.
It depends on the derivation `D`, so it is not an instance; install it locally to use the orbit
and stabilizer API of `MulAction`. -/
@[instance_reducible]
noncomputable def pointGaugeMulAction :
    MulAction (WithConv (H →ₐ[R] B)) (Derivation R H (Bialgebra.CounitAlgebra R H B)) where
  smul := D.pointGauge
  one_smul := D.pointGauge_one
  mul_smul := D.pointGauge_mul

/-- The scalar action of `Derivation.pointGaugeMulAction` is the gauge action. -/
theorem pointGauge_smul_def (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    letI := D.pointGaugeMulAction (H := H)
    g • A = D.pointGauge g A :=
  (rfl)

/-- The stabilizer of the connection `D + A` under the gauge action: its automorphisms as a
connection on the trivial torsor. It is the `MulAction.stabilizer` of
`Derivation.pointGaugeMulAction`. -/
noncomputable def pointGaugeStabilizer (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Subgroup (WithConv (H →ₐ[R] B)) :=
  letI := D.pointGaugeMulAction (H := H)
  MulAction.stabilizer (WithConv (H →ₐ[R] B)) A

/-- The gauge stabilizer is the `MulAction.stabilizer` of `Derivation.pointGaugeMulAction`, so
the orbit-stabilizer API of `MulAction` applies to it. -/
theorem stabilizer_pointGaugeMulAction (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    letI := D.pointGaugeMulAction (H := H)
    MulAction.stabilizer (WithConv (H →ₐ[R] B)) A = D.pointGaugeStabilizer A :=
  (rfl)

@[simp]
theorem mem_pointGaugeStabilizer_iff {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {g : WithConv (H →ₐ[R] B)} : g ∈ D.pointGaugeStabilizer A ↔ D.pointGauge g A = A :=
  Iff.rfl

/-- **Gauge transformations are detected after a homomorphism with injective differential**: the
point `g` carries `A` to `A'` exactly when its image carries the image of `A` to that of `A'`. -/
theorem pointGauge_mapDomain_eq_iff {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    {φ : H' →ₐc[R] H} (hφ : Function.Injective (derivationComp (B := B) φ))
    {g : WithConv (H →ₐ[R] B)} {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    D.pointGauge (BialgHom.mapDomain φ g) (derivationComp (B := B) φ A) =
      derivationComp (B := B) φ A' ↔ D.pointGauge g A = A' := by
  rw [← derivationComp_pointGauge, hφ.eq_iff]

/-- The gauge stabilizer of `A` is the preimage of the gauge stabilizer of its image under a
homomorphism with injective differential. -/
theorem comap_pointGaugeStabilizer_derivationComp {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    {φ : H' →ₐc[R] H} (hφ : Function.Injective (derivationComp (B := B) φ))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (D.pointGaugeStabilizer (derivationComp (B := B) φ A)).comap (BialgHom.mapDomain φ) =
      D.pointGaugeStabilizer A := by
  ext g
  rw [Subgroup.mem_comap, mem_pointGaugeStabilizer_iff, mem_pointGaugeStabilizer_iff,
    D.pointGauge_mapDomain_eq_iff hφ]

/-- **Kernel points fix every connection**: a point in the kernel of a homomorphism with injective
differential stabilizes every connection. For `A = 0` this says that it is horizontal. -/
theorem ker_mapDomain_le_pointGaugeStabilizer {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    {φ : H' →ₐc[R] H} (hφ : Function.Injective (derivationComp (B := B) φ))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (BialgHom.mapDomain (A := B) φ).ker ≤ D.pointGaugeStabilizer A := by
  rw [← D.comap_pointGaugeStabilizer_derivationComp hφ]
  exact MonoidHom.ker_le_comap _ _

/-- If `g` carries the connection `D + A` to `D + A'`, and `u` and `u'` carry `D + A` and `D + A'`
to the same connection `D + C`, then `u' g u⁻¹` is an automorphism of `D + C`. -/
theorem mul_mul_inv_mem_pointGaugeStabilizer
    {A A' C : Derivation R H (Bialgebra.CounitAlgebra R H B)} {g u u' : WithConv (H →ₐ[R] B)}
    (hg : D.pointGauge g A = A') (hu : D.pointGauge u A = C) (hu' : D.pointGauge u' A' = C) :
    u' * g * u⁻¹ ∈ D.pointGaugeStabilizer C := by
  have hu₁ : D.pointGauge u⁻¹ C = A := by rw [← hu, pointGauge_inv_pointGauge]
  rw [mem_pointGaugeStabilizer_iff, pointGauge_mul, hu₁, pointGauge_mul, hg, hu']

/-- The automorphisms of the trivial connection `D` are the horizontal points, those killed
by `D`. -/
theorem mem_pointGaugeStabilizer_zero_iff {g : WithConv (H →ₐ[R] B)} :
    g ∈ D.pointGaugeStabilizer 0 ↔ (D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap = 0 := by
  rw [mem_pointGaugeStabilizer_iff, pointGauge_zero, neg_eq_zero, pointRightLogDeriv_eq_zero_iff]

end CommRing

end Derivation
