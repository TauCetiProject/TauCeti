/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Logarithm
public import TauCeti.Algebra.Lie.Derivation.Gauge.Slice
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# The gauge action of exponential points

Let `H` be a commutative Hopf algebra over a `ℚ`-algebra `R`, the coordinate ring of an affine group
`G`, and let `D` be an `R`-derivation of a commutative `R`-algebra `B`. There are two ways to change
a connection `D + A`, with `A` in `Lie(G)(B)`, by the exponential of a tangent vector `d` in
`Lie(G)(B)`:

* the group `G(B)` acts by `gauge g A = Ad g A - dlog g` (`Derivation.pointGauge`), and `d` has an
  exponential point in `G(B)` when its left-invariant vector field on `B ⊗ H` is locally nilpotent
  (`TauCeti.Bialgebra.expPoint`);
* if `ad d` is nilpotent, the Lie algebra alone gives the finite series
  `A + ∑ₙ (ad d)ⁿ (⁅d, A⁆ - d′) / (n + 1)!` (`LieDerivation.expGauge`), where `d′` is the
  derivative of `d` along `D`.

This file proves that the two agree (`Derivation.pointGauge_expPoint`). In particular the
logarithmic derivative of an exponential point is `∑ₙ (ad d)ⁿ (d′) / (n + 1)!`
(`Derivation.pointRightLogDeriv_expPoint`).

For a homomorphism from a unipotent group `N` to `G`, for instance the inclusion of a closed
unipotent subgroup, the first condition is automatic, so every point of `N(B)` acts by such a series
as soon as its logarithm is `ad`-nilpotent in `Lie(G)(B)`
(`TauCeti.unipotentCommHopfAlgProperty.pointGauge_mapDomain_expValuePointEquiv` and
`TauCeti.unipotentCommHopfAlgProperty.pointGauge_expLieSubalgebraEquiv`). When `𝔤` is
finite-dimensional this condition is automatic too, and the action is computed in `B ⊗ 𝔤` by
`tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv` in the same namespace. The
condition cannot be dropped in general: in the product over `n` of the groups of upper unitriangular
`n × n` matrices, which is unipotent, there are tangent vectors with regular nilpotent components,
and these are not `ad`-nilpotent.

## The argument

Write `X_A` for the left-invariant vector field on `B ⊗ H` of a tangent vector `A`. The operators
`c (D ⊗ 1) + X_A`, for `c` in `R`, are the connection operators on `B ⊗ H`, and
`[X_d, c (D ⊗ 1) + X_A] = X_(⁅d, A⁆ - c d′)`, the infinitesimal gauge action of `d` on `(A, c)`
(`LieDerivation.gaugeRepresentation`). Exponentiating this Leibniz rule gives
`exp X_d ∘ (D ⊗ 1 + X_A) = (D ⊗ 1 + X_A') ∘ exp X_d` with `A' = D.expGauge d A`. Evaluated at the
identity it is the differential equation `D ∘ g = g ⋆ A - A' ⋆ g` for `g = exp d`, which says that
`g` carries `A` to `A'` (`Derivation.pointGauge_eq_iff`).

## Main results

* `Derivation.pointGauge_expPoint`: the gauge action of an exponential point is
  `LieDerivation.expGauge`.
* `Derivation.pointRightLogDeriv_expPoint`: the logarithmic derivative of an exponential point.
* `Derivation.pointGauge_of_toConv_eq_exp`: the same for a point which is the finite exponential of
  a tangent vector in the convolution algebra of linear maps `H → B`.
* `Derivation.tangentScalarExtensionEquiv_expGauge`: `LieDerivation.expGauge` on `Lie(G)(B)`,
  computed in `B ⊗ 𝔤`.
* `TauCeti.unipotentCommHopfAlgProperty.pointGauge_mapDomain_expValuePointEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.pointGauge_expLieSubalgebraEquiv`: the gauge action of the
  points of a unipotent group mapping to `G`, and of a closed unipotent subgroup of `G`.
* `tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv` in the same namespace: the
  gauge action of a closed unipotent subgroup in the coordinates `B ⊗ 𝔤`.
* `tangentScalarExtensionEquiv_symm_pointGauge_sub_mem_baseChange_layer_zero_iff` in the same
  namespace: the affine spaces of connections that this action preserves.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4, (1.2-4), for the gauge action.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036, where gauge transformations of the exponential form are
  used.
-/

public section

open TensorProduct WithConv TauCeti

namespace Derivation

section Intertwining

variable {R H B : Type*} [CommRing R] [Algebra ℚ R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] [Algebra ℚ (B ⊗[R] H)] (D : Derivation R B B)
  {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- **The exponential of an invariant vector field intertwines connection operators.** On `B ⊗ H`,
`exp X_d ∘ (D ⊗ 1 + X_A) = (D ⊗ 1 + X_A') ∘ exp X_d` for the gauge transform `A'` of `A` by
`exp d`. -/
private theorem taylorExp_rTensor_add_leftInvariantDerivation
    (hd : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0)
    (had : IsNilpotent (LieAlgebra.ad R _ d))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (x : B ⊗[R] H) :
    let X := Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d)
    X.taylorExp hd (D.toLinearMap.rTensor H x +
        Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv A) x) =
      D.toLinearMap.rTensor H (X.taylorExp hd x) +
        Bialgebra.leftInvariantDerivation
          (tangentBaseChangeLieEquiv (D.tangentLieDerivation.expGauge d A)) (X.taylorExp hd x) := by
  intro X
  let _ : Module ℚ (Derivation R H (Bialgebra.CounitAlgebra R H B)) :=
    Module.compHom _ (algebraMap ℚ R)
  -- The pair `(A, c)` acts on `B ⊗ H` by the connection operator `c (D ⊗ 1) + X_A`.
  let P : (Derivation R H (Bialgebra.CounitAlgebra R H B)) × R →+
      B ⊗[R] H →+ B ⊗[R] H :=
    { toFun p := (p.2 • D.toLinearMap.rTensor H).toAddMonoidHom +
        ((Bialgebra.leftInvariantDerivation
          (tangentBaseChangeLieEquiv p.1)).toLinearMap).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' p q := by
        ext y
        simp only [Prod.snd_add, add_smul, Prod.fst_add, map_add, coe_add_linearMap, add_apply,
          LinearMap.toAddMonoidHom_coe, LinearMap.add_apply, LinearMap.smul_apply, coeFn_coe]
        abel }
  have hP (E : Derivation R H (Bialgebra.CounitAlgebra R H B)) (c : R) (y : B ⊗[R] H) :
      P (E, c) y = c • D.toLinearMap.rTensor H y +
        Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv E) y := (rfl)
  have hnil := D.tangentLieDerivation.isNilpotent_gaugeRepresentation had
  have hX (y : B ⊗[R] H) := X.exists_pow_toLinearMap_apply_eq_zero_iff.2 (hd y)
  have key := P.locallyNilpotentExp_biadditive_of_leibniz
    (D₁ := D.tangentLieDerivation.gaugeRepresentation d) (D₂ := X.toLinearMap)
    (D₃ := X.toLinearMap) ?_ hnil.exists_pow_apply_eq_zero hX hX (A, 1) x
  · have h1 := LinearMap.congr_fun (Module.End.locallyNilpotentExp_eq_exp _ hnil) (A, (1 : R))
    rw [LinearEquiv.coe_toLinearMap, D.tangentLieDerivation.exp_gaugeRepresentation_apply had] at h1
    rw [h1, hP, hP, one_smul, one_smul] at key
    rw [X.taylorExp_apply_eq_locallyNilpotentExp, X.taylorExp_apply_eq_locallyNilpotentExp]
    exact key
  · -- The Leibniz rule: `[X_d, c (D ⊗ 1) + X_E] = X_(⁅d, E⁆ - c d′)`.
    rintro ⟨E, c⟩ y
    rw [LieDerivation.gaugeRepresentation_apply_apply, hP, hP, hP, zero_smul, zero_add,
      tangentLieDerivation_apply, coeFn_coe]
    have hlie : X (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv E) y) =
        Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv E) (X y) +
          Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv ⁅d, E⁆) y := by
      rw [LieEquiv.map_lie, LieHom.map_lie, Derivation.commutator_apply]
      abel
    have hsmul : tangentBaseChangeLieEquiv (c • D.tangentDeriv d) =
        algebraMap R B c • tangentBaseChangeLieEquiv (D.tangentDeriv d) := by
      rw [← algebraMap_smul B c (D.tangentDeriv d)]
      exact _root_.map_smul (tangentBaseChangeLieEquiv (R := R) (K := B) (H := H)) _ _
    rw [map_add, hlie, map_smul_of_tower, D.leftInvariantDerivation_rTensor d y, map_sub, hsmul,
      map_sub, Bialgebra.leftInvariantDerivation_smul, _root_.sub_apply, _root_.smul_apply,
      algebraMap_smul, smul_sub]
    abel

end Intertwining

section Exponential

variable {R H B : Type*} [CommRing R] [Algebra ℚ R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] [Algebra ℚ (B ⊗[R] H)] (D : Derivation R B B)
  {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- **The gauge action of an exponential point.** Let `d` be a tangent vector in `Lie(G)(B)` whose
left-invariant vector field is locally nilpotent and for which `ad d` is nilpotent. The point
`exp d` of `G(B)` carries the connection `D + A` to `D + D.tangentLieDerivation.expGauge d A`. -/
theorem pointGauge_expPoint
    (hd : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0)
    (had : IsNilpotent (LieAlgebra.ad R _ d))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge (AlgHom.baseChangePointsMulEquiv.symm
        (toConv (Bialgebra.expPoint (tangentBaseChangeLieEquiv d) hd))) A =
      D.tangentLieDerivation.expGauge d A := by
  rw [pointGauge_eq_iff]
  refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
  have key := congrArg (Coalgebra.counit (R := B))
    (D.taylorExp_rTensor_add_leftInvariantDerivation hd had A (1 ⊗ₜ[R] h))
  set G := Bialgebra.expPoint (tangentBaseChangeLieEquiv d) hd with hG
  set A' := D.tangentLieDerivation.expGauge d A
  rw [LinearMap.rTensor_tmul, coeFn_coe, D.map_one_eq_zero, zero_tmul, zero_add, map_add,
    LinearMap.counit_rTensor, coeFn_coe, Bialgebra.counit_leftInvariantDerivation,
    ← Bialgebra.expPoint_apply, ← Bialgebra.expPoint_apply,
    Bialgebra.taylorExp_leftInvariantDerivation_apply, Bialgebra.leftInvariantDerivation_apply,
    ← hG] at key
  have hpt (y : H) : G.toLinearMap (1 ⊗ₜ[R] y) =
      toConv (AlgHom.baseChangePointsMulEquiv.symm (toConv G)).ofConv.toLinearMap y := by
    rw [ofConv_toConv, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      AlgHom.baseChangePointsMulEquiv_symm_apply, ofConv_toConv]
  have hval (E : Derivation R H (Bialgebra.CounitAlgebra R H B)) (y : H) :
      ((Bialgebra.CounitAlgebra.algEquivSelf B (B ⊗[R] H) B).toLinearMap ∘ₗ
          (tangentBaseChangeLieEquiv E).toLinearMap) (1 ⊗ₜ[R] y) =
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ E.toLinearMap) y := by
    rw [ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.toLinearMap_apply, coeFn_coe, coeFn_coe, tangentBaseChangeLieEquiv_tmul,
      AlgEquiv.apply_symm_apply, one_mul]
  -- Both terms are convolutions over `B ⊗ H`, and these restrict to convolutions over `H`.
  have h1 := LinearMap.apply_tensorComponent_comul_one_tmul _ _ _ _ hpt (hval A) h
  have h2 := LinearMap.apply_tensorComponent_comul_one_tmul _ _ _ _ (hval A') hpt h
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    coeFn_coe] at h1 h2
  rw [h1, h2] at key
  rw [ofConv_sub, LinearMap.sub_apply, key]
  simp

/-- **The logarithmic derivative of an exponential point.** Let `d` be a tangent vector in
`Lie(G)(B)` whose left-invariant vector field is locally nilpotent and with `(ad d) ^ N = 0`. Then
`dlog (exp d) = ∑_{n < N} (ad d)ⁿ (d′) / (n + 1)!`, where `d′` is the derivative of `d` along
`D`. -/
theorem pointRightLogDeriv_expPoint
    (hd : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0)
    {N : ℕ} (hN : LieAlgebra.ad R (Derivation R H (Bialgebra.CounitAlgebra R H B)) d ^ N = 0) :
    D.pointRightLogDeriv (AlgHom.baseChangePointsMulEquiv.symm
        (toConv (Bialgebra.expPoint (tangentBaseChangeLieEquiv d) hd))) =
      ∑ n ∈ Finset.range N, algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ •
        (LieAlgebra.ad R _ d ^ n) (D.tangentDeriv d) := by
  rw [← neg_inj, ← pointGauge_zero, D.pointGauge_expPoint hd ⟨N, hN⟩,
    D.tangentLieDerivation.expGauge_eq_sum hN]
  simp

end Exponential

section Nilpotent

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H B : Type*} [CommRing R] [Algebra ℚ R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] [Algebra ℚ B]

/-- **The gauge action of a point with nilpotent logarithm.** Let `d` be a tangent vector in
`Lie(G)(B)` and let `g` be a point of `G(B)` which is the finite exponential of the linear map
`d : H → B` in the convolution algebra. Then `d` is nilpotent there, and `g` carries the connection
`D + A` to `D + D.tangentLieDerivation.expGauge d A`. -/
theorem pointGauge_of_toConv_eq_exp (D : Derivation R B B) {g : WithConv (H →ₐ[R] B)}
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hg : toConv g.ofConv.toLinearMap = IsNilpotent.exp (toConvLieHom d))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g A = D.tangentLieDerivation.expGauge d A := by
  -- The exponential of an element which is not nilpotent is zero, but `g 1 = 1`.
  have hd : IsNilpotent (toConvLieHom d) := by
    by_contra hd
    have h1 := LinearMap.congr_fun (congrArg ofConv hg) 1
    rw [IsNilpotent.exp_eq_zero_of_not_isNilpotent hd] at h1
    have h10 : (1 : B) = 0 := by simpa using h1
    have := subsingleton_of_zero_eq_one h10.symm
    exact hd ⟨1, ofConv_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  -- Postcomposition with `D` is a derivation of the convolution algebra.
  let δ : LieDerivation R (WithConv (H →ₗ[R] B)) (WithConv (H →ₗ[R] B)) :=
    { toFun f := toConv ((D : B →ₗ[R] B) ∘ₗ f.ofConv)
      map_add' f f' := by simp [LinearMap.comp_add]
      map_smul' r f := by simp [LinearMap.comp_smul]
      leibniz' f f' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LieRing.of_associative_ring_bracket,
          ofConv_sub, LinearMap.comp_sub, toConv_sub, Derivation.toConv_comp_convMul]
        abel }
  have hδ (f : WithConv (H →ₗ[R] B)) : δ f = toConv ((D : B →ₗ[R] B) ∘ₗ f.ofConv) := rfl
  have hinv : toConv (g⁻¹).ofConv.toLinearMap = IsNilpotent.exp (-toConvLieHom d) :=
    left_inv_eq_right_inv (algHom_toConv_inv_mul_toConv g)
      (hg ▸ IsNilpotent.exp_mul_exp_neg_self hd)
  have : IsScalarTower R B (WithConv (H →ₗ[R] B)) :=
    ⟨fun r b f ↦ ofConv_injective (LinearMap.ext fun x ↦ smul_assoc r b (f.ofConv x))⟩
  let Λ := (toConvLieHom (R := R) (A := H) (B := B)).restrictScalars R
  have hΛ (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) : Λ x = toConvLieHom x :=
    LieHom.restrictScalars_apply ..
  have had' : IsNilpotent (LieAlgebra.ad R _ (Λ d)) :=
    LieAlgebra.ad_nilpotent_of_nilpotent (by rwa [hΛ])
  have had : IsNilpotent (LieAlgebra.ad R _ d) :=
    Λ.isNilpotent_ad_of_injective (fun x y h ↦ toConvLieHom_injective (by rwa [← hΛ, ← hΛ])) had'
  refine toConvLieHom_injective ?_
  rw [← hΛ (D.tangentLieDerivation.expGauge d A), Λ.map_expGauge (D' := δ) ?_ had had', hΛ, hΛ,
    δ.expGauge_eq_exp_mul_mul_exp_neg_sub ?_ hd, ← hg, ← hinv, hδ, pointGauge_def, map_sub]
  · simp only [toConvLieHom_apply, toConv_algEquivSelf_comp_adDerivation,
      toConv_algEquivSelf_comp_pointRightLogDeriv]
  · intro f f'
    simp only [hδ, Derivation.toConv_comp_convMul]
  · simp only [hδ, hΛ, toConvLieHom_apply, tangentLieDerivation_apply,
      toConv_algEquivSelf_comp_tangentDeriv]

end Nilpotent

section ScalarExtension

variable {R H B : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing B] [Algebra R B]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **Exponential gauge transformations in coordinates.** The identification of `B ⊗ 𝔤` with
`Lie(G)(B)` carries the exponential gauge transformations for the derivation `D ⊗ 1` of `B ⊗ 𝔤` to
those for the derivative of tangent vectors along `D`. -/
theorem tangentScalarExtensionEquiv_expGauge [Algebra ℚ R] (D : Derivation R B B)
    (x a : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := R) (A := H) (B := B)
        ((Lie.Derivation.ofDerivation _ D).expGauge x a) =
      D.tangentLieDerivation.expGauge (tangentScalarExtensionEquiv x)
        (tangentScalarExtensionEquiv a) := by
  by_cases hx : IsNilpotent (LieAlgebra.ad R _ x)
  · have hx' := isNilpotent_ad_tangentScalarExtensionEquiv_iff.2 hx
    let e := (tangentScalarExtensionLieEquiv (R := R) (H := H) (B := B)).restrictScalars R
    have he (y) : e.toLieHom y = tangentScalarExtensionEquiv y := by
      rw [LieEquiv.coe_toLieHom, LieEquiv.restrictScalars_apply,
        tangentScalarExtensionLieEquiv_apply]
    rw [← he] at hx'
    rw [← he, ← he, ← he]
    refine e.toLieHom.map_expGauge ?_ hx hx' a
    rw [he, he, D.tangentScalarExtensionEquiv_ofDerivation, D.tangentLieDerivation_apply]
  · rw [LieDerivation.expGauge_of_not_isNilpotent _ hx, LieDerivation.expGauge_of_not_isNilpotent _
      (mt isNilpotent_ad_tangentScalarExtensionEquiv_iff.1 hx)]

end ScalarExtension

end Derivation

namespace TauCeti.unipotentCommHopfAlgProperty

variable {k H K B : Type*} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] (hK : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K))
  [CommRing B] [Algebra k B] [Algebra ℚ (B ⊗[k] K)]

/-- **The gauge action of a unipotent group.** Let `f : H → K` be the comorphism of a homomorphism
from a unipotent group `N = Spec K` to `G`, and let `y` in `Lie(N)(B)` have an `ad`-nilpotent image
in `Lie(G)(B)`. The image of the point `exp y` of `N(B)` carries the connection `D + A` to its
exponential gauge transform by the image of `y`. -/
theorem pointGauge_mapDomain_expValuePointEquiv (f : H →ₐc[k] K) (D : Derivation k B B)
    {y : Derivation k K (Bialgebra.CounitAlgebra k K B)}
    (hy : IsNilpotent (LieAlgebra.ad k _ (derivationComp f y)))
    (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    D.pointGauge (BialgHom.mapDomain f (expValuePointEquiv hK B y)) A =
      D.tangentLieDerivation.expGauge (derivationComp f y) A := by
  let : Algebra ℚ (B ⊗[k] H) := ((algebraMap k (B ⊗[k] H)).comp (algebraMap ℚ k)).toAlgebra
  rw [← D.pointGauge_expPoint
      (exists_iterate_leftInvariantDerivation_baseChange_derivationComp_eq_zero hK f y) hy,
    ← baseChangePointsMulEquiv_mapDomain_expValuePointEquiv, MulEquiv.symm_apply_apply]

/-- **The gauge action of a closed unipotent subgroup.** Let `N` be the closed unipotent subgroup of
`G` cut out by the Hopf ideal `J`, and let `y` in `Lie(N)(B)` be `ad`-nilpotent in `Lie(G)(B)`. The
point `exp y` of `N(B)` carries the connection `D + A` to its exponential gauge transform by `y`. -/
theorem pointGauge_expLieSubalgebraEquiv {J : HopfIdeal k H}
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    [Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))] (D : Derivation k B B) {y : J.lieSubalgebra (B := B)}
    (hy : IsNilpotent (LieAlgebra.ad k _ (y : Derivation k H (Bialgebra.CounitAlgebra k H B))))
    (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    D.pointGauge (expLieSubalgebraEquiv hJ B y : WithConv (H →ₐ[k] B)) A =
      D.tangentLieDerivation.expGauge (y : Derivation k H (Bialgebra.CounitAlgebra k H B)) A := by
  have hy' := J.quotientLieHom_quotientLieEquiv_symm y
  rw [HopfIdeal.quotientLieHom_apply] at hy'
  rw [coe_expLieSubalgebraEquiv, pointGauge_mapDomain_expValuePointEquiv hJ _ D (by rwa [hy']), hy']

/-- **The gauge action of a closed unipotent subgroup in coordinates.** Let `G` have
finite-dimensional Lie algebra `𝔤`, and let `N` be the closed unipotent subgroup of `G` cut out by
the Hopf ideal `J`. For `x` in `B ⊗ 𝔤` with `x ∈ Lie(N)(B)`, the point `exp x` of `N(B)` acts on
connections by the exponential gauge transformation of `x`. -/
theorem tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    {J : HopfIdeal k H} (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    [Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))] (D : Derivation k B B)
    {x : B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : Derivation.tangentScalarExtensionEquiv x ∈ J.lieSubalgebra (B := B))
    (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    Derivation.tangentScalarExtensionEquiv.symm (D.pointGauge
        (expLieSubalgebraEquiv hJ B ⟨Derivation.tangentScalarExtensionEquiv x, hx⟩ :
          WithConv (H →ₐ[k] B)) A) =
      (Lie.Derivation.ofDerivation _ D).expGauge x
        (Derivation.tangentScalarExtensionEquiv.symm A) := by
  have hnil : IsNilpotent (LieAlgebra.ad k _ (Derivation.tangentScalarExtensionEquiv x)) := by
    have h := hJ.isNilpotent_ad_derivationComp (Bialgebra.Quotient.mkBialgHom J.toIdeal)
      (J.quotientLieEquiv.symm ⟨_, hx⟩)
    rwa [← HopfIdeal.quotientLieHom_apply, HopfIdeal.quotientLieHom_quotientLieEquiv_symm] at h
  have hexp := pointGauge_expLieSubalgebraEquiv hJ D (y := ⟨_, hx⟩) hnil A
  have hcoord := D.tangentScalarExtensionEquiv_expGauge (H := H) x
    (Derivation.tangentScalarExtensionEquiv.symm A)
  rw [LinearEquiv.apply_symm_apply] at hcoord
  exact (LinearEquiv.symm_apply_eq _).2 (hexp.trans hcoord.symm)

/-- **Closed unipotent subgroups preserve affine spaces of connections.** Let `G` have
finite-dimensional Lie algebra `𝔤`, let `F` be a filtration of `𝔤` and `f` an element of layer `-d`
with `d ≥ 0`. If the Lie algebra of the closed unipotent subgroup `N` cut out by `J` lies in layer
`d`, then gauge transformations by points of `N(B)` preserve the connections `D + A` with `A - f` in
the extension of layer `0`. -/
theorem tangentScalarExtensionEquiv_symm_pointGauge_sub_mem_baseChange_layer_zero_iff
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    {J : HopfIdeal k H} (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {F : LieFiltration ℤ k (Module.Dual k (Bialgebra.CotangentSpace k H))} {d : ℤ}
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤ F.layer d)
    (hd : 0 ≤ d) {f : Module.Dual k (Bialgebra.CotangentSpace k H)} (hf : f ∈ F.layer (-d))
    (D : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    {n : WithConv (H →ₐ[k] B)}
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    Derivation.tangentScalarExtensionEquiv.symm (D.pointGauge n A) - 1 ⊗ₜ f ∈
        (F.layer 0).baseChange B ↔
      Derivation.tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ f ∈ (F.layer 0).baseChange B := by
  let : Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal)) :=
    ((algebraMap k (B ⊗[k] (H ⧸ J.toIdeal))).comp (algebraMap ℚ k)).toAlgebra
  -- Write `n = exp x` with `x` in the extension of layer `d`.
  obtain ⟨x, hx, hxJ, rfl⟩ := hJ.exists_mem_baseChange_coe_expLieSubalgebraEquiv_eq hLie hn
  rw [hJ.tangentScalarExtensionEquiv_symm_pointGauge_expLieSubalgebraEquiv]
  exact expGauge_sub_mem_baseChange_layer_zero_iff hd hf D hx

end TauCeti.unipotentCommHopfAlgProperty
