/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Nilpotent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Logarithm
public import TauCeti.Algebra.Lie.Derivation.Gauge.Slice
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.WithConv
import TauCeti.RingTheory.Derivation.Logarithmic
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# The gauge action of exponential points

Let `H` be a commutative Hopf algebra over a `ℚ`-algebra `R`, the coordinate ring of an affine group
`G`, and let `D` be an `R`-derivation of a commutative `R`-algebra `B`. There are two ways to change
a connection `D + A`, with `A` in `Lie(G)(B)`, by the exponential of a tangent vector `d` in
`Lie(G)(B)`:

* the group `G(B)` acts by `gauge g A = Ad g A - dlog g` (`Derivation.pointGauge`), and `d` has an
  exponential point in `G(B)` when its left-invariant vector field on `B ⊗ H` is locally nilpotent
  (`TauCeti.Bialgebra.expValuePoint`);
* if `ad d` is nilpotent, the Lie algebra alone gives the finite series
  `A + ∑ₙ (ad d)ⁿ (⁅d, A⁆ - d′) / (n + 1)!` (`LieDerivation.expGauge`), where `d′` is the
  derivative of `d` along `D`.

This file proves that the two agree (`Derivation.pointGauge_expValuePoint`). In particular the
logarithmic derivative of an exponential point is `∑ₙ (ad d)ⁿ (d′) / (n + 1)!`
(`Derivation.pointRightLogDeriv_expValuePoint`).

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

For a tangent vector with values in a nilpotent ideal the exponential is a finite sum in the
convolution algebra of linear maps `H → B`. There the exponential gauge transform is the gauge
action of `exp d` (`Derivation.pointGauge_of_toConv_eq_exp`), and this gives the result for points
of a congruence subgroup of nilpotent level (`Derivation.pointGauge_congruenceExpEquiv`).

## Main results

* `Derivation.pointGauge_expValuePoint`: the gauge action of an exponential point is
  `LieDerivation.expGauge`.
* `Derivation.pointRightLogDeriv_expValuePoint`: the logarithmic derivative of an exponential point.
* `Derivation.pointGauge_of_toConv_eq_exp`: the same for a point which is the finite exponential of
  a tangent vector in the convolution algebra of linear maps `H → B`.
* `Derivation.pointGauge_congruenceExpEquiv`: the gauge action of the exponential of a tangent
  vector with values in a nilpotent ideal of `B`, for an arbitrary `G`.
* `Derivation.exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange_layer_zero`: for a
  filtration `F` of `𝔤` with `𝔤 = F⁰ + ⁅𝔤, A₀⁆` compatibly with `F`, a connection that agrees with
  `D + A₀` modulo a nilpotent ideal stable under `D` is carried into `D + A₀ + F⁰` by a point
  trivial modulo this ideal.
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
theorem pointGauge_expValuePoint
    (hd : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0)
    (had : IsNilpotent (LieAlgebra.ad R _ d))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge (Bialgebra.expValuePoint d hd) A = D.tangentLieDerivation.expGauge d A := by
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
      toConv (Bialgebra.expValuePoint d hd).ofConv.toLinearMap y := by
    rw [ofConv_toConv, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      Bialgebra.expValuePoint_apply]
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
  simp [Bialgebra.expValuePoint_apply, hG]

/-- **The logarithmic derivative of an exponential point.** Let `d` be a tangent vector in
`Lie(G)(B)` whose left-invariant vector field is locally nilpotent and with `(ad d) ^ N = 0`. Then
`dlog (exp d) = ∑_{n < N} (ad d)ⁿ (d′) / (n + 1)!`, where `d′` is the derivative of `d` along
`D`. -/
theorem pointRightLogDeriv_expValuePoint
    (hd : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0)
    {N : ℕ} (hN : LieAlgebra.ad R (Derivation R H (Bialgebra.CounitAlgebra R H B)) d ^ N = 0) :
    D.pointRightLogDeriv (Bialgebra.expValuePoint d hd) =
      ∑ n ∈ Finset.range N, algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ •
        (LieAlgebra.ad R _ d ^ n) (D.tangentDeriv d) := by
  rw [← neg_inj, ← pointGauge_zero, D.pointGauge_expValuePoint hd ⟨N, hN⟩,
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
  have hinv : toConv (g⁻¹).ofConv.toLinearMap = IsNilpotent.exp (-toConvLieHom d) :=
    left_inv_eq_right_inv (algHom_toConv_inv_mul_toConv g)
      (hg ▸ IsNilpotent.exp_mul_exp_neg_self hd)
  let Λ := (toConvLieHom (R := R) (A := H) (B := B)).restrictScalars R
  have hΛ (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) : Λ x = toConvLieHom x :=
    LieHom.restrictScalars_apply ..
  have hnil : IsNilpotent (LieAlgebra.ad R _ (Λ d)) :=
    LieAlgebra.ad_nilpotent_of_nilpotent (by rwa [hΛ])
  have had : IsNilpotent (LieAlgebra.ad R _ d) :=
    Λ.isNilpotent_ad_of_injective (fun x y h ↦ toConvLieHom_injective (by rwa [← hΛ, ← hΛ])) hnil
  have hD : D.convLieDerivation H (Λ d) = Λ (D.tangentLieDerivation d) := by
    rw [hΛ, hΛ, tangentLieDerivation_apply, toConvLieHom_tangentDeriv]
  -- In the convolution algebra the exponential gauge transform is the gauge action of `exp d`.
  have key : toConvLieHom (D.tangentLieDerivation.expGauge d A) =
      toConv g.ofConv.toLinearMap * toConvLieHom A * toConv (g⁻¹).ofConv.toLinearMap -
        D.convLieDerivation H (toConv g.ofConv.toLinearMap) *
          toConv (g⁻¹).ofConv.toLinearMap := by
    rw [← hΛ, Λ.map_expGauge hD had hnil, hΛ, hΛ, hg, hinv]
    exact LieDerivation.expGauge_eq_exp_mul_mul_exp_neg_sub _
      (by simp [Derivation.toConv_comp_convMul]) hd _
  refine toConvLieHom_injective ?_
  rw [key, pointGauge_def, map_sub]
  simp only [toConvLieHom_apply, toConv_algEquivSelf_comp_adDerivation,
    toConv_algEquivSelf_comp_pointRightLogDeriv, convLieDerivation_apply]

end Nilpotent

section Congruence

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H B : Type*} [CommRing R] [Algebra ℚ R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- **The gauge action of the exponential of a tangent vector with values in a nilpotent ideal.**
Let `d` in `Lie(G)(B)` have values in the nilpotent ideal `I`. The point `exp d` of the congruence
subgroup of level `I` carries the connection `D + A` to
`D + D.tangentLieDerivation.expGauge d A`. -/
theorem pointGauge_congruenceExpEquiv [Algebra ℚ B] {I : Ideal B} (hI : IsNilpotent I)
    (d : Bialgebra.congruenceTangent R H I) (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge (HopfAlgebra.congruenceExpEquiv R H hI d) A =
      D.tangentLieDerivation.expGauge (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) A := by
  refine D.pointGauge_of_toConv_eq_exp ?_ A
  rw [HopfAlgebra.toConv_congruenceExpEquiv_apply, toConvLieHom_apply]

/-- The exponential gauge transformation by a tangent vector `d` with values in a nilpotent ideal
`J` stable under `D` is `A ↦ A + ⁅d, A⁆ - d′` modulo `J * J`. -/
private theorem expGauge_sub_mem_congruenceTangent_mul {J : Ideal B} (hJ : IsNilpotent J)
    (hDJ : ∀ b ∈ J, D b ∈ J) {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hd : d ∈ Bialgebra.congruenceTangent R H J)
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentLieDerivation.expGauge d A - (A + (⁅d, A⁆ - D.tangentDeriv d)) ∈
      Bialgebra.congruenceTangent R H (J * J) := by
  have hv : ⁅d, A⁆ - D.tangentDeriv d ∈ Bialgebra.congruenceTangent R H J :=
    sub_mem (lie_mem_left _ _ _ d A hd) (Bialgebra.mem_congruenceTangent_iff.2 fun h ↦ by
      rw [algEquivSelf_tangentDeriv_apply]
      exact hDJ _ (Bialgebra.mem_congruenceTangent_iff.1 hd h))
  obtain ⟨N, hN⟩ := Bialgebra.isNilpotent_ad_of_mem_congruenceTangent hJ hd
  rw [D.tangentLieDerivation.expGauge_eq_sum (pow_eq_zero_of_le N.le_succ hN),
    Finset.sum_range_succ', tangentLieDerivation_apply]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, pow_zero,
    one_apply_eq_self, add_sub_add_left_eq_sub, add_sub_cancel_right]
  refine sum_mem fun n _ ↦ ?_
  rw [← algebraMap_smul B]
  refine SMulMemClass.smul_mem _ (Bialgebra.congruenceTangent_mono ?_
    (Bialgebra.ad_pow_apply_mem_congruenceTangent hd hv (n + 1)))
  exact Ideal.mul_mono_left (Ideal.pow_le_self n.succ_ne_zero)

end Congruence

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

section Approximation

variable {R H B : Type*} [CommRing R] [Algebra ℚ R] [CommRing H] [HopfAlgebra R H] [CommRing B]
  [Algebra R B] [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {F : LieFiltration ℤ R (Module.Dual R (Bialgebra.CotangentSpace R H))} {M : ℤ}

/-- One step of the successive approximation: a connection `D + A` that agrees with `D + A₁` modulo
the ideal `J` is carried by a point of the congruence subgroup of level `J` to a connection that
agrees modulo `J * J` with some `D + A₂` such that `A₂ - A₁` lies in the extension of layer `0`. -/
private theorem exists_pointGauge_sub_mem_congruenceTangent_mul [Algebra ℚ B] (hM : F.layer M = ⊤)
    (D : Derivation R B B) {J : Ideal B} (hJ : IsNilpotent J) (hDJ : ∀ b ∈ J, D b ∈ J)
    {A A₁ : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hsurj : ∀ i < 0, ∀ x ∈ (F.layer i).baseChange B, ∃ y ∈ (F.layer (i + 1)).baseChange B,
      x + ⁅y, tangentScalarExtensionEquiv.symm A₁⁆ ∈ (F.layer (i + 1)).baseChange B)
    (hA : A - A₁ ∈ Bialgebra.congruenceTangent R H J) :
    ∃ g ∈ HopfAlgebra.congruenceSubgroup R H J,
      ∃ A₂ : Derivation R H (Bialgebra.CounitAlgebra R H B),
        tangentScalarExtensionEquiv.symm (A₂ - A₁) ∈ (F.layer 0).baseChange B ∧
        D.pointGauge g A - A₂ ∈ Bialgebra.congruenceTangent R H (J * J) := by
  obtain ⟨u, hu⟩ := (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).surjective (A - A₁)
  rw [← hu, Bialgebra.tangentScalarExtensionEquiv_mem_congruenceTangent_iff] at hA
  obtain ⟨y, hy, hyu⟩ := exists_mem_smul_top_add_lie_sub_mem_baseChange_layer_zero hM D hDJ hsurj hA
  rw [← Bialgebra.tangentScalarExtensionEquiv_mem_congruenceTangent_iff] at hy hA
  refine ⟨HopfAlgebra.congruenceExpEquiv R H hJ ⟨_, hy⟩, Subtype.property _,
    A₁ + tangentScalarExtensionEquiv
      (u + (⁅y, tangentScalarExtensionEquiv.symm A₁⁆ - Lie.Derivation.ofDerivation _ D y)),
    by rwa [add_sub_cancel_left, LinearEquiv.symm_apply_apply], ?_⟩
  -- The error is a bracket of two tangent vectors of level `J`, up to level `J * J`.
  convert add_mem (D.expGauge_sub_mem_congruenceTangent_mul hJ hDJ hy A)
    (Bialgebra.lie_mem_congruenceTangent_mul hy hA) using 1
  rw [pointGauge_congruenceExpEquiv, map_add, map_sub, tangentScalarExtensionEquiv_bracket,
    LinearEquiv.apply_symm_apply, tangentScalarExtensionEquiv_ofDerivation, hu, lie_sub]
  abel

/-- **Correcting an infinitesimal perturbation of a connection.** Let `F` be a filtration of `𝔤`
with a full layer, and let `I` be a nilpotent ideal of `B` stable under the derivation `D`. Let
`D + A₀` be a connection such that, for `i < 0`, every `x` in the extension of layer `i` to `B` is
moved into the extension of layer `i + 1` by adding `⁅y, A₀⁆` for some `y` in the extension of layer
`i + 1`. Then every connection `D + A` that agrees with `D + A₀` modulo `I` is carried by a point of
the congruence subgroup of level `I` to a connection that differs from `D + A₀` by an element of the
extension of layer `0`. -/
theorem exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange_layer_zero
    (hM : F.layer M = ⊤) (D : Derivation R B B) {I : Ideal B} (hI : IsNilpotent I)
    (hDI : ∀ b ∈ I, D b ∈ I) {A A₀ : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hsurj : ∀ i < 0, ∀ x ∈ (F.layer i).baseChange B, ∃ y ∈ (F.layer (i + 1)).baseChange B,
      x + ⁅y, tangentScalarExtensionEquiv.symm A₀⁆ ∈ (F.layer (i + 1)).baseChange B)
    (hA : A - A₀ ∈ Bialgebra.congruenceTangent R H I) :
    ∃ g ∈ HopfAlgebra.congruenceSubgroup R H I,
      tangentScalarExtensionEquiv.symm (D.pointGauge g A - A₀) ∈ (F.layer 0).baseChange B := by
  let _ : Algebra ℚ B := ((algebraMap R B).comp (algebraMap ℚ R)).toAlgebra
  -- Successive approximation: solve the problem modulo each power of `I`.
  have key (n : ℕ) : ∃ g ∈ HopfAlgebra.congruenceSubgroup R H I,
      ∃ A₁ : Derivation R H (Bialgebra.CounitAlgebra R H B),
        tangentScalarExtensionEquiv.symm (A₁ - A₀) ∈ (F.layer 0).baseChange B ∧
        D.pointGauge g A - A₁ ∈ Bialgebra.congruenceTangent R H (I ^ (n + 1)) := by
    induction n with
    | zero => exact ⟨1, one_mem _, A₀, by simp, by simpa using hA⟩
    | succ n ih =>
      obtain ⟨g, hg, A₁, hA₁, hgA⟩ := ih
      have hDJ : ∀ b ∈ I ^ (n + 1), D b ∈ I ^ (n + 1) :=
        mem_logarithmic_iff.1 (logarithmic_le_logarithmic_pow I (n + 1) (mem_logarithmic_iff.2 hDI))
      -- `A₁` satisfies the same hypothesis as `A₀`, since `A₁ - A₀` lies in layer `0`.
      have hsurj₁ : ∀ i < 0, ∀ x ∈ (F.layer i).baseChange B, ∃ y ∈ (F.layer (i + 1)).baseChange B,
          x + ⁅y, tangentScalarExtensionEquiv.symm A₁⁆ ∈ (F.layer (i + 1)).baseChange B := by
        intro i hi x hx
        obtain ⟨y, hy, hxy⟩ := hsurj i hi x hx
        refine ⟨y, hy, ?_⟩
        rw [map_sub] at hA₁
        rw [← F.baseChange_layer B] at hy hxy hA₁ ⊢
        exact ((F.baseChange B).add_lie_mem_layer_iff_of_sub_mem le_rfl hy hA₁).2 hxy
      obtain ⟨h, hh, A₂, hA₂, hhA⟩ := exists_pointGauge_sub_mem_congruenceTangent_mul hM D
        (hI.pow_succ n) hDJ hsurj₁ hgA
      refine ⟨h * g, mul_mem (HopfAlgebra.congruenceSubgroup_mono R H B
        (Ideal.pow_le_self n.succ_ne_zero) hh) hg, A₂, ?_, ?_⟩
      · rw [← sub_add_sub_cancel A₂ A₁ A₀, map_add]
        exact add_mem hA₂ hA₁
      · rw [pointGauge_mul]
        refine Bialgebra.congruenceTangent_mono ?_ hhA
        rw [← pow_add]
        exact Ideal.pow_le_pow_right (by omega)
  obtain ⟨n, hn⟩ := hI
  obtain ⟨g, hg, A₁, hA₁, hgA⟩ := key n
  rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot, Bialgebra.congruenceTangent_bot,
    LieSubmodule.mem_bot, sub_eq_zero] at hgA
  exact ⟨g, hg, by rwa [hgA]⟩

end Approximation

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
  rw [expValuePointEquiv_eq_expValuePoint, f.mapDomain_expValuePoint _
      (exists_iterate_leftInvariantDerivation_baseChange_derivationComp_eq_zero hK f y),
    D.pointGauge_expValuePoint _ hy]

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
