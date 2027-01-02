/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Congruence
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.WeightedDiagram
public import TauCeti.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Congruence
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Derivation.Ideal

/-!
# Gauging a connection to its leading coefficient

Let `H` be the coordinate ring of an affine group `G` over `k`, with Lie algebra `𝔤`, and let `R` be
a commutative `k`-algebra. A connection with a pole of order `s` on the punctured disc over `R` is
`d/dt + t ^ (-s) A` with `A` in `𝔤 ⊗ R⟦t⟧`. Its gauge transform by a point `g` of `G(R⟦t⟧)` is
`d/dt + t ^ (-s) A'`, where `t ^ s d/dt + A'` is the gauge transform of `t ^ s d/dt + A`
(`TauCeti.HopfAlgebra.relativeLaurentSeriesDerivation_pointGauge_single_smul_mapValue`). So the
gauge action of positive loops can be studied on power series, for the derivation `D = t ^ s d/dt`.

Let `f = A(0)` be the leading coefficient. If `s ≥ 1`, then `exp (t ^ n x)`, with `n ≥ 1` and `x`
constant, fixes the coefficients of `A` below `t ^ n`. It adds `⁅x, f⁆` to the coefficient of
`t ^ n` if `s ≥ 2`, and `⁅x, f⁆ - n x` if `s = 1`. The exponential needs `R` to be a `ℚ`-algebra,
which is assumed from here on; it is automatic if `k` is a field of characteristic zero. Let `W` be
a subspace of `𝔤` such that every element of `𝔤` can be moved into `W` by adding such a term. Then
the coefficients of `A` can be moved into `W` one after the other by gauge transformations
`exp (t x₁)`, `exp (t ^ 2 x₂)`, …. The product `⋯ exp (t ^ 2 x₂) exp (t x₁)` converges `t`-adically
to a point of the congruence subgroup `K_1`, which carries `A` into `f + W ⊗ R⟦t⟧`.

For `s ≥ 2` the condition on `W` is `𝔤 = ⁅f, 𝔤⁆ + W`
(`Derivation.exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange`). For `s = 1` this is not
enough. For example, let `ad f` be diagonalizable with kernel `W`, and let `x ≠ 0` satisfy
`⁅f, x⁆ = -x`. Then the term `t x` of `f + t x` is resonant: it cannot be moved into `W` by a point
of `K_1`.

If `f` is the nilnegative element of an `sl₂` triple `(h, e, f)`, then `W` can be taken to be the
centralizer of `e`. In this case there is no resonance, because `ad f` lowers the weights of `h`,
and the reduction holds for every `s ≥ 1`
(`IsSl2Triple.exists_mem_congruenceSubgroup_pointGauge_sub_mem_ker_ad_e`).

A constant loop `g₀` in `G(k)` acts on the leading coefficient by the adjoint action. So a leading
coefficient `1 ⊗ x`, with `x` in the `G(k)`-orbit of `f`, can first be conjugated to `1 ⊗ f`, and
the reduction to the slice holds for it as well, now with a positive loop instead of a point of
`K_1` (`IsSl2Triple.exists_pointGauge_sub_mem_ker_ad_e_of_mk_eq_mk`).

If `G` is of finite type over an algebraically closed field of characteristic zero and `𝔤` has
nondegenerate Killing form, then all regular nilpotent elements of `𝔤` are conjugate under `G(k)`.
Hence every connection with a pole of order `s ≥ 1`, whose leading coefficient is `1 ⊗ x` for a
regular nilpotent element `x` of `𝔤`, can be gauged by a positive loop into `f + 𝔟 ⊗ R⟦t⟧`, where
`f` belongs to a principal triple and `𝔟` is the Borel subalgebra
(`IsSl2Triple.exists_pointGauge_sub_mem_borelSubalgebra_of_isCentralizerRegular`). Here the leading
coefficient is constant over `R`: general elements of `𝔤 ⊗ R` are not covered.

The statements about `sl₂` triples hold for all derivations `D` of `R⟦t⟧` over `k` with `D t` in
`(t)`, for instance for the sum of `t ^ s d/dt` with `s ≥ 1` and a derivation of the coefficients.

## Main results

* `Derivation.exists_mem_congruenceSubgroup_map_pointGauge_eq`: the successive approximation, for
  a linear map to a `t`-adically separated module.
* `Derivation.exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange`: reduction to a subspace
  transverse to the orbit of the leading coefficient.
* `IsSl2Triple.exists_mem_congruenceSubgroup_pointGauge_sub_mem_ker_ad_e`: reduction to the slice
  `f + ker (ad e)` of an `sl₂` triple.
* `IsSl2Triple.exists_pointGauge_sub_mem_ker_ad_e_of_mk_eq_mk` and
  `IsSl2Triple.exists_pointGauge_sub_mem_borelSubalgebra_of_mk_eq_mk`: the case of a leading
  coefficient `1 ⊗ x` with `x` in the `G(k)`-orbit of `f`.
* `IsSl2Triple.exists_pointGauge_sub_mem_ker_ad_e_of_isCentralizerRegular` and
  `IsSl2Triple.exists_pointGauge_sub_mem_borelSubalgebra_of_isCentralizerRegular`: the case of a
  leading coefficient `1 ⊗ x` with `x` in `𝔤` regular nilpotent.

## References

* E. Frenkel and X. Zhu, *Any flat bundle on a punctured disc has an oper structure*,
  Math. Res. Lett. **17** (2010), 27–37. The successive approximation is the last step of their
  proof.
* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404, for the slice `f + ker (ad e)`.
-/

public section

open WithConv PowerSeries TensorProduct LieAlgebra TauCeti TauCeti.HopfAlgebra TauCeti.Bialgebra

namespace Derivation

section General

variable {k H R : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {D : Derivation k R⟦X⟧ R⟦X⟧}

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "𝔏" => Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)

/-- One step of the successive approximation: if `A` agrees with `A₀` modulo `X`, and the image of
`A - A₀` under `φ` is `X ^ n` times a value of `φ`, then after the gauge transformation by some
point congruent to `1` modulo `X ^ n` it is `X ^ (n + 1)` times a value of `φ`. -/
private theorem exists_pointGauge_sub_eq_pow_succ_smul [Algebra ℚ R] {Q : Type*} [AddCommGroup Q]
    [Module R⟦X⟧ Q] (φ : 𝔏 →ₗ[R⟦X⟧] Q) {u : R⟦X⟧} (hX : D X = X * u) {A₀ : 𝔏} {n : ℕ} (hn : n ≠ 0)
    (hφ : ∀ y : 𝔏, ∃ x y' : 𝔏,
      φ (y + ⁅x, A₀⁆ - D.tangentDeriv x - (n * u) • x) = (X : R⟦X⟧) • φ y') {A : 𝔏}
    (hA : A - A₀ ∈ congruenceTangent k H (Ideal.span {(X : R⟦X⟧)})) {y : 𝔏}
    (hy : φ (A - A₀) = (X : R⟦X⟧) ^ n • φ y) :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ n}),
      ∃ y', φ (D.pointGauge g A - A₀) = (X : R⟦X⟧) ^ (n + 1) • φ y' := by
  obtain ⟨x, y', hx⟩ := hφ y
  have hd := (mem_congruenceTangent_span_singleton_iff
    (X_pow_mul_injective (R := R) (k := n))).2 ⟨x, rfl⟩
  let g := congruenceLoopExpEquiv k H R hn ⟨_, hd⟩
  refine ⟨g, g.property, ?_⟩
  have hle : Ideal.span {(X : R⟦X⟧) ^ (2 * n)} ≤ Ideal.span {(X : R⟦X⟧) ^ (n + 1)} :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X (by omega))
  obtain ⟨z, hz⟩ := (mem_congruenceTangent_span_singleton_iff X_pow_mul_injective).1
    (D.pointGauge_sub_sub_mem_congruenceTangent (J := Ideal.span {(X : R⟦X⟧) ^ (n + 1)})
      (by rwa [Ideal.span_singleton_mul_span_singleton, ← pow_add, ← two_mul])
      (fun _ ↦ D.apply_mem_span_pow ⟨u, hX⟩) (fun _ ↦ D.apply_mem_span_pow ⟨u, hX⟩)
      g.property hd
      (fun h ↦ hle (Ideal.mem_span_singleton.2
        (X_pow_dvd_congruenceLoopExpEquiv_apply_sub hn _ h))) A)
  obtain ⟨w, hw⟩ := (mem_congruenceTangent_span_singleton_iff X_mul_injective).1 hA
  have hlie : ⁅(X : R⟦X⟧) ^ n • x, A⁆ =
      (X : R⟦X⟧) ^ n • (⁅x, A₀⁆ + (X : R⟦X⟧) • ⁅x, w⁆) := by
    have hxA : ⁅x, A⁆ = ⁅x, A₀⁆ + (X : R⟦X⟧) • ⁅x, w⁆ := by
      rw [show A = A₀ + (X : R⟦X⟧) • w by rw [hw, add_sub_cancel]]
      exact (lie_add x A₀ _).trans (congrArg _ (lie_smul (X : R⟦X⟧) x w))
    exact (smul_lie ((X : R⟦X⟧) ^ n) x A).trans (congrArg _ hxA)
  have hderiv : D.tangentDeriv ((X : R⟦X⟧) ^ n • x) =
      (X : R⟦X⟧) ^ n • ((n * u) • x + D.tangentDeriv x) := by
    have hDX : D ((X : R⟦X⟧) ^ n) = (X : R⟦X⟧) ^ n * (n * u) := by
      rw [D.leibniz_pow, hX, nsmul_eq_mul, smul_eq_mul, ← mul_assoc (X ^ (n - 1)), ← pow_succ,
        Nat.sub_one_add_one hn, mul_left_comm]
    rw [tangentDeriv_smul, hDX, mul_smul, smul_add]
  rw [hlie, hderiv] at hz
  replace hz := congrArg φ hz
  replace hx := congrArg ((X : R⟦X⟧) ^ n • ·) hx
  refine ⟨y' + (z + ⁅x, w⁆), ?_⟩
  simp only [map_add, map_sub, φ.map_smul, smul_add, smul_sub, smul_smul, pow_succ] at hx hy hz ⊢
  linear_combination (norm := abel) hy + hx - hz

/-- The gauge action is continuous: if the points `p n` converge to `g`, and the images under `φ` of
the gauge transforms of `A` by `p n` converge to `φ A₀`, then the gauge transform of `A` by `g` has
image `φ A₀`. -/
private theorem map_pointGauge_eq_of_forall_mul_inv_mem {Q : Type*} [AddCommGroup Q]
    [Module R⟦X⟧ Q] [IsHausdorff (Ideal.span {(X : R⟦X⟧)}) Q] (φ : 𝔏 →ₗ[R⟦X⟧] Q)
    (hX : X ∣ D X) {A A₀ : 𝔏}
    {g : WithConv (H →ₐ[k] R⟦X⟧)} {p : ℕ → WithConv (H →ₐ[k] R⟦X⟧)}
    (hg : ∀ n, g * (p n)⁻¹ ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ n}))
    (hp : ∀ n, ∃ y, φ (D.pointGauge (p n) A - A₀) = (X : R⟦X⟧) ^ (n + 1) • φ y) :
    φ (D.pointGauge g A) = φ A₀ := by
  refine sub_eq_zero.1 (IsHausdorff.haus ‹_› _ fun n ↦ ?_)
  obtain ⟨y, hy⟩ := hp n
  obtain ⟨z, hz⟩ := (mem_congruenceTangent_span_singleton_iff X_pow_mul_injective).1
    (D.pointGauge_sub_mem_congruenceTangent (fun _ ↦ D.apply_mem_span_pow hX) (hg n)
      (D.pointGauge (p n) A))
  rw [← D.pointGauge_mul, inv_mul_cancel_right] at hz
  rw [SModEq.zero, Ideal.span_singleton_pow, ← map_sub,
    ← sub_add_sub_cancel _ (D.pointGauge (p n) A), ← hz, map_add, hy, φ.map_smul,
    pow_succ, mul_smul]
  exact add_mem (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)

/-- **Successive approximation by gauge transformations.** Let `R` be a `ℚ`-algebra, and let `D` be
a derivation of `R⟦X⟧` with `D X = X * u`. Let `φ` be an `R⟦X⟧`-linear map from the tangent vectors
to an `X`-adically separated module. Suppose that for every `n ≥ 1` and every tangent vector `y`
there is an `x` such that `φ (y + ⁅x, A₀⁆ - x′ - n u x)` is `X` times the image under `φ` of some
tangent vector, where `x′` is the derivative of `x` along `D`. If `A` agrees with `A₀` modulo `X`,
then some `g` in the congruence subgroup `K_1` carries `D + A` to a connection whose form has the
same image under `φ` as `A₀`. -/
theorem exists_mem_congruenceSubgroup_map_pointGauge_eq [Algebra ℚ R] {Q : Type*}
    [AddCommGroup Q] [Module R⟦X⟧ Q] [IsHausdorff (Ideal.span {(X : R⟦X⟧)}) Q]
    (φ : 𝔏 →ₗ[R⟦X⟧] Q) {u : R⟦X⟧} (hX : D X = X * u) {A₀ : 𝔏}
    (hφ : ∀ n : ℕ, n ≠ 0 → ∀ y : 𝔏, ∃ x y' : 𝔏,
      φ (y + ⁅x, A₀⁆ - D.tangentDeriv x - (n * u) • x) = (X : R⟦X⟧) • φ y') {A : 𝔏}
    (hA : A - A₀ ∈ congruenceTangent k H (Ideal.span {(X : R⟦X⟧)})) :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}), φ (D.pointGauge g A) = φ A₀ := by
  have hD1 (b : R⟦X⟧) (hb : b ∈ Ideal.span {(X : R⟦X⟧)}) : D b ∈ Ideal.span {(X : R⟦X⟧)} := by
    simpa using D.apply_mem_span_pow ⟨u, hX⟩ (n := 1) (by simpa using hb)
  let P (n : ℕ) (p : WithConv (H →ₐ[k] R⟦X⟧)) : Prop :=
    p ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}) ∧
      ∃ y, φ (D.pointGauge p A - A₀) = (X : R⟦X⟧) ^ (n + 1) • φ y
  have h0 : P 0 1 := by
    obtain ⟨y, hy⟩ := (mem_congruenceTangent_span_singleton_iff X_mul_injective).1 hA
    exact ⟨one_mem _, y, by rw [D.pointGauge_one, ← φ.map_smul, zero_add, pow_one, hy]⟩
  have hs (n : ℕ) (p : {p // P n p}) : ∃ p' : {p // P (n + 1) p},
      (p' : WithConv (H →ₐ[k] R⟦X⟧)) * (p : WithConv (H →ₐ[k] R⟦X⟧))⁻¹ ∈
        congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ n}) := by
    obtain ⟨p, hp, y, hy⟩ := p
    have hA' : D.pointGauge p A - A₀ ∈ congruenceTangent k H (Ideal.span {(X : R⟦X⟧)}) := by
      simpa only [sub_add_sub_cancel] using
        add_mem (D.pointGauge_sub_mem_congruenceTangent hD1 hp A) hA
    obtain ⟨u, hu, y', hy'⟩ :=
      exists_pointGauge_sub_eq_pow_succ_smul φ hX n.succ_ne_zero (hφ _ n.succ_ne_zero) hA' hy
    refine ⟨⟨u * p, mul_mem ?_ hp, y', by rw [D.pointGauge_mul, hy']⟩, ?_⟩
    · exact congruenceSubgroup_mono k H _ (Ideal.span_singleton_le_span_singleton.2
        (dvd_pow_self X n.succ_ne_zero)) hu
    · rw [mul_inv_cancel_right]
      exact congruenceSubgroup_mono k H _ (Ideal.span_singleton_le_span_singleton.2
        (pow_dvd_pow X n.le_succ)) hu
  -- The partial products, chosen recursively, converge to the required point.
  choose F hF using hs
  obtain ⟨p, hp⟩ : ∃ p : ∀ n, {p // P n p}, ∀ n, p (n + 1) = F n (p n) :=
    ⟨fun n ↦ Nat.rec ⟨1, h0⟩ F n, fun _ ↦ rfl⟩
  obtain ⟨g, hg, -⟩ := existsUnique_forall_mul_inv_mem_congruenceSubgroup
    (I := Ideal.span {(X : R⟦X⟧)}) (g := fun n ↦ (p n : WithConv (H →ₐ[k] R⟦X⟧))) fun n ↦ by
      rw [hp, Ideal.span_singleton_pow]
      exact hF n (p n)
  simp only [Ideal.span_singleton_pow] at hg
  refine ⟨g, ?_, map_pointGauge_eq_of_forall_mul_inv_mem φ ⟨u, hX⟩ hg fun n ↦ (p n).property.2⟩
  have h1 := mul_mem (hg 1) (by simpa using (p 1).property.1)
  rwa [inv_mul_cancel_right, pow_one] at h1

/-- The successive approximation for a subspace `W` of the Lie algebra `𝔤` of `G`, with the
solvability condition stated in `R⟦X⟧ ⊗ 𝔤`. -/
private theorem exists_pointGauge_sub_mem_baseChange_of_forall [Algebra ℚ R]
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    {f : 𝔤} {W : Submodule k 𝔤} [Module.Projective k (𝔤 ⧸ W)]
    {u : R⟦X⟧} (hX : D X = X * u)
    (hW : ∀ n : ℕ, n ≠ 0 → ∀ y : R⟦X⟧ ⊗[k] 𝔤, ∃ x y' : R⟦X⟧ ⊗[k] 𝔤,
      y + ⁅x, (1 : R⟦X⟧) ⊗ₜ[k] f⁆ - Lie.Derivation.ofDerivation 𝔤 D x - (n * u) • x -
        (X : R⟦X⟧) • y' ∈ W.baseChange R⟦X⟧) {A : 𝔏}
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] f)) :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}),
      tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ f ∈ W.baseChange R⟦X⟧ := by
  let φ := W.mkQ.baseChange R⟦X⟧ ∘ₗ
    (tangentScalarExtensionEquiv (R := k) (A := H) (B := R⟦X⟧)).symm.toLinearMap
  have hφ (x : 𝔏) : φ x = 0 ↔ tangentScalarExtensionEquiv.symm x ∈ W.baseChange R⟦X⟧ := by
    rw [← LinearMap.mem_ker, LinearMap.ker_comp, LinearMap.ker_baseChange_of_surjective _ _
      W.mkQ_surjective, W.ker_mkQ, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
  have : IsHausdorff (Ideal.span {(X : R⟦X⟧)}) (R⟦X⟧ ⊗[k] (_ ⧸ W)) :=
    (IsAdicComplete.of_finite_projective _ _).toIsHausdorff
  have hslice (n : ℕ) (hn : n ≠ 0) (y : 𝔏) : ∃ x y' : 𝔏,
      φ (y + ⁅x, tangentScalarExtensionEquiv ((1 : R⟦X⟧) ⊗ₜ[k] f)⁆ - D.tangentDeriv x -
        (n * u) • x) = (X : R⟦X⟧) • φ y' := by
    obtain ⟨x, y', hx⟩ := hW n hn (tangentScalarExtensionEquiv.symm y)
    refine ⟨tangentScalarExtensionEquiv x, tangentScalarExtensionEquiv y', ?_⟩
    rw [← φ.map_smul, ← sub_eq_zero, ← map_sub, hφ, ← tangentScalarExtensionEquiv_bracket,
      ← tangentScalarExtensionEquiv_ofDerivation]
    simpa only [map_sub, map_add, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply] using hx
  have hA' : A - tangentScalarExtensionEquiv ((1 : R⟦X⟧) ⊗ₜ[k] f) ∈
      congruenceTangent k H (Ideal.span {(X : R⟦X⟧)}) := by
    rw [← ker_constantCoeffAlgHom (A := k), ← mapValue_eq_zero_iff_mem_congruenceTangent, map_sub,
      hA, mapValue_tangentScalarExtensionEquiv, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      map_one, sub_self]
  obtain ⟨g, hg, h⟩ := exists_mem_congruenceSubgroup_map_pointGauge_eq φ hX hslice hA'
  refine ⟨g, hg, ?_⟩
  rwa [← sub_eq_zero, ← map_sub, hφ, map_sub, LinearEquiv.symm_apply_apply] at h

/-- **Reduction to a transverse subspace.** Let `R` be a `ℚ`-algebra. Let `W` be a subspace of the
Lie algebra `𝔤` of `G` with `𝔤 = ⁅f, 𝔤⁆ + W`, and let `D` have values in `(X)` with `D X` in
`(X ^ 2)`. If the connection form `A` has leading coefficient `f`, then some `g` in the congruence
subgroup `K_1` carries `D + A` into `D + f + W ⊗ R⟦X⟧`. If `k` is a field, then `𝔤 ⧸ W` is
automatically projective, as is the cotangent space. -/
theorem exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange [Algebra ℚ R]
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    {f : 𝔤} {W : Submodule k 𝔤} [Module.Projective k (𝔤 ⧸ W)]
    (hW : (ad k 𝔤 f).range ⊔ W = ⊤) (hD : ∀ f, X ∣ D f) (hX : X ^ 2 ∣ D X) {A : 𝔏}
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] f)) :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}),
      tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ f ∈ W.baseChange R⟦X⟧ := by
  obtain ⟨v, hv⟩ := hX
  refine exists_pointGauge_sub_mem_baseChange_of_forall (u := X * v)
    (by rw [hv, pow_two, mul_assoc]) (fun n _ y ↦ ?_) hA
  have htrans (y : 𝔤) (_ : y ∈ (⊤ : Submodule k 𝔤)) :
      ∃ x ∈ (⊤ : Submodule k 𝔤), y + ⁅x, f⁆ ∈ W := by
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.ge (Submodule.mem_top (x := y)))
    exact ⟨x, trivial, by rwa [ad_apply, ← lie_skew, add_right_comm, neg_add_cancel, zero_add]⟩
  obtain ⟨x, -, hx⟩ := Submodule.exists_mem_baseChange_add_lie_mem htrans
    (show y ∈ (⊤ : Submodule k 𝔤).baseChange R⟦X⟧ by
      rw [Submodule.baseChange_top]; exact Submodule.mem_top)
  -- The coefficientwise derivative of `x` is divisible by `X`.
  obtain ⟨x', hx'⟩ : ∃ x', Lie.Derivation.ofDerivation 𝔤 D x = (X : R⟦X⟧) • x' := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      obtain ⟨b, hb⟩ := hD a
      exact ⟨b ⊗ₜ x, by
        rw [Lie.Derivation.ofDerivation_apply, LinearMap.rTensor_tmul, coeFn_coe, hb,
          TensorProduct.smul_tmul', smul_eq_mul]⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx', hy', smul_add]⟩
  refine ⟨x, -(x' + (n * v) • x), ?_⟩
  convert hx using 1
  rw [hx', smul_neg, smul_add, smul_smul, mul_left_comm (X : R⟦X⟧)]
  abel

end General

attribute [local instance] adjointComodule

section Field

variable {k H R : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] {D : Derivation k R⟦X⟧ R⟦X⟧}

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "𝔏" => Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)

/-- **Reduction to the slice of an `sl₂` triple.** Let `(h, e, f)` be an `sl₂` triple in the Lie
algebra of `G`, over a field of characteristic zero. If the connection form `A` has leading
coefficient `f`, then some `g` in the congruence subgroup `K_1` carries `D + A` into
`D + f + ker (ad e) ⊗ R⟦X⟧`. Here `D` is any derivation of `R⟦X⟧` with `D X` in `(X)`. -/
theorem _root_.IsSl2Triple.exists_mem_congruenceSubgroup_pointGauge_sub_mem_ker_ad_e
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {h e f : 𝔤} (t : IsSl2Triple h e f)
    (hX : X ∣ D X) {A : 𝔏}
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] f)) :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}),
      tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ f ∈
        (ad k 𝔤 e).ker.baseChange R⟦X⟧ := by
  let : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨u, hu⟩ := hX
  refine exists_pointGauge_sub_mem_baseChange_of_forall hu (fun n _ y ↦ ?_) hA
  obtain ⟨x, hx⟩ := t.exists_add_lie_sub_sub_mem_ker_ad_e D (n * u) y
  exact ⟨x, 0, by rwa [smul_zero, sub_zero]⟩

/-- **Leading coefficients conjugate to `f`.** Let `(h, e, f)` be an `sl₂` triple in the Lie algebra
`𝔤` of `G`, over a field of characteristic zero. If the leading coefficient of `A` is `1 ⊗ x` with
`x` in the `G(k)`-orbit of `f`, then some positive loop `g` carries `D + A` into
`D + f + ker (ad e) ⊗ R⟦X⟧`. -/
theorem _root_.IsSl2Triple.exists_pointGauge_sub_mem_ker_ad_e_of_mk_eq_mk
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {h e f : 𝔤} (t : IsSl2Triple h e f)
    (hX : X ∣ D X) {x : 𝔤}
    (hx : (Comodule.VectorOrbit.mk x : Comodule.VectorOrbit k H 𝔤) = Comodule.VectorOrbit.mk f)
    {A : 𝔏}
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ f ∈
        (ad k 𝔤 e).ker.baseChange R⟦X⟧ := by
  obtain ⟨g₀, hg₀⟩ := Comodule.VectorOrbit.mk_eq_mk_iff.1 hx
  let c : WithConv (H →ₐ[k] R⟦X⟧) := AlgHom.mapValue (Algebra.ofId k R⟦X⟧) g₀
  have hc : mapValue (constantCoeffAlgHom k) (D.pointGauge c A) =
      tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] f) := by
    -- The loop `c` is constant, so it acts by the adjoint action.
    have hcA : D.pointGauge c A = (0 : Derivation k R⟦X⟧ R⟦X⟧).pointGauge c A := by
      rw [pointGauge_def, pointGauge_def, pointRightLogDeriv_mapValue_ofId,
        pointRightLogDeriv_mapValue_ofId]
    have hc₀ : AlgHom.mapValue (constantCoeffAlgHom k) c =
        AlgHom.mapValue (Algebra.ofId k R) g₀ := by
      rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, Subsingleton.elim (AlgHom.comp _ _)]
    rw [hcA, mapValue_pointGauge 0 _ 0 fun _ ↦ by simp, zero_pointGauge, hA, hc₀,
      adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv,
      Comodule.endOfPoint_mapValue_algebraOfId_tmul, hg₀]
  obtain ⟨g, -, hg⟩ := t.exists_mem_congruenceSubgroup_pointGauge_sub_mem_ker_ad_e hX hc
  exact ⟨g * c, by rwa [D.pointGauge_mul]⟩

/-- **The Borel subalgebra.** Let the Lie algebra `𝔤` of `G` have nondegenerate Killing form over a
field of characteristic zero, and let `(2ρ^∨, e, f)` be a principal `sl₂` triple for a splitting
Cartan subalgebra `𝔥` and a base `b`. If the leading coefficient of `A` is `1 ⊗ x` with `x` in the
`G(k)`-orbit of `f`, then some positive loop `g` carries `D + A` into `D + f + 𝔟 ⊗ R⟦X⟧`, where `𝔟`
is the Borel subalgebra of `b`. -/
theorem _root_.IsSl2Triple.exists_pointGauge_sub_mem_borelSubalgebra_of_mk_eq_mk
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]
    {𝔥 : LieSubalgebra k 𝔤} [𝔥.IsCartanSubalgebra] [LieModule.IsTriangularizable k 𝔥 𝔤]
    {b : (IsKilling.rootSystem 𝔥).Base} {e f : 𝔤}
    (t : IsSl2Triple ((twoWeylVector (IsKilling.rootSystem 𝔥).flip b.flip : 𝔥) : 𝔤) e f)
    (hX : X ∣ D X) {x : 𝔤}
    (hx : (Comodule.VectorOrbit.mk x : Comodule.VectorOrbit k H 𝔤) = Comodule.VectorOrbit.mk f)
    {A : 𝔏}
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ f ∈
        (borelSubalgebra 𝔥 b).toSubmodule.baseChange R⟦X⟧ := by
  obtain ⟨g, hg⟩ := t.exists_pointGauge_sub_mem_ker_ad_e_of_mk_eq_mk hX hx hA
  refine ⟨g, Submodule.baseChange_mono _ (t.ker_ad_e_le_layer_zero.trans ?_) hg⟩
  exact (ofEigenspaceAd_twoWeylVector_flip_layer_zero_eq_borelSubalgebra b).le

end Field

section IsAlgClosed

universe u

-- The conjugacy of regular nilpotent elements is stated for `k` and `H` in the same universe.
variable {k H : Type u} {R : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] {D : Derivation k R⟦X⟧ R⟦X⟧}

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "𝔏" => Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)

variable [IsAlgClosed k] [Algebra.FiniteType k H]
  [IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]

/-- **Regular nilpotent leading coefficients.** Let `G` be of finite type over an algebraically
closed field of characteristic zero, with nondegenerate Killing form on its Lie algebra, and let
`(h, e, f)` be an `sl₂` triple with `f` regular. If the leading coefficient of `A` is `1 ⊗ x` with
`x` in the Lie algebra of `G` regular nilpotent, then some positive loop `g` carries `D + A` into
`D + f + ker (ad e) ⊗ R⟦X⟧`. -/
theorem _root_.IsSl2Triple.exists_pointGauge_sub_mem_ker_ad_e_of_isCentralizerRegular
    {h e f : 𝔤} (t : IsSl2Triple h e f) (hf : IsCentralizerRegular k f)
    (hX : X ∣ D X) {x : 𝔤} (hx : IsNilpotent (ad k 𝔤 x))
    (hxr : IsCentralizerRegular k x) {A : 𝔏}
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ f ∈
        (ad k 𝔤 e).ker.baseChange R⟦X⟧ := by
  -- `ad` is by definition the action of `𝔤` on itself.
  have hfn : IsNilpotent (ad k 𝔤 f) := t.isNilpotent_toEnd_f (M := 𝔤)
  exact t.exists_pointGauge_sub_mem_ker_ad_e_of_mk_eq_mk hX
    (Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular hx hfn hxr hf) hA

/-- **Regular nilpotent leading coefficients and the Borel subalgebra.** Let `G` be of finite type
over an algebraically closed field of characteristic zero, with nondegenerate Killing form on its
Lie algebra, and let `(2ρ^∨, e, f)` be a principal `sl₂` triple for a Cartan subalgebra `𝔥` and a
base `b`. If the leading coefficient of `A` is `1 ⊗ x` with `x` in the Lie algebra of `G` regular
nilpotent, then some positive loop `g` carries `D + A` into `D + f + 𝔟 ⊗ R⟦X⟧`, where `𝔟` is the
Borel subalgebra of `b`. -/
theorem _root_.IsSl2Triple.exists_pointGauge_sub_mem_borelSubalgebra_of_isCentralizerRegular
    {𝔥 : LieSubalgebra k 𝔤} [𝔥.IsCartanSubalgebra] {b : (IsKilling.rootSystem 𝔥).Base} {e f : 𝔤}
    (t : IsSl2Triple ((twoWeylVector (IsKilling.rootSystem 𝔥).flip b.flip : 𝔥) : 𝔤) e f)
    (hX : X ∣ D X) {x : 𝔤} (hx : IsNilpotent (ad k 𝔤 x))
    (hxr : IsCentralizerRegular k x) {A : 𝔏}
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ f ∈
        (borelSubalgebra 𝔥 b).toSubmodule.baseChange R⟦X⟧ := by
  -- `ad` is by definition the action of `𝔤` on itself.
  have hfn : IsNilpotent (ad k 𝔤 f) := t.isNilpotent_toEnd_f (M := 𝔤)
  exact t.exists_pointGauge_sub_mem_borelSubalgebra_of_mk_eq_mk hX
    (Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular hx hfn hxr t.isCentralizerRegular_f) hA

end IsAlgClosed

end Derivation
