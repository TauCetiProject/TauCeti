/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Center
public import TauCeti.Algebra.Lie.Current.NormalOrder.Basic
public import TauCeti.Algebra.Lie.Killing.Duality

import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Segal--Sugawara modes in the completed enveloping algebra

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form `κ_L` is
nondegenerate, let `Φ` be an invariant symmetric form on `L`, and let `Û = lim_N U / I_N` be the
completed enveloping algebra of the residue central extension of `Φ` at the central value `a`
(`TauCeti.CurrentAlgebra.CompletedEnveloping`). Applying `normalOrderedMode` to the Killing
Casimir tensor `(killingForm K L).casimir ∈ L ⊗[K] L` yields the **Segal--Sugawara
modes**

`Sₙ = ∑ᵢ :xᵢ yᵢ:_n ∈ Û`,

the modes of the normally ordered Casimir field `∑ᵢ :J^{xᵢ}(z) J^{yᵢ}(z):`
(`TauCeti.CurrentAlgebra.sugawaraMode`), for any basis `xᵢ` of `L` and the basis `yᵢ` dual to it
under `κ_L`. They do not depend on the basis (`TauCeti.CurrentAlgebra.sugawaraMode_eq_sum`), have
finite-window coordinates and smooth-module actions
(`TauCeti.CurrentAlgebra.limπ_sugawaraMode`, `TauCeti.CurrentAlgebra.limSmul_sugawaraMode`),
carry a factor `d⁻¹` when expanded along the `B`-dual basis of a nondegenerate invariant form `B`
with `κ_L = d • B` and `d ≠ 0` (`TauCeti.CurrentAlgebra.sugawaraMode_eq_inv_smul_sum_dualBasis`),
and are preserved by the completed level comparison for `Ψ = k • Φ`
(`TauCeti.CurrentAlgebra.levelCompletedEnvelopingEquiv_sugawaraMode`).

The main result is the commutator of a current with these modes
(`TauCeti.CurrentAlgebra.toCompletedEnveloping_mul_sugawaraMode_sub_mul`): for the current
generator `z_k` of the mode `z ⊗ tᵏ`,

`[z_k, Sₙ] = k (z - 2 a w)_{n+k}`, where `κ_L(w, y) = Φ(z, y)` for all `y`.

It follows from the commutator of a current with a normally ordered mode
(`TauCeti.CurrentAlgebra.toCompletedEnveloping_mul_normalOrderedMode_sub_mul`): the Leibniz terms
cancel because `∑ᵢ xᵢ ⊗ yᵢ` is invariant, the reordering terms give the adjoint Casimir operator
`∑ᵢ ⁅⁅z, xᵢ⁆, yᵢ⁆ = z` (`TauCeti.sum_lie_lie_killingDualBasis`), the central contractions give
`2 a w`, and the central constant vanishes because `∑ᵢ ⁅xᵢ, yᵢ⁆ = 0`. If `Φ = c • κ_L` then
`w = c z` and `[z_k, Sₙ] = k (1 - 2 a c) z_{n+k}`. When `Φ = c • κ_L` and `1 - 2 a c ≠ 0`, the
normalised modes `Lₘ = (1 - 2 a c)⁻¹ Sₘ` (`TauCeti.CurrentAlgebra.sugawaraVirasoro`) satisfy
`[Lₘ, z_k] = -k z_{m+k}`, with Sugawara central charge `c_{Vir} = -(2 a c) / (1 - 2 a c) · dim L`
(`TauCeti.CurrentAlgebra.sugawaraCentralCharge`, which gives the central term in the Virasoro
relations when `2 ≠ 0` and `3 ≠ 0`).

**The critical level.** In arbitrary characteristic, the critical condition is `2 a Φ = κ_L`: when
`2 a Φ = κ_L`, every `Sₙ` commutes with all currents, so it lies in the center of `Û`
(`TauCeti.CurrentAlgebra.sugawaraMode_mem_center`). When `2 ≠ 0`, for the affine level form
`κ = -Φ` at `a = 1` this is `κ = -½ κ_L`, the critical level `κ_c`.

The general construction and current commutator above need no characteristic or algebraic-closure
hypothesis. In `TauCeti.Algebra.Lie.Current.Sugawara.Normalization`, when `2 ≠ 0` and
`κ_L = (2 d) • κ₀` with `d ≠ 0`, specialising `Φ = -(k • κ₀)` (`(-k / (2 d)) • κ_L`) and `a = 1`
gives the `κ₀`-dual-basis formula `Lₘ = (2 (k + d))⁻¹ ∑ᵢ :bᵢ b^i:_m`
(`TauCeti.CurrentAlgebra.sugawaraVirasoro_eq_sum_dualBasis`) and the scalar
`c_{Vir} = k · dim L / (k + d)` (`TauCeti.CurrentAlgebra.sugawaraCentralCharge_neg_div_two_mul`).
Over characteristic zero for a simple Lie algebra `L` equipped with a Cartan subalgebra `H` whose
adjoint action is triangularizable and a base `bp` of its root system, taking `d = h^∨` (the dual
Coxeter number, `RootPairing.Base.dualCoxeterNumber`, with `κ_L = 2 h^∨ κ₀`) gives the
specialisations `TauCeti.CurrentAlgebra.sugawaraVirasoro_eq_sum_dualBasis_of_dualCoxeterNumber` and
`TauCeti.CurrentAlgebra.sugawaraCentralCharge_of_dualCoxeterNumber`.

The homothety `t ↦ u t` scales `Sₙ` by `u ^ n` at every central value
(`TauCeti.CurrentAlgebra.coordinateCompletedEnvelopingAut_homothety_sugawaraMode`). The finite
Killing-dual contraction uses finite-dimensionality of `L` and nondegeneracy of its Killing form.
The normal-order scaling law applies to every Lie algebra over the field. At the critical level
the coordinate action preserves the center, and the scaling law computes the transport of
central characters on the Sugawara modes.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraMode`: the Segal--Sugawara modes `Sₙ = ∑ᵢ :xᵢ yᵢ:_n`.
* `TauCeti.CurrentAlgebra.sugawaraVirasoro`: the normalised Segal--Sugawara Virasoro modes
  `Lₘ = (1 - 2 a c)⁻¹ Sₘ`.
* `TauCeti.CurrentAlgebra.sugawaraCentralCharge`: the Sugawara central charge
  `-(2 a c) / (1 - 2 a c) · dim L`.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraMode_eq_sum`: `Sₙ` may be computed in any basis.
* `TauCeti.CurrentAlgebra.coordinateCompletedEnvelopingAut_homothety_sugawaraMode`: a homothety
  scales `Sₙ` by `u ^ n` at every central value.
* `TauCeti.CurrentAlgebra.lieHom_mul_lift_lieHomNormalOrderedMode_casimir_sub_mul`: the commutator
  of a current with `∑ᵢ :xᵢ yᵢ:_n`, for the image of the central extension in any topological
  algebra in which the normally ordered products converge.
* `TauCeti.CurrentAlgebra.toCompletedEnveloping_mul_sugawaraMode_sub_mul`: the commutator
  `[z_k, Sₙ] = k (z - 2 a w)_{n+k}`.
* `TauCeti.CurrentAlgebra.toCompletedEnveloping_mul_sugawaraMode_sub_mul_of_eq_smul_killingForm`:
  for `Φ = c κ_L`, the commutator `[z_k, Sₙ] = k (1 - 2 a c) z_{n+k}`.
* `TauCeti.CurrentAlgebra.sugawaraVirasoro_mul_toCompletedEnveloping_sub_mul`:
  for `Φ = c κ_L` and `1 - 2 a c ≠ 0`, `[Lₘ, z_k] = -k z_{m+k}`.
* `TauCeti.CurrentAlgebra.two_mul_ne_zero_of_smul_eq_killingForm`,
  `TauCeti.CurrentAlgebra.neZero_two_of_smul_eq_killingForm`: at the critical level of a nontrivial
  Lie algebra `2 a ≠ 0`, and in particular the characteristic is not two.
* `TauCeti.CurrentAlgebra.neg_six_div_mul_finrank_ne_zero`: in characteristic zero also
  `-6 / (a dim L) ≠ 0`.
* `TauCeti.CurrentAlgebra.sugawaraMode_mem_center`: at the critical level `2 a Φ = κ_L`, the
  Segal--Sugawara modes are central.
* `TauCeti.CurrentAlgebra.limπ_sugawaraMode`, `TauCeti.CurrentAlgebra.limSmul_sugawaraMode`:
  finite-window formulas for the coordinates and smooth-module action of `Sₙ`.
* `TauCeti.CurrentAlgebra.limSmul_sugawaraMode_zero_of_forall_smul_eq_zero`: on a vector killed by
  the currents of positive order, `S₀` acts as a sum of products of constant currents.
* `TauCeti.CurrentAlgebra.sugawaraMode_eq_inv_smul_sum_dualBasis`: expansion of `Sₙ` along the
  `B`-dual basis when `κ_L = d • B`.
* `TauCeti.CurrentAlgebra.levelCompletedEnvelopingEquiv_sugawaraMode`,
  `TauCeti.CurrentAlgebra.levelCompletedEnvelopingEquiv_sugawaraVirasoro`: compatibility with the
  completed level comparison, including at level zero.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.1, for the Segal--Sugawara vector and
  its commutation relations with the currents, and Corollary 3.2.2, for the centrality of its
  Fourier coefficients at the critical level.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.5.10.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

section Sugawara

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "ιK[" x ", " m "]" =>
  toCompletedEnveloping Φ hΦ hΦs a
    (envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a (HahnSeries.single m (1 : K) ⊗ₜ[K] x))

variable [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- **The Segal--Sugawara modes** `Sₙ = ∑ᵢ :xᵢ yᵢ:_n` in `Û`, obtained by applying
`TauCeti.CurrentAlgebra.normalOrderedMode` to `(killingForm K L).casimir`: the modes of
the normally ordered Casimir field `∑ᵢ :J^{xᵢ}(z) J^{yᵢ}(z):`, without any normalising factor.
`TauCeti.CurrentAlgebra.sugawaraMode_eq_sum` evaluates `Sₙ` as `∑ᵢ :bᵢ b'ᵢ:_n` in any basis `b`
and its Killing-dual basis `b'`. -/
def sugawaraMode (n : ℤ) : CompletedEnveloping Φ hΦ hΦs a :=
  TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a n) (killingForm K L).casimir

variable {Φ hΦ hΦs a}

/-- The Segal--Sugawara mode `Sₙ` is obtained by applying `normalOrderedMode` to
`(killingForm K L).casimir`. -/
theorem sugawaraMode_def (n : ℤ) :
    sugawaraMode Φ hΦ hΦs a n =
      TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a n) (killingForm K L).casimir :=
  (rfl)

/-- **The Segal--Sugawara modes may be computed in any basis**: `Sₙ = ∑ᵢ :xᵢ yᵢ:_n` for every basis
`xᵢ` of `L` and its Killing-dual basis `yᵢ`. -/
theorem sugawaraMode_eq_sum {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L)
    (n : ℤ) :
    sugawaraMode Φ hΦ hΦs a n =
      ∑ i, normalOrderedMode Φ hΦ hΦs a n (b i) (killingDualBasis b i) := by
  rw [sugawaraMode, casimir_killingForm_eq_sum b, map_sum]
  simp only [TensorProduct.lift.tmul]

/-- Under the coordinate substitution `t ↦ u t`, the Segal--Sugawara mode `Sₙ` maps to
`u ^ n • Sₙ`. This holds at every central value, without a critical-level assumption. -/
@[simp]
theorem coordinateCompletedEnvelopingAut_homothety_sugawaraMode
    (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)
    (u : Kˣ) (n : ℤ) :
    coordinateCompletedEnvelopingAut Φ hΦ hΦs a (FormalCoordinate.homothety u).substAlgEquiv
        (sugawaraMode Φ hΦ hΦs a n) =
      (u : K) ^ n • sugawaraMode Φ hΦ hΦs a n := by
  rw [sugawaraMode_eq_sum (Module.finBasis K L), map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    coordinateCompletedEnvelopingAut_homothety_normalOrderedMode Φ hΦ hΦs a u n _ _

/-- **The commutator of a current with the modes of the normally ordered Casimir field**, for a Lie
algebra morphism `F` from the central extension to a topological algebra `A` in which the normally
ordered products converge. Let `z_k` be the image of the mode `z ⊗ tᵏ`, let `κ` be the image of the
central element, and let `w` be dual to `Φ(z, ·)` under the Killing form. If `Sₙ = ∑ᵢ :xᵢ yᵢ:_n` is
formed in `A`, then `[z_k, Sₙ] = k z_{n+k} - 2 k κ w_{n+k}`. -/
theorem lieHom_mul_lift_lieHomNormalOrderedMode_casimir_sub_mul {A : Type*} [Ring A] [Algebra K A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (F : ofTwoCocycle (twoCocycleOfBilinear K L Φ hΦ hΦs) →ₗ⁅K⁆ A)
    (hF : ∀ (n : ℤ) (x y : L), Summable fun m ↦ lieHomNormalOrderedSummand F 0 n m x y)
    {z w : L} (hw : ∀ y, killingForm K L w y = Φ z y) (k n : ℤ) :
    F (ofProd _ (HahnSeries.single k (1 : K) ⊗ₜ[K] z, 0)) *
          TensorProduct.lift (lieHomNormalOrderedMode F hF n) (killingForm K L).casimir -
        TensorProduct.lift (lieHomNormalOrderedMode F hF n) (killingForm K L).casimir *
          F (ofProd _ (HahnSeries.single k (1 : K) ⊗ₜ[K] z, 0)) =
      (k : K) • F (ofProd _ (HahnSeries.single (n + k) (1 : K) ⊗ₜ[K] z, 0)) -
        (2 * k : K) • (F (centralElement _) *
          F (ofProd _ (HahnSeries.single (n + k) (1 : K) ⊗ₜ[K] w, 0))) := by
  classical
  set b := Module.finBasis K L
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  -- The image of the mode `x ⊗ tⁿ⁺ᵏ`, as a linear map in `x`.
  let G : L →ₗ[K] A :=
    F.toLinearMap ∘ₗ (ofProdLinearEquiv _).toLinearMap ∘ₗ LinearMap.inl K _ _ ∘ₗ
      TensorProduct.mk K _ L (HahnSeries.single (n + k) (1 : K))
  have hG (x : L) : F (ofProd _ (HahnSeries.single (n + k) (1 : K) ⊗ₜ[K] x, 0)) = G x := by simp [G]
  rw [casimir_killingForm_eq_sum b]
  simp only [map_sum, TensorProduct.lift.tmul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp only [lieHom_mul_lieHomNormalOrderedMode_sub_mul, hG, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_apply_lie_killingDualBasis_add_eq_zero, zero_add]
  -- The double brackets sum to `z`: the adjoint Casimir operator is the identity.
  have h₁ : ∑ i, (k : K) • G ⁅⁅z, b i⁆, killingDualBasis b i⁆ = (k : K) • G z := by
    rw [← Finset.smul_sum, ← map_sum, sum_lie_lie_killingDualBasis]
  -- The contractions with `Φ z` are both the Killing-dual vector `w`.
  have h₂ : ∑ i, (k * Φ z (b i)) • (F (centralElement _) * G (killingDualBasis b i)) =
      (k : K) • (F (centralElement _) * G w) := by
    simp only [mul_smul, ← mul_smul_comm, ← map_smul, ← Finset.mul_sum, ← map_sum,
      ← Finset.smul_sum, ← hw]
    rw [LinearMap.BilinForm.sum_apply_smul_dualBasis hnd b w]
  have h₃ : ∑ i, (k * Φ z (killingDualBasis b i)) • (F (centralElement _) * G (b i)) =
      (k : K) • (F (centralElement _) * G w) := by
    simp only [mul_smul, ← mul_smul_comm, ← map_smul, ← Finset.mul_sum, ← map_sum,
      ← Finset.smul_sum, ← hw, LieModule.traceForm_comm K L L w]
    rw [LinearMap.BilinForm.sum_apply_dualBasis_smul hnd b w]
  -- The central terms vanish, since `∑ᵢ Φ(⁅z, xᵢ⁆, yᵢ) = Φ(z, ∑ᵢ ⁅xᵢ, yᵢ⁆) = 0`.
  have h₄ : ∑ i, (if n + k = 0 then ((k * (k - 1) / 2 : ℤ) : K) *
      Φ ⁅z, b i⁆ (killingDualBasis b i) else 0) • F (centralElement _) = 0 := by
    have hc : ∑ i, Φ ⁅z, b i⁆ (killingDualBasis b i) = 0 := by
      have hi (i) : Φ ⁅z, b i⁆ (killingDualBasis b i) = Φ z ⁅b i, killingDualBasis b i⁆ := by
        rw [← lie_skew, map_neg, LinearMap.neg_apply, hΦ, neg_neg]
      simp only [hi]
      rw [← map_sum, sum_lie_killingDualBasis_eq_zero, map_zero]
    rw [← Finset.sum_smul]
    split_ifs
    · rw [← Finset.mul_sum, hc, mul_zero, zero_smul]
    · simp
  rw [h₁, h₂, h₃, h₄]
  module

/-- **The commutator of a current with the Segal--Sugawara modes.** For the current generator `z_k`
of the mode `z ⊗ tᵏ` and the vector `w` dual to `Φ(z, ·)` under the Killing form,
`[z_k, Sₙ] = k (z - 2 a w)_{n+k}`. -/
theorem toCompletedEnveloping_mul_sugawaraMode_sub_mul {z w : L}
    (hw : ∀ y, killingForm K L w y = Φ z y) (k n : ℤ) :
    ιK[z, k] * sugawaraMode Φ hΦ hΦs a n - sugawaraMode Φ hΦ hΦs a n * ιK[z, k] =
      (k : K) • ιK[z - (2 * a) • w, n + k] := by
  simp only [envelopingι_apply, sugawaraMode, normalOrderedMode_def]
  refine (lieHom_mul_lift_lieHomNormalOrderedMode_casimir_sub_mul _
    (summable_lieHomNormalOrderedSummand_toCompletedEnveloping Φ hΦ hΦs a) hw k n).trans ?_
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, CentralQuotient.ι_self, AlgHom.commutes,
    ← Algebra.smul_def, ← envelopingι_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
    map_sub, map_smul]
  module

/-- **The commutator of a current with the Segal--Sugawara modes, for a multiple of the Killing
form.** If `Φ = c κ_L`, then `[z_k, Sₙ] = k (1 - 2 a c) z_{n+k}`. -/
theorem toCompletedEnveloping_mul_sugawaraMode_sub_mul_of_eq_smul_killingForm {c : K}
    (h : Φ = c • killingForm K L) (z : L) (k n : ℤ) :
    ιK[z, k] * sugawaraMode Φ hΦ hΦs a n - sugawaraMode Φ hΦ hΦs a n * ιK[z, k] =
      ((k : K) * (1 - 2 * a * c)) • ιK[z, n + k] := by
  have hz : z - (2 * a) • c • z = (1 - 2 * a * c) • z := by module
  rw [toCompletedEnveloping_mul_sugawaraMode_sub_mul (w := c • z) (fun y ↦ by simp [h]),
    hz, TensorProduct.tmul_smul, map_smul, map_smul, smul_smul]

omit [FiniteDimensional K L] in
/-- At the critical level `2 a Φ = κ_L` of a nontrivial Lie algebra with nondegenerate Killing form
the scalar `2 a` is not zero. -/
theorem two_mul_ne_zero_of_smul_eq_killingForm [Nontrivial L]
    (h : (2 * a) • Φ = killingForm K L) : 2 * a ≠ 0 := fun ha ↦
  (LieAlgebra.IsKilling.killingForm_nondegenerate K L).ne_zero (by rw [← h, ha, zero_smul])

omit [FiniteDimensional K L] in
/-- At the critical level `2 a Φ = κ_L` of a nontrivial Lie algebra with nondegenerate Killing form
the characteristic is not two. -/
theorem neZero_two_of_smul_eq_killingForm [Nontrivial L]
    (h : (2 * a) • Φ = killingForm K L) : NeZero (2 : K) :=
  ⟨left_ne_zero_of_mul (two_mul_ne_zero_of_smul_eq_killingForm h)⟩

omit [FiniteDimensional K L] in
/-- At the critical level `2 a Φ = κ_L` of a nontrivial Lie algebra in characteristic zero the
scalar `-6 / (a dim L)` is not zero. -/
theorem neg_six_div_mul_finrank_ne_zero [CharZero K] [Nontrivial L]
    (h : (2 * a) • Φ = killingForm K L) : -(6 / (a * Module.finrank K L)) ≠ 0 := by
  have h2 := two_mul_ne_zero_of_smul_eq_killingForm h
  have : FiniteDimensional K L := finite_of_isKilling
  simp [right_ne_zero_of_mul h2, Module.finrank_pos.ne']

omit [FiniteDimensional K L] in
/-- At the critical level `2 a Φ = κ_L` one can halve the central value, even if the Lie algebra is
zero and the characteristic is two. -/
theorem two_mul_half_smul_eq_of_smul_eq_killingForm (h : (2 * a) • Φ = killingForm K L) :
    (2 * (a / 2)) • Φ = a • Φ := by
  rcases subsingleton_or_nontrivial L with _ | _
  · exact Subsingleton.elim _ _
  have := neZero_two_of_smul_eq_killingForm h
  rw [mul_div_cancel₀ _ two_ne_zero]

/-- **The Segal--Sugawara modes are central at the critical level.** If `2 a Φ = κ_L` (in
arbitrary characteristic; when `2 ≠ 0`, for the affine level form `κ = -Φ` at central value `1` this
is the critical level `κ = -½ κ_L`), then every `Sₙ` lies in the center of `Û`. -/
theorem sugawaraMode_mem_center (h : (2 * a) • Φ = killingForm K L) (n : ℤ) :
    sugawaraMode Φ hΦ hΦs a n ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) := by
  refine mem_center_iff_forall_commute_single.2 fun k z ↦ ?_
  rcases subsingleton_or_nontrivial L with _ | _
  · simp [Subsingleton.elim z 0]
  have ha := two_mul_ne_zero_of_smul_eq_killingForm h
  rw [Commute, SemiconjBy, ← sub_eq_zero, toCompletedEnveloping_mul_sugawaraMode_sub_mul
    (w := (2 * a)⁻¹ • z) fun y ↦ by
      simp only [← h, map_smul, LinearMap.smul_apply, inv_smul_smul₀ ha],
    smul_inv_smul₀ ha, sub_self, TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]

end Sugawara

/-! ### Coordinates, smooth action, rescaled forms and level comparison -/

section Basic

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

section FixedForm

variable {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "UK" => CentralQuotient K (centralElement (twoCocycleOfBilinear K L Φ hΦ hΦs)) a

/-- **The coordinates of the Segal--Sugawara modes are finite sums.** Modulo `I_N`, `Sₙ` is
represented in any basis `b` by the summands of `:bᵢ b'ᵢ:_n` in the window
`min (n + 1 - N) 0 ≤ m < N`. -/
theorem limπ_sugawaraMode {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L)
    (n : ℤ) (N : ℕ) :
    (orderQuotientTower Φ hΦ hΦs a).limπ N (sugawaraMode Φ hΦ hΦs a n) =
      ModuleTower.quotientsπ _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) N
        (∑ i, ∑ m ∈ Finset.Ico (min (n + 1 - N) 0) N,
          normalOrderedSummand Φ hΦ hΦs a 0 n m (b i) (killingDualBasis b i)) := by
  rw [sugawaraMode_eq_sum b, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ limπ_normalOrderedMode n (b i) (killingDualBasis b i) N

/-- **The action of a Segal--Sugawara mode on a smooth vector is a finite sum.** On a vector `v`
killed by `I_N`, `Sₙ` acts in any basis `b` by the summands with `min (n + 1 - N) 0 ≤ m < N`. -/
theorem limSmul_sugawaraMode {M : ModuleCat UK}
    (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n) M)
    {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L) (n : ℤ) {v : M} {N : ℕ}
    (hv : ∀ c ∈ orderLeftIdeal Φ hΦ hΦs a N, c • v = 0) :
    ModuleTower.limSmul hM (sugawaraMode Φ hΦ hΦs a n) v =
      ∑ i, ∑ m ∈ Finset.Ico (min (n + 1 - N) 0) N,
        normalOrderedSummand Φ hΦ hΦs a 0 n m (b i) (killingDualBasis b i) • v := by
  rw [ModuleTower.limSmul_eq_smul hM _ hv (limπ_sugawaraMode b n N).symm]
  simp only [Finset.sum_smul]

/-- **`S₀` on a vector killed by the currents of positive order** is the sum `∑ᵢ (b^i ⊗ 1)(bᵢ ⊗ 1)`
of products of constant currents, for a basis `b` and its Killing dual basis `b^i`. This applies to
the highest weight vectors of all smooth modules, such as the generators of Verma modules. -/
theorem limSmul_sugawaraMode_zero_of_forall_smul_eq_zero {M : ModuleCat UK}
    (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n) M)
    {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L) {v : M}
    (hv : ∀ c ∈ orderLeftIdeal Φ hΦ hΦs a 1, c • v = 0) :
    ModuleTower.limSmul hM (sugawaraMode Φ hΦ hΦs a 0) v =
      ∑ i, envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a (1 ⊗ₜ killingDualBasis b i) •
        envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a (1 ⊗ₜ b i) • v := by
  rw [limSmul_sugawaraMode hM b 0 (N := 1) hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Finset.Ico (min ((0 : ℤ) + 1 - (1 : ℕ)) 0) (1 : ℕ) = {0} by decide,
    Finset.sum_singleton, normalOrderedSummand_of_le le_rfl, sub_zero, HahnSeries.single_zero_one,
    mul_smul]

/-- **Expansion of the Segal--Sugawara modes along a rescaled bilinear form.** If `κ_L = d • B` for
a nondegenerate form `B` and `d ≠ 0`, then `Sₙ = d⁻¹ • ∑ᵢ :bᵢ b^i:_n`, where `b^i` is the basis
dual to `b` under `B`. -/
theorem sugawaraMode_eq_inv_smul_sum_dualBasis {B : LinearMap.BilinForm K L}
    (hB : B.Nondegenerate) {d : K} (hd : d ≠ 0) (h : killingForm K L = d • B)
    {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L) (n : ℤ) :
    sugawaraMode Φ hΦ hΦs a n =
      d⁻¹ • ∑ i, normalOrderedMode Φ hΦ hΦs a n (b i) (B.dualBasis hB b i) := by
  have hcongr (B₁ B₂ : LinearMap.BilinForm K L) (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate)
      (heq : B₁ = B₂) (i : ι) : B₁.dualBasis h₁ b i = B₂.dualBasis h₂ b i := by
    subst heq
    rfl
  rw [sugawaraMode_eq_sum b, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [killingDualBasis, hcongr _ (d • B) _
    ((TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hd)).mpr hB) h,
    b.dualBasis_smul_apply B hB d hd i, map_smul]

/-- **The normalised Segal--Sugawara Virasoro modes** `Lₘ = (1 - 2 a c)⁻¹ Sₘ` in `Û` (totalised to
`0` when `1 - 2 a c = 0`). When `Φ = c • κ_L` and `1 - 2 a c ≠ 0`, they satisfy
`[Lₘ, z_k] = -k z_{m+k}` and (when `2, 3 ≠ 0`) the Virasoro commutation relations. -/
def sugawaraVirasoro (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
    (a c : K) (m : ℤ) : CompletedEnveloping Φ hΦ hΦs a :=
  (1 - 2 * a * c)⁻¹ • sugawaraMode Φ hΦ hΦs a m

/-- The normalised Segal--Sugawara Virasoro mode `Lₘ` is `(1 - 2 a c)⁻¹ • Sₘ`. -/
theorem sugawaraVirasoro_def (c : K) (m : ℤ) :
    sugawaraVirasoro Φ hΦ hΦs a c m = (1 - 2 * a * c)⁻¹ • sugawaraMode Φ hΦ hΦs a m :=
  (rfl)

/-- At the critical parameter `1 - 2 * a * c = 0`, the totalised Segal--Sugawara Virasoro mode
vanishes. -/
@[simp]
theorem sugawaraVirasoro_eq_zero_of_one_sub_two_mul_eq_zero {c : K} (hc : 1 - 2 * a * c = 0)
    (m : ℤ) :
    sugawaraVirasoro Φ hΦ hΦs a c m = 0 := by
  simp [sugawaraVirasoro_def, hc]

/-- **The commutator of a normalised Segal--Sugawara Virasoro mode with a current mode**:
`[Lₘ, z_k] = -k z_{m+k}` whenever `Φ = c • κ_L` and `1 - 2 a c ≠ 0`. -/
theorem sugawaraVirasoro_mul_toCompletedEnveloping_sub_mul {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (z : L) (m k : ℤ) :
    sugawaraVirasoro Φ hΦ hΦs a c m *
        toCompletedEnveloping Φ hΦ hΦs a
          (envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
            (HahnSeries.single k (1 : K) ⊗ₜ[K] z)) -
        toCompletedEnveloping Φ hΦ hΦs a
          (envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
            (HahnSeries.single k (1 : K) ⊗ₜ[K] z)) *
          sugawaraVirasoro Φ hΦ hΦs a c m =
      (-(k : K)) • toCompletedEnveloping Φ hΦ hΦs a
        (envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
          (HahnSeries.single (m + k) (1 : K) ⊗ₜ[K] z)) := by
  rw [sugawaraVirasoro_def, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    ← neg_sub (toCompletedEnveloping Φ hΦ hΦs a _ * _),
    toCompletedEnveloping_mul_sugawaraMode_sub_mul_of_eq_smul_killingForm h,
    smul_neg, smul_smul, ← neg_smul]
  congr 1
  field_simp

end FixedForm

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
variable (K L) in
/-- **The Sugawara central charge scalar** `-(2 a c) / (1 - 2 a c) · dim L` (totalised to `0` at
the critical parameter `1 - 2 a c = 0`). When `Φ = c • κ_L`, `1 - 2 a c ≠ 0`, and `2, 3 ≠ 0` in
`K`, this is the central charge `c_{Vir}` in the Virasoro commutation relation
`sugawaraVirasoro_mul_sugawaraVirasoro_sub_mul`. For the affine level form `κ = -Φ = k κ₀` with
`κ_L = 2 h^∨ κ₀`, `2 ≠ 0`, and `h^∨ ≠ 0` in `K`, the specialisation
`sugawaraCentralCharge K L 1 (-k / (2 * h^∨))` equals `k · dim L / (k + h^∨)`. -/
def sugawaraCentralCharge (a c : K) : K :=
  -(2 * a * c) / (1 - 2 * a * c) * (Module.finrank K L : K)

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
variable (K L) in
/-- The Sugawara central charge is `-(2 a c) / (1 - 2 a c) · dim L`. -/
theorem sugawaraCentralCharge_def (a c : K) :
    sugawaraCentralCharge K L a c = -(2 * a * c) / (1 - 2 * a * c) * (Module.finrank K L : K) :=
  (rfl)

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
variable (K L) in
/-- At the critical parameter `1 - 2 * a * c = 0`, the totalised Sugawara central charge scalar
vanishes. -/
@[simp]
theorem sugawaraCentralCharge_eq_zero_of_one_sub_two_mul_eq_zero {a c : K}
    (hc : 1 - 2 * a * c = 0) :
    sugawaraCentralCharge K L a c = 0 := by
  simp [sugawaraCentralCharge_def, hc]

/-- **The completed level comparison preserves the Segal--Sugawara modes.** If `Ψ = k • Φ`, the
completed level comparison from `Û(ĝ_Ψ)` at central value `1` to `Û(ĝ_Φ)` at central value `k`
sends `Sₙ` to `Sₙ`, for every `k : K`, including `k = 0`. -/
@[simp]
theorem levelCompletedEnvelopingEquiv_sugawaraMode {Φ Ψ : LinearMap.BilinForm K L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm)
    {k : K} (h : Ψ = k • Φ) (n : ℤ) :
    levelCompletedEnvelopingEquiv hΦ hΦs hΨ hΨs h (sugawaraMode Ψ hΨ hΨs 1 n) =
      sugawaraMode Φ hΦ hΦs k n := by
  rw [sugawaraMode_eq_sum (Module.finBasis K L), sugawaraMode_eq_sum (Module.finBasis K L), map_sum]
  simp only [levelCompletedEnvelopingEquiv_normalOrderedMode]

/-- **The completed level comparison preserves the normalised Segal--Sugawara Virasoro modes.** If
`Ψ = k • Φ`, then `Lₘ` at central value `1` for `Ψ = (k * c) • κ_L` maps to `Lₘ` at central value
`k` for `Φ = c • κ_L`. -/
@[simp]
theorem levelCompletedEnvelopingEquiv_sugawaraVirasoro {Φ Ψ : LinearMap.BilinForm K L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm)
    {k : K} (h : Ψ = k • Φ) (c : K) (m : ℤ) :
    levelCompletedEnvelopingEquiv hΦ hΦs hΨ hΨs h (sugawaraVirasoro Ψ hΨ hΨs 1 (k * c) m) =
      sugawaraVirasoro Φ hΦ hΦs k c m := by
  simp only [sugawaraVirasoro, map_smul, levelCompletedEnvelopingEquiv_sugawaraMode,
    one_mul, mul_assoc]

end Basic

end TauCeti.CurrentAlgebra
