/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.CompletedDerivation
public import TauCeti.Algebra.Lie.Current.Vacuum.Center
public import TauCeti.Algebra.Lie.Current.Vacuum.StateField
public import TauCeti.Algebra.Lie.Current.NormalOrder.Basic
import TauCeti.Algebra.Lie.Current.NormalOrder.Field

/-!
# Modes of vacuum states in the completed enveloping algebra

Let `V = U / I₀` be the vacuum module of an invariant symmetric form `Φ` on a Lie algebra `L` at the
central value `a`, and let `Û = lim_N U / I_N` be the completed enveloping algebra
(`TauCeti.CurrentAlgebra.CompletedEnveloping`). This file attaches to every state `v ∈ V` its modes
`v₍ₙ₎ ∈ Û`, for `n : ℤ` (`TauCeti.CurrentAlgebra.vacuumMode`). They are the coefficients of the
field of `v`: on every smooth module `M` the mode `v₍ₙ₎` acts as the coefficient `Y_M(v)[[n]]` of
`TauCeti.CurrentAlgebra.vacuumStateField` (`TauCeti.CurrentAlgebra.limSmul_vacuumMode`). The
coordinate of `v₍ₙ₎` in `U / I_N` is the value of `Y_{U / I_N}(v)[[n]]` at the class of `1`.

The modes of `|0⟩` are `δ_{n, -1}`, those of `x₋₁|0⟩` are the currents `xₙ = x ⊗ tⁿ`, and those of
`x₋₁y₋₁|0⟩` are the normally ordered modes `:x y:ₙ₋₁` of
`TauCeti.CurrentAlgebra.normalOrderedMode`. Commutators with currents are given by

`[xₘ, v₍ₙ₎] = ∑ⱼ (m choose j) (xⱼ v)₍ₘ₊ₙ₋ⱼ₎`.

In particular, if `v` is killed by all `xⱼ` with `j ≥ 0`, then every mode of `v` commutes with the
currents and is therefore central in `Û`. Conversely, a central element `z ∈ Û` gives the state
`z|0⟩`, which is killed by these `xⱼ`, and `v = v₍₋₁₎|0⟩`. So the center of the affine vertex
algebra consists of the states whose modes are all central, and it is the image of the center of
`Û` under `z ↦ z|0⟩`. This holds for every Lie algebra, every invariant symmetric form and every
central value, provided the vacuum module is additively torsion-free (`HasUniqueDiv`), which the
vertex algebra structure requires; the statements about `vacuumMode` alone do not need this. It does
not say how large the center is.

## Main definitions

* `TauCeti.CurrentAlgebra.vacuumMode`: the mode `v₍ₙ₎ ∈ Û` of a state `v` of the vacuum module.

## Main results

* `TauCeti.CurrentAlgebra.limSmul_vacuumMode`: on smooth modules, `v₍ₙ₎` acts as the coefficient of
  the field of `v`.
* `TauCeti.CurrentAlgebra.vacuumMode_vacuum`,
  `TauCeti.CurrentAlgebra.vacuumMode_ncoeff_currentField_vacuum`,
  `TauCeti.CurrentAlgebra.vacuumMode_ncoeff_currentField_ncoeff_currentField_vacuum`: the modes of
  `|0⟩`, `x₋₁|0⟩` and `x₋₁y₋₁|0⟩`.
* `TauCeti.CurrentAlgebra.toCompletedEnveloping_mul_vacuumMode_sub_mul`: the commutator formula.
* `TauCeti.CurrentAlgebra.vacuumMode_ncoeff_currentField_sub_sum_mem`: the modes of `xₙ v` in terms
  of those of `v`, modulo the kernel of `Û → U / I_N`.
* `TauCeti.CurrentAlgebra.tendsto_vacuumMode_atTop`: `v₍ₙ₎` tends to zero as `n` tends to `∞`.
* `TauCeti.CurrentAlgebra.vacuumMode_vacuumTranslation`: `(T v)₍ₙ₎ = -n v₍ₙ₋₁₎`.
* `TauCeti.CurrentAlgebra.coordinateCompletedEnvelopingAut_homothety_vacuumMode`: the coordinate
  change `t ↦ u t` sends `v₍ₘ₎` to `uᵐ⁺¹ (u · v)₍ₘ₎`.
* `TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_one_vacuumMode`,
  `TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_vacuumMode`: the
  vector fields `d/dt` and `t d/dt` send `v₍ₘ₎` to `m v₍ₘ₋₁₎` and to `(m + 1) v₍ₘ₎ - (L₀ v)₍ₘ₎`.
* `TauCeti.CurrentAlgebra.limSmul_vacuumMode_neg_one_vacuum`: `v₍₋₁₎|0⟩ = v`.
* `TauCeti.CurrentAlgebra.vacuumMode_mem_center`: states killed by the nonnegative currents have
  central modes.
* `TauCeti.CurrentAlgebra.tfae_vacuumMode_mem_center`: the converse, and the description by central
  elements of `Û`.
* `TauCeti.CurrentAlgebra.mem_center_vacuumFormalVertexAxioms_iff_forall_vacuumMode_mem_center`,
  `TauCeti.CurrentAlgebra.mem_center_vacuumFormalVertexAxioms_iff_exists_centerToModuleEnd_vacuum_eq`:
  the center of the affine vertex algebra in terms of the center of `Û`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.2, for the map from the vacuum
  module to the completed enveloping algebra, and §3.3, for the center of the vertex algebra.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §4.1--§4.2, for the
  algebra of modes of a vertex algebra and the affine case.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries VertexOperator Topology
open Filter Finset Opposite VertexOperator TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "UK" => CentralQuotient R (centralElement c) a
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "Q" => orderQuotientTower Φ hΦ hΦs a
local notation "smoothQ" =>
  ModuleTower.smoothModules_quotients_obj (exists_forall_mul_mem_orderLeftIdeal_natCast Φ hΦ hΦs a)

local notation "Y[" hM "]" => vacuumStateField hΦ hΦs
  (isSmooth_envelopingAction_of_smoothModules_natCast Φ hΦ hΦs a hM)
  (envelopingAction_mul_sub_mul Φ hΦ hΦs a)

/-- The quotients `U / I_N` as modules over the base ring. -/
@[instance_reducible]
private def moduleOrderQuotient (N : ℕ) : Module R ((orderQuotientTower Φ hΦ hΦs a).obj (op N)) :=
  Module.restrictScalars R UK _

attribute [local instance] moduleOrderQuotient

private theorem isScalarTower_orderQuotient (N : ℕ) :
    IsScalarTower R UK ((orderQuotientTower Φ hΦ hΦs a).obj (op N)) :=
  IsScalarTower.restrictScalars R UK _

attribute [local instance] isScalarTower_orderQuotient

/-! ### The modes -/

/-- **The modes of a vacuum state in the completed enveloping algebra.** The mode `v₍ₙ₎ ∈ Û` of
`v ∈ V` is the element which acts on every smooth module `M` as the coefficient `Y_M(v)[[n]]` of the
field of `v` (`TauCeti.CurrentAlgebra.limSmul_vacuumMode`). By
`TauCeti.CurrentAlgebra.completedEnveloping_ext_limSmul` there is only one such element. -/
def vacuumMode (n : ℤ) : VacuumModule Φ hΦ hΦs a →ₗ[R] CompletedEnveloping Φ hΦ hΦs a where
  toFun v := ⟨fun N ↦ ((Y[smoothQ N] v)[[n]]) ((Q).limπ N 1), (Q).mem_lim.2 fun N ↦ by
    rw [map_ncoeff_vacuumStateField_apply (smoothQ (N + 1)) (smoothQ N)]
    exact congrArg _ (LinearMap.congr_fun ((Q).transition_comp_limπ N) 1)⟩
  map_add' v w := (Q).lim_ext fun N ↦ by
    simp only [map_add, ModuleTower.limπ_apply, Pi.add_apply, LinearMap.add_apply]
  map_smul' r v := (Q).lim_ext fun N ↦ by
    rw [RingHom.id_apply, LinearMap.map_smul_of_tower]
    simp only [map_smul, ModuleTower.limπ_apply, Pi.smul_apply, LinearMap.smul_apply]

/-- The coordinates of a mode, by definition. -/
private theorem limπ_vacuumMode (n : ℤ) (v : V) (N : ℕ) :
    (Q).limπ N (vacuumMode n v) = ((Y[smoothQ N] v)[[n]]) ((Q).limπ N 1) := by
  rw [ModuleTower.limπ_apply]
  rfl

section Module

variable {M : Type*} [AddCommGroup M] [Module R M]
  [Module (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M]
  [IsScalarTower R (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M]
  (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n) (ModuleCat.of
    (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M))

/-- **The modes act by the fields.** On every smooth module `M`, the mode `v₍ₙ₎ ∈ Û` acts as the
mode `Y_M(v)₍ₙ₎` of the field of `v`. -/
theorem limSmul_vacuumMode (n : ℤ) (v : VacuumModule Φ hΦ hΦs a) (m : M) :
    ModuleTower.limSmul hM (vacuumMode n v) m = ((Y[hM] v)[[n]]) m := by
  obtain ⟨N, hN⟩ := smoothModules_iff.1 hM m
  obtain ⟨b, hb⟩ := ModuleTower.quotientsπ_surjective _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)
    N ((Q).limπ N (vacuumMode n v))
  -- The orbit map of `m` factors through `U / I_N`, and it intertwines the fields.
  let f : (Q).obj (op N) →ₗ[UK] M := ModuleTower.quotientsLift _ _ N
    (LinearMap.toSpanSingleton UK M m) fun u hu ↦ hN u hu
  have hf (u : UK) : f (ModuleTower.quotientsπ _ _ N u) = u • m :=
    (ModuleTower.quotientsLift_quotientsπ ..).trans (LinearMap.toSpanSingleton_apply ..)
  rw [ModuleTower.limSmul_eq_smul hM _ hN hb, ← hf, hb, limπ_vacuumMode,
    map_ncoeff_vacuumStateField_apply (smoothQ N) hM, limπ_one, hf, one_smul]

end Module

/-! ### Values -/

/-- The modes of the vacuum: `|0⟩₍₋₁₎ = 1`, and all the others vanish. -/
@[simp]
theorem vacuumMode_vacuum (n : ℤ) :
    vacuumMode n (vacuum Φ hΦ hΦs a) = if n = -1 then 1 else 0 :=
  completedEnveloping_ext_limSmul fun N ↦ by
    rw [limSmul_vacuumMode, vacuumStateField_vacuum, ncoeff_idField]
    split_ifs
    · rw [one_limSmul, one_apply_eq_self]
    · rw [ModuleTower.zero_limSmul, LinearMap.zero_apply]

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))
local notation "ι[" x "," n "]" => toCompletedEnveloping Φ hΦ hΦs a
  (envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a (HahnSeries.single n (1 : R) ⊗ₜ[R] x))

/-- The modes of the generating state `x₋₁|0⟩` are the images of the currents `xₙ = x ⊗ tⁿ`. -/
theorem vacuumMode_ncoeff_currentField_vacuum (x : L) (n : ℤ) :
    vacuumMode n (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) = ι[x, n] :=
  completedEnveloping_ext_limSmul fun N ↦ by
    rw [limSmul_vacuumMode, vacuumStateField_ncoeff_currentField_vacuum, ncoeff_currentField,
      envelopingAction_apply, limSmul_toCompletedEnveloping]

/-- **The commutator formula in the completed enveloping algebra.** If `xⱼ v = 0` for all `j ≥ N`,
then `[xₘ, v₍ₙ₎] = ∑ j < N, (m choose j) (xⱼ v)₍ₘ₊ₙ₋ⱼ₎`. -/
theorem toCompletedEnveloping_mul_vacuumMode_sub_mul (x : L) {v : VacuumModule Φ hΦ hΦs a} {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → ((J x)[[(j : ℤ)]]) v = 0) (m n : ℤ) :
    ι[x, m] * vacuumMode n v - vacuumMode n v * ι[x, m] =
      ∑ j ∈ range N, Ring.choose m j • vacuumMode (m + n - j) (((J x)[[(j : ℤ)]]) v) :=
  (Q).lim_ext fun k ↦ by
    have h := LinearMap.congr_fun (lie_ncoeff_currentField_vacuumStateField hΦ hΦs
      (isSmooth_envelopingAction_of_smoothModules_natCast Φ hΦ hΦs a (smoothQ k))
      (envelopingAction_mul_sub_mul Φ hΦ hΦs a) x hN m n) ((Q).limπ k 1)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
      LinearMap.smul_apply, ← limπ_vacuumMode] at h
    rw [map_sub, limπ_mul, limπ_mul, limSmul_toCompletedEnveloping, limSmul_vacuumMode, map_sum]
    simp only [map_zsmul]
    rw [← h, ncoeff_currentField, envelopingAction_apply, envelopingAction_apply,
      ← map_smul ((Q).limπ k) _ 1, smul_eq_toCompletedEnveloping_mul, mul_one]

/-- For every state `v`, the modes `v₍ₙ₎` tend to zero in `Û` as `n` tends to `∞`. -/
theorem tendsto_vacuumMode_atTop (v : VacuumModule Φ hΦ hΦs a) :
    Tendsto (fun n : ℤ ↦ vacuumMode n v) atTop (𝓝 0) := by
  refine (hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a).tendsto_right_iff.2 fun N _ ↦ ?_
  obtain ⟨K, hK⟩ := (Y[smoothQ N] v).exists_forall_ncoeff_apply_eq_zero ((Q).limπ N 1)
  filter_upwards [eventually_ge_atTop (K : ℤ)] with n hn
  rw [SetLike.mem_coe, mem_completedOrderLeftIdeal, limπ_vacuumMode, hK n hn]

/-- For every state `v`, all but finitely many of the modes `v₍ₘ₊ᵢ₎` with `i ≥ 0` lie in the kernel
of `Û → U / I_N`. -/
theorem exists_forall_vacuumMode_add_mem (v : VacuumModule Φ hΦ hΦs a) (m : ℤ) (N : ℕ) :
    ∃ M : ℕ, ∀ i : ℕ, M ≤ i → vacuumMode (m + i) v ∈ completedOrderLeftIdeal Φ hΦ hΦs a N := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 <| (tendsto_vacuumMode_atTop v).eventually
    ((hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a).mem_of_mem (i := N) trivial)
  exact ⟨(M - m).toNat, fun i hi ↦ hM _ (by omega)⟩

/-- **Translation covariance** of the modes: `(T v)₍ₙ₎ = -n v₍ₙ₋₁₎`. -/
theorem vacuumMode_vacuumTranslation (n : ℤ) (v : VacuumModule Φ hΦ hΦs a) :
    vacuumMode n (vacuumTranslation Φ hΦ hΦs a v) = (-n) • vacuumMode (n - 1) v :=
  (Q).lim_ext fun N ↦ by
    rw [map_zsmul, limπ_vacuumMode, limπ_vacuumMode, vacuumStateField_vacuumTranslation,
      ncoeff_derivative, LinearMap.smul_apply]

/-- The modes of `x₋₁y₋₁|0⟩` are the normally ordered modes: `(x₋₁y₋₁|0⟩)₍ₙ₊₁₎ = :x y:ₙ`. The index
is shifted by one since the mode `[[n + 1]]` of the field has degree `n`. -/
theorem vacuumMode_ncoeff_currentField_ncoeff_currentField_vacuum (x y : L) (n : ℤ) :
    vacuumMode (n + 1) (((J x)[[-1]]) (((J y)[[-1]]) (vacuum Φ hΦ hΦs a))) =
      normalOrderedMode Φ hΦ hΦs a n x y :=
  completedEnveloping_ext_limSmul fun N ↦ by
    rw [limSmul_vacuumMode, vacuumStateField_ncoeff_currentField_apply,
      vacuumStateField_ncoeff_currentField_vacuum, nthProduct_neg_one, normalOrderₗ_apply]
    exact ncoeff_normalOrder_currentField_apply_eq_limSmul Φ hΦ hΦs a (smoothQ N) n x y _

/-- **The mode recursion.** The field of `xₙ v` is the `n`-th product of the current of `x` and the
field of `v`. So modulo the kernel of `Û → U / I_N` the mode `(xₙ v)₍ₘ₎` is the finite sum

`∑ i < M, (-1)ⁱ (n choose i) (xₙ₋ᵢ v₍ₘ₊ᵢ₎ - (-1)ⁿ v₍ₙ₊ₘ₋ᵢ₎ xᵢ)`,

for every `M ≥ N` such that the modes `v₍ₘ₊ᵢ₎` with `i ≥ M` lie in this kernel. -/
theorem vacuumMode_ncoeff_currentField_sub_sum_mem (x : L) (v : VacuumModule Φ hΦ hΦs a) (n m : ℤ)
    {N M : ℕ} (hNM : N ≤ M)
    (hv : ∀ i : ℕ, M ≤ i → vacuumMode (m + i) v ∈ completedOrderLeftIdeal Φ hΦ hΦs a N) :
    vacuumMode m (((J x)[[n]]) v) - ∑ i ∈ range M, (-1 : ℤ) ^ i • Ring.choose n i •
        (ι[x, n - i] * vacuumMode (m + i) v -
          Int.negOnePow n • (vacuumMode (n + m - i) v * ι[x, (i : ℤ)])) ∈
      completedOrderLeftIdeal Φ hΦ hΦs a N := by
  have hx (j : ℤ) : envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a
      (HahnSeries.single j (1 : R) ⊗ₜ[R] x) • (Q).limπ N 1 = (Q).limπ N ι[x, j] := by
    rw [← map_smul ((Q).limπ N) _ 1, smul_eq_toCompletedEnveloping_mul, mul_one]
  have hl (j k : ℤ) : (Q).limπ N (ι[x, j] * vacuumMode k v) =
      envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a (HahnSeries.single j (1 : R) ⊗ₜ[R] x) •
        ((Y[smoothQ N] v)[[k]]) ((Q).limπ N 1) := by
    rw [limπ_mul, limSmul_toCompletedEnveloping, limπ_vacuumMode]
  have hr (j k : ℤ) : (Q).limπ N (vacuumMode k v * ι[x, j]) =
      ((Y[smoothQ N] v)[[k]]) (envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a
        (HahnSeries.single j (1 : R) ⊗ₜ[R] x) • (Q).limπ N 1) := by
    rw [limπ_mul, limSmul_vacuumMode, hx]
  rw [mem_completedOrderLeftIdeal, map_sub, sub_eq_zero, limπ_vacuumMode,
    vacuumStateField_ncoeff_currentField_apply, ncoeff_nthProduct_apply_eq_sum n _ _ m _
      (K := M) (fun i hi ↦ ?_) (fun i hi ↦ ?_), map_sum]
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [map_zsmul, map_sub, Units.smul_def, hl, hr, ncoeff_currentField,
      envelopingAction_apply]
  · rw [ncoeff_currentField, envelopingAction_apply, hx, ← mem_completedOrderLeftIdeal,
      toCompletedEnveloping_mem_completedOrderLeftIdeal_iff]
    exact envelopingι_mem_orderLeftIdeal (single_tmul_mem_orderSubmodule R L (by omega) 1 x)
  · rw [← limπ_vacuumMode, ← mem_completedOrderLeftIdeal]
    exact hv i hi

/-! ### Homotheties -/

section Homothety

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K} (u : Kˣ)

local notation "Aᵤ" =>
  coordinateCompletedEnvelopingAut Φ hΦ hΦs a
    (FormalCoordinate.substAlgEquiv (FormalCoordinate.homothety u))
local notation "Dᵤ" =>
  vacuumCoordinateAction Φ hΦ hΦs a
    (FormalCoordinate.substAlgEquiv (FormalCoordinate.homothety u))
local notation "e[" x ", " n "]" =>
  envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a (HahnSeries.single n (1 : K) ⊗ₜ[K] x)

/-- The inductive step of
`TauCeti.CurrentAlgebra.coordinateCompletedEnvelopingAut_homothety_vacuumMode`: the law for the
modes of `v` implies the law for the modes of `xₙ v`. -/
private theorem coordinateCompletedEnvelopingAut_homothety_vacuumMode_smul
    {v : VacuumModule Φ hΦ hΦs a}
    (hv : ∀ m : ℤ, Aᵤ (vacuumMode m v) = (u : K) ^ (m + 1) • vacuumMode m (Dᵤ v))
    (x : L) (n m : ℤ) :
    Aᵤ (vacuumMode m (e[x, n] • v)) = (u : K) ^ (m + 1) • vacuumMode m (Dᵤ (e[x, n] • v)) := by
  have hu (i j k l : ℤ) (h : i + j = k + l) :
      (u : K) ^ i * (u : K) ^ j = (u : K) ^ k * (u : K) ^ l := by
    rw [← zpow_add₀ u.ne_zero, ← zpow_add₀ u.ne_zero, h]
  -- The current `xⱼ` is multiplied by `uʲ`, in `Û` and on the vacuum module.
  have hA (j : ℤ) : Aᵤ (toCompletedEnveloping Φ hΦ hΦs a e[x, j]) =
      (u : K) ^ j • toCompletedEnveloping Φ hΦ hΦs a e[x, j] := by
    rw [coordinateCompletedEnvelopingAut_toCompletedEnveloping,
      coordinateEnvelopingAut_homothety_envelopingι, map_smul]
  have hD : Dᵤ (e[x, n] • v) = (u : K) ^ n • e[x, n] • Dᵤ v := by
    rw [vacuumCoordinateAction_smul, coordinateEnvelopingAut_homothety_envelopingι, smul_assoc]
  -- Compare the mode recursions of the two sides modulo each `I_N`.
  refine eq_of_forall_sub_mem_completedOrderLeftIdeal fun N ↦ ?_
  obtain ⟨M₁, h₁⟩ := exists_forall_vacuumMode_add_mem v m N
  obtain ⟨M₂, h₂⟩ := exists_forall_vacuumMode_add_mem (Dᵤ v) m N
  have hl := (coordinateCompletedEnvelopingAut_mem_completedOrderLeftIdeal_iff
    (FormalCoordinate.homothety u).substAlgEquiv).2 <|
    vacuumMode_ncoeff_currentField_sub_sum_mem x v n m
      (le_max_left N (max M₁ M₂)) fun i hi ↦ h₁ i (by omega)
  have hr := Submodule.smul_of_tower_mem _ ((u : K) ^ (m + 1) * (u : K) ^ n) <|
    vacuumMode_ncoeff_currentField_sub_sum_mem x (Dᵤ v) n m
      (le_max_left N (max M₁ M₂)) fun i hi ↦ h₂ i (by omega)
  convert sub_mem hl hr using 1
  simp only [ncoeff_currentField, envelopingAction_apply]
  rw [hD, LinearMap.map_smul (vacuumMode m) ((u : K) ^ n), smul_smul, map_sub, smul_sub,
    sub_sub_sub_comm, eq_comm, sub_eq_self, sub_eq_zero, map_sum, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm ((u : K) ^ (m + 1) * (u : K) ^ n), smul_comm ((u : K) ^ (m + 1) * (u : K) ^ n),
    smul_sub ((u : K) ^ (m + 1) * (u : K) ^ n), smul_comm ((u : K) ^ (m + 1) * (u : K) ^ n)]
  simp only [Units.smul_def, map_zsmul, map_sub, map_mul, hA, hv, smul_mul_smul,
    hu (n - i) (m + i + 1) (m + 1) n (by ring), hu (n + m - i + 1) i (m + 1) n (by ring)]

/-- **The modes under the coordinate change `t ↦ u t`.** The automorphism of `Û` substituting `u t`
for `t` sends the mode `v₍ₘ₎` to `uᵐ⁺¹ (u · v)₍ₘ₎`, where `u · v` is the action of the same
coordinate change on the vacuum module. For a state `v` of conformal weight `d` this is
`uᵐ⁺¹⁻ᵈ v₍ₘ₎`, see
`TauCeti.CurrentAlgebra.vacuumCoordinateAction_homothety_of_mem_vacuumDegreePiece`. -/
@[simp]
theorem coordinateCompletedEnvelopingAut_homothety_vacuumMode (m : ℤ)
    (v : VacuumModule Φ hΦ hΦs a) :
    Aᵤ (vacuumMode m v) = (u : K) ^ (m + 1) • vacuumMode m (Dᵤ v) := by
  induction v using vacuumModule_induction generalizing m with
  | vacuum =>
    rw [vacuumCoordinateAction_vacuum, vacuumMode_vacuum]
    split_ifs with hm <;> simp [hm]
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]
  | smul r v hv => simp only [map_smul, hv, smul_comm r]
  | ncoeff_apply x n v hv =>
    rw [ncoeff_currentField, envelopingAction_apply]
    exact coordinateCompletedEnvelopingAut_homothety_vacuumMode_smul u hv x n m

end Homothety

/-! ### Vector fields -/

section VectorField

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "δ[" h "]" =>
  (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h : Module.End R Û)

variable (Φ hΦ hΦs a) in
/-- The partial sums of the mode recursion
`TauCeti.CurrentAlgebra.vacuumMode_ncoeff_currentField_sub_sum_mem`. -/
private def recursionSum (x : L) (n m : ℤ) (M : ℕ) (v : VacuumModule Φ hΦ hΦs a) : Û :=
  ∑ i ∈ range M, (-1 : ℤ) ^ i • Ring.choose n i •
    (ι[x, n - i] * vacuumMode (m + i) v -
      Int.negOnePow n • (vacuumMode (n + m - i) v * ι[x, (i : ℤ)]))

private theorem exists_forall_vacuumMode_sub_recursionSum_mem (x : L) (n m : ℤ) (N : ℕ)
    (v : VacuumModule Φ hΦ hΦs a) : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      vacuumMode m (((J x)[[n]]) v) - recursionSum Φ hΦ hΦs a x n m M v ∈
        completedOrderLeftIdeal Φ hΦ hΦs a N := by
  obtain ⟨M, hM⟩ := exists_forall_vacuumMode_add_mem v m N
  exact ⟨max N M, fun K hK ↦ vacuumMode_ncoeff_currentField_sub_sum_mem x v n m (by omega)
    fun i hi ↦ hM i (by omega)⟩

/-- **The degree derivation on the modes**: `t d/dt (v₍ₘ₎) = (m + 1) v₍ₘ₎ - (L₀ v)₍ₘ₎`. -/
@[simp]
theorem vectorFieldCompletedEnvelopingDerivation_single_one_vacuumMode (m : ℤ)
    (v : VacuumModule Φ hΦ hΦs a) :
    δ[HahnSeries.single 1 1] (vacuumMode m v) =
      (m + 1) • vacuumMode m v - vacuumMode m (vacuumDegreeOperator Φ hΦ hΦs a v) := by
  induction v using vacuumModule_induction generalizing m with
  | vacuum =>
    rw [vacuumDegreeOperator_vacuum, vacuumMode_vacuum]
    split_ifs with hm <;> simp [hm]
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
  | smul r v hv => simp only [map_smul, hv, smul_sub, smul_comm r]
  | ncoeff_apply x n v hv =>
    have hL : vacuumDegreeOperator Φ hΦ hΦs a (((J x)[[n]]) v) =
        ((J x)[[n]]) (vacuumDegreeOperator Φ hΦ hΦs a v) - n • ((J x)[[n]]) v := by
      have h := LinearMap.congr_fun (lie_vacuumDegreeOperator_ncoeff_currentField (Φ := Φ)
        (hΦ := hΦ) (hΦs := hΦs) (a := a) x n) v
      rw [LinearMap.neg_apply, LinearMap.smul_apply, Int.cast_smul_eq_zsmul] at h
      rw [sub_eq_add_neg, ← h, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, add_sub_cancel]
    -- every summand of the recursion is homogeneous
    have hS (M : ℕ) : δ[HahnSeries.single 1 1] (recursionSum Φ hΦ hΦs a x n m M v) =
        (n + m + 1) • recursionSum Φ hΦ hΦs a x n m M v -
          recursionSum Φ hΦ hΦs a x n m M (vacuumDegreeOperator Φ hΦ hΦs a v) := by
      simp only [recursionSum, map_sum, smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Units.smul_def, map_zsmul, map_sub, derivationLieAlgebra.leibniz, hv,
        vectorFieldCompletedEnvelopingDerivation_single_one_envelopingι_single_tmul,
        sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      module
    refine eq_of_forall_sub_mem_completedOrderLeftIdeal fun N ↦ ?_
    obtain ⟨M₁, h₁⟩ := exists_forall_vacuumMode_sub_recursionSum_mem x n m N v
    obtain ⟨M₂, h₂⟩ := exists_forall_vacuumMode_sub_recursionSum_mem x n m N
      (vacuumDegreeOperator Φ hΦ hΦs a v)
    have k₁ := h₁ _ (le_max_left M₁ M₂)
    have k₃ := vectorFieldCompletedEnvelopingDerivation_mem_completedOrderLeftIdeal Φ hΦ hΦs a
      (HahnSeries.single 1 1) HahnSeries.orderTop_single_le k₁
    convert sub_mem (add_mem k₃ (h₂ _ (le_max_right M₁ M₂))) (zsmul_mem k₁ (n + m + 1)) using 1
    rw [hL, map_sub, map_sub, hS, map_zsmul]
    module

/-- If `d/dt (v₍ₘ₎) = m v₍ₘ₋₁₎` for all `m`, then the derivative of a partial sum of the mode
recursion telescopes, up to its last term. -/
private theorem vectorFieldCompletedEnvelopingDerivation_single_zero_recursionSum
    {v : VacuumModule Φ hΦ hΦs a}
    (hv : ∀ m, δ[HahnSeries.single 0 1] (vacuumMode m v) = m • vacuumMode (m - 1) v)
    (x : L) (n m : ℤ) (M : ℕ) :
    δ[HahnSeries.single 0 1] (recursionSum Φ hΦ hΦs a x n m M v) =
      m • recursionSum Φ hΦ hΦs a x n (m - 1) M v - ((-1 : ℤ) ^ M * (M * Ring.choose n M)) •
        (ι[x, n - M] * vacuumMode (m - 1 + M) v -
          Int.negOnePow n • (vacuumMode (n + m - M) v * ι[x, (M - 1 : ℤ)])) := by
  induction M with
  | zero => simp [recursionSum]
  | succ M ih =>
    have hc : ((M + 1 : ℕ) : ℤ) * Ring.choose n (M + 1) = (n - M) * Ring.choose n M := by
      simpa [mul_comm] using Ring.choose_smul_choose n (Nat.le_succ M)
    rw [recursionSum, sum_range_succ, ← recursionSum, map_add, ih, recursionSum, recursionSum,
      sum_range_succ, hc]
    simp only [Units.smul_def, map_zsmul, map_sub, derivationLieAlgebra.leibniz, hv,
      vectorFieldCompletedEnvelopingDerivation_single_envelopingι_single_tmul,
      smul_mul_assoc, mul_smul_comm]
    push_cast
    -- bring the indices of equal modes and currents to the same form
    rw [show 0 + (n - M) - 1 = n - (M + 1) by ring, show (0 : ℤ) + M - 1 = M - 1 by ring,
      show m + M - 1 = m - 1 + M by ring, show m - 1 + (M + 1 : ℤ) = m + M by ring,
      show n + m - M - 1 = n + (m - 1) - M by ring, show n + m - (M + 1) = n + (m - 1) - M by ring,
      add_sub_cancel_right (M : ℤ) 1]
    module

/-- **The derivation `d/dt` on the modes**: `d/dt (v₍ₘ₎) = m v₍ₘ₋₁₎`. By
`TauCeti.CurrentAlgebra.vacuumMode_vacuumTranslation` this is the mode `-(T v)₍ₘ₎`. -/
@[simp]
theorem vectorFieldCompletedEnvelopingDerivation_one_vacuumMode (m : ℤ)
    (v : VacuumModule Φ hΦ hΦs a) :
    δ[1] (vacuumMode m v) = m • vacuumMode (m - 1) v := by
  rw [← HahnSeries.single_zero_one]
  induction v using vacuumModule_induction generalizing m with
  | vacuum =>
    rw [vacuumMode_vacuum, vacuumMode_vacuum]
    split_ifs with h₁ h₂ h₂
    · omega
    · simp
    · simp [show m = 0 by omega]
    · simp
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]
  | smul r v hv => simp only [map_smul, hv, smul_comm r]
  | ncoeff_apply x n v hv =>
    refine eq_of_forall_sub_mem_completedOrderLeftIdeal fun N ↦ ?_
    -- by continuity `d/dt` maps some `I_K` into `I_N`
    obtain ⟨K, -, hK⟩ := (((hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a).tendsto_iff
      (hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a)).1
        ((continuous_vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
          (HahnSeries.single 0 1)).tendsto' 0 0 (map_zero _))) N trivial
    obtain ⟨M₁, h₁⟩ := exists_forall_vacuumMode_sub_recursionSum_mem x n m K v
    obtain ⟨M₂, h₂⟩ := exists_forall_vacuumMode_sub_recursionSum_mem x n (m - 1) N v
    obtain ⟨M₃, h₃⟩ := exists_forall_vacuumMode_add_mem v (m - 1) N
    set M := M₁ + M₂ + M₃ + N + 1
    have hx : ι[x, (M - 1 : ℤ)] ∈ completedOrderLeftIdeal Φ hΦ hΦs a N :=
      toCompletedEnveloping_mem_completedOrderLeftIdeal_iff.2 <|
        envelopingι_mem_orderLeftIdeal (single_tmul_mem_orderSubmodule R L (by omega) 1 x)
    have hlast := sub_mem (Ideal.mul_mem_left _ ι[x, n - M] (h₃ M (by omega)))
      (zsmul_mem (Ideal.mul_mem_left _ (vacuumMode (n + m - M) v) hx) (Int.negOnePow n : ℤ))
    convert sub_mem (add_mem (hK _ (h₁ M (by omega))) (zsmul_mem (h₂ M (by omega)) (-m)))
      (zsmul_mem hlast ((-1 : ℤ) ^ M * (M * Ring.choose n M))) using 1
    rw [map_sub, vectorFieldCompletedEnvelopingDerivation_single_zero_recursionSum hv,
      Units.smul_def]
    module

end VectorField

/-! ### Creation -/

/-- The annihilator of the vacuum in `Û` is the kernel of the projection `Û → U / I₀`. -/
@[simp]
theorem limSmul_vacuum_eq_zero_iff {x : CompletedEnveloping Φ hΦ hΦs a} :
    ModuleTower.limSmul (smoothModules_natCast_vacuumModule Φ hΦ hΦs a) x (vacuum Φ hΦ hΦs a) = 0 ↔
      x ∈ completedOrderLeftIdeal Φ hΦ hΦs a 0 := by
  obtain ⟨u, hu⟩ := ModuleTower.quotientsπ_surjective _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)
    0 ((Q).limπ 0 x)
  rw [ModuleTower.limSmul_eq_smul _ _
      (fun _ hv ↦ smul_vacuum_eq_zero_of_mem_orderLeftIdeal (Nat.cast_nonneg 0) hv) hu,
    smul_vacuum_eq_zero_iff, mem_completedOrderLeftIdeal, ← hu, ModuleTower.quotientsπ_eq_zero_iff,
    Nat.cast_zero]

/-- The creation property, for the nonnegative modes and the mode of index `-1` at the same time. -/
private theorem limSmul_vacuumMode_vacuum_aux (v : VacuumModule Φ hΦ hΦs a) :
    (∀ n : ℤ, 0 ≤ n → ModuleTower.limSmul (smoothModules_natCast_vacuumModule Φ hΦ hΦs a)
      (vacuumMode n v) (vacuum Φ hΦ hΦs a) = 0) ∧
    ModuleTower.limSmul (smoothModules_natCast_vacuumModule Φ hΦ hΦs a)
      (vacuumMode (-1) v) (vacuum Φ hΦ hΦs a) = v := by
  simp only [limSmul_vacuumMode]
  induction v using vacuumModule_induction with
  | vacuum =>
    simp only [vacuumStateField_vacuum, ncoeff_idField]
    exact ⟨fun n hn ↦ by rw [ite_eq_right (by omega), LinearMap.zero_apply], by simp⟩
  | ncoeff_apply x n v hv =>
    simp only [vacuumStateField_ncoeff_currentField_apply]
    have hx (k : ℤ) (hk : 0 ≤ k) := ncoeff_currentField_vacuum_eq_zero (Φ := Φ) (hΦ := hΦ)
      (hΦs := hΦs) (a := a) x hk
    exact ⟨fun k hk ↦ ncoeff_nthProduct_apply_of_nonneg hx hv.1 n hk, by
      rw [ncoeff_neg_one_nthProduct_apply hx hv.1, hv.2]⟩
  | add v w hv hw =>
    simp only [map_add, Pi.add_apply, LinearMap.add_apply]
    exact ⟨fun k hk ↦ by rw [hv.1 k hk, hw.1 k hk, add_zero], by rw [hv.2, hw.2]⟩
  | smul r v hv =>
    simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]
    exact ⟨fun k hk ↦ by rw [hv.1 k hk, smul_zero], by rw [hv.2]⟩

/-- The nonnegative modes of every state kill the vacuum. -/
theorem limSmul_vacuumMode_vacuum_of_nonneg {n : ℤ} (hn : 0 ≤ n) (v : VacuumModule Φ hΦ hΦs a) :
    ModuleTower.limSmul (smoothModules_natCast_vacuumModule Φ hΦ hΦs a) (vacuumMode n v)
      (vacuum Φ hΦ hΦs a) = 0 :=
  (limSmul_vacuumMode_vacuum_aux v).1 n hn

/-- **The state-field correspondence in `Û`.** The mode `v₍₋₁₎` creates `v` from the vacuum. -/
@[simp]
theorem limSmul_vacuumMode_neg_one_vacuum (v : VacuumModule Φ hΦ hΦs a) :
    ModuleTower.limSmul (smoothModules_natCast_vacuumModule Φ hΦ hΦs a) (vacuumMode (-1) v)
      (vacuum Φ hΦ hΦs a) = v :=
  (limSmul_vacuumMode_vacuum_aux v).2

/-- A state is determined by its mode of index `-1`, so `v ↦ v₍₋₁₎` embeds the vacuum module into
the completed enveloping algebra. -/
theorem vacuumMode_neg_one_injective :
    Function.Injective (vacuumMode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) (-1)) :=
  fun v w h ↦ by rw [← limSmul_vacuumMode_neg_one_vacuum v, h, limSmul_vacuumMode_neg_one_vacuum]

/-! ### Central modes -/

/-- **Invariant states have central modes.** If all currents `xₙ` with `n ≥ 0` kill the state `v`,
then every mode `v₍ₙ₎` is in the center of the completed enveloping algebra. -/
theorem vacuumMode_mem_center {v : VacuumModule Φ hΦ hΦs a}
    (hv : ∀ (x : L) (n : ℤ), 0 ≤ n → ((J x)[[n]]) v = 0) (n : ℤ) :
    vacuumMode n v ∈ Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a) :=
  mem_center_iff_forall_commute_single.2 fun m x ↦ sub_eq_zero.1 <| by
    rw [toCompletedEnveloping_mul_vacuumMode_sub_mul x (N := 0)
      (fun j _ ↦ hv x j (Int.natCast_nonneg j)), range_zero, sum_empty]

/-- **Central modes and invariant states.** For a state `v` of the vacuum module the following are
equivalent: `v` is killed by all currents `xₙ` with `n ≥ 0`; every mode `v₍ₙ₎` is central in `Û`;
the mode `v₍₋₁₎` is central; `v` is the value `z|0⟩` of a central element `z ∈ Û`. -/
theorem tfae_vacuumMode_mem_center (v : VacuumModule Φ hΦ hΦs a) :
    List.TFAE [∀ (x : L) (n : ℤ), 0 ≤ n → ((J x)[[n]]) v = 0,
      ∀ n : ℤ, vacuumMode n v ∈ Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a),
      vacuumMode (-1) v ∈ Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a),
      ∃ z : Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a),
        centerToModuleEnd (smoothModules_natCast_vacuumModule Φ hΦ hΦs a) z
          (vacuum Φ hΦ hΦs a) = v] := by
  tfae_have 1 → 2 := vacuumMode_mem_center
  tfae_have 2 → 3 := fun h ↦ h (-1)
  tfae_have 3 → 4 := fun h ↦ ⟨⟨_, h⟩, by
    rw [centerToModuleEnd_apply, limSmul_vacuumMode_neg_one_vacuum]⟩
  tfae_have 4 → 1 := by
    rintro ⟨z, rfl⟩ x n hn
    rw [ncoeff_currentField, envelopingAction_apply, ← map_smul,
      envelopingι_smul_vacuum (single_tmul_mem_orderSubmodule R L hn 1 x), map_zero]
  tfae_finish

section VertexAlgebra

variable [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

/-- **The center of the affine vertex algebra is detected by modes.** A state is in the center of
the affine vertex algebra exactly when all its modes are central in the completed enveloping
algebra. -/
theorem mem_center_vacuumFormalVertexAxioms_iff_forall_vacuumMode_mem_center
    {v : VacuumModule Φ hΦ hΦs a} :
    v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center ↔
      ∀ n : ℤ, vacuumMode n v ∈ Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a) :=
  (mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero ..).trans
    ((tfae_vacuumMode_mem_center v).out 1 2)

/-- **The center of the affine vertex algebra is the image of the center of `Û`.** The central
states are exactly the vectors `z|0⟩` for `z` in the center of the completed enveloping algebra. -/
theorem mem_center_vacuumFormalVertexAxioms_iff_exists_centerToModuleEnd_vacuum_eq
    {v : VacuumModule Φ hΦ hΦs a} :
    v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center ↔
      ∃ z : Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a),
        centerToModuleEnd (smoothModules_natCast_vacuumModule Φ hΦ hΦs a) z
          (vacuum Φ hΦ hΦs a) = v :=
  (mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero ..).trans
    ((tfae_vacuumMode_mem_center v).out 1 4)

end VertexAlgebra

end TauCeti.CurrentAlgebra
