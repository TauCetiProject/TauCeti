/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Lie.Current.Vacuum.Mode.Basic
public import TauCeti.RingTheory.Derivation.ModeAlgebra.Basic

/-!
# Modes of central states in the completed enveloping algebra

Let `V` be the vacuum module of an invariant symmetric form on a Lie algebra `L` at the central
value `a`, with its structure of an affine vertex algebra, and let `Û` be the completed enveloping
algebra. The center `𝔷` of the vertex algebra is a commutative differential algebra, for the product
`z w = z₍₋₁₎ w` and the translation `T`. The modes `z₍ₙ₎` of the central states are elements of the
center `Z` of `Û`. This file shows that they form a mode family of `𝔷` with values in `Z`, in the
sense of `Derivation.ModeFamily` (`TauCeti.CurrentAlgebra.centerModeFamily`):

* `|0⟩₍ₙ₎ = δ_{n, -1}` and `(T z)₍ₙ₎ = -n z₍ₙ₋₁₎`;
* `z₍ₙ₎ → 0` as `n → ∞`;
* `(z w)₍ₙ₎ = ∑ⱼ z₍ⱼ₎ w₍ₙ₋₁₋ⱼ₎`, a convergent sum over all integers `j`.

Equivalently, there is a continuous homomorphism from the completed mode algebra of `𝔷` to `Z`
(`TauCeti.CurrentAlgebra.centerModeHom`). This holds for every invariant symmetric form and every
central value, if the vacuum module is additively torsion-free. For a criterion for it to be an
isomorphism see `TauCeti.Algebra.Lie.Current.JetSymbol.CentralMode`.

The last relation holds more generally for the product `z₍₋₁₎ v` of a central state `z` and any
state `v` (`TauCeti.CurrentAlgebra.hasSum_vacuumMode_center_smul`). On a smooth module the modes of
`z` commute with those of `v` (`TauCeti.CurrentAlgebra.isLocalOfOrder_vacuumStateField_center`), so
that the normally ordered product of the two fields is their naive product, and it is the field of
`z₍₋₁₎ v` (`TauCeti.CurrentAlgebra.vacuumStateField_center_smul`).

## Main definitions

* `TauCeti.CurrentAlgebra.centerModeFamily`: the modes of the central states, as a mode family with
  values in the center of `Û`.
* `TauCeti.CurrentAlgebra.centerModeHom`: the homomorphism from the completed mode algebra of the
  center of the vertex algebra to the center of `Û`.

## Main results

* `TauCeti.CurrentAlgebra.isLocalOfOrder_vacuumStateField_center`: on a smooth module the modes of a
  central state commute with those of every state.
* `TauCeti.CurrentAlgebra.vacuumStateField_center_smul`: the field of `z₍₋₁₎ v` on a smooth module
  is the normally ordered product of the fields of `z` and `v`.
* `TauCeti.CurrentAlgebra.hasSum_vacuumMode_center_smul`: the modes of `z₍₋₁₎ v`.
* `TauCeti.CurrentAlgebra.vacuumMode_smul_of_centralCharacterModules`: the modes of the central
  states on the modules with a central character.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.2 for the completed enveloping algebra of a vertex algebra and its relations, and §4.3.2 for
  the case of the center at the critical level.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., Mathematical Surveys and
  Monographs 88 (2004), Chapter 4.
-/

public section

noncomputable section

open scoped VertexOperator Topology
open Filter VertexOperator TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe w

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

local notation "UK" => CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)
local notation "𝔷" => FormalVertexAxioms.center (vacuumFormalVertexAxioms Φ hΦ hΦs a)

/-! ### Fields on smooth modules -/

section Field

variable {M : Type*} [AddCommGroup M] [Module R M]
  {σ : currentAlgebra R L →ₗ[R] Module.End R M}
  (hσ : IsSmooth σ)
  (hσc : ∀ u v, σ u * σ v - σ v * σ u =
    σ ⁅u, v⁆ + algebraMap R (Module.End R M) (a * residuePairing R L Φ u v))

local notation "Y" => vacuumStateField hΦ hΦs hσ hσc

/-- On a smooth module the modes of the currents commute with the modes of a central state. -/
theorem isLocalOfOrder_currentField_vacuumStateField_center (x : L) (z : 𝔷) :
    (currentField σ hσ x).IsLocalOfOrder (Y z) 0 := by
  refine isLocalOfOrder_zero_iff.2 fun m n ↦ commute_iff_lie_eq.2 ?_
  rw [lie_ncoeff_currentField_vacuumStateField hΦ hΦs hσ hσc x (N := 0) fun j _ ↦
    (mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero ..).1
      z.property x j (Int.natCast_nonneg j), Finset.range_zero, Finset.sum_empty]

/-- **The field of a central state commutes with all fields.** On a smooth module the modes of a
central state commute with the modes of every state. -/
theorem isLocalOfOrder_vacuumStateField_center (z : 𝔷) (v : VacuumModule Φ hΦ hΦs a) :
    (Y z).IsLocalOfOrder (Y v) 0 :=
  isLocalOfOrder_zero_iff.2 fun m n ↦ comp_ncoeff_vacuumStateField hΦ hΦs hσ hσc hσ hσc
    (fun x k ↦ (isLocalOfOrder_zero_iff.1
      (isLocalOfOrder_currentField_vacuumStateField_center hσ hσc x z) k m).symm) v n

/-- **The field of `z₍₋₁₎ v` for a central state `z`.** On a smooth module it is the normally
ordered product of the fields of `z` and `v`. -/
theorem vacuumStateField_center_smul (z : 𝔷) (v : VacuumModule Φ hΦ hΦs a) :
    Y (z • v) = normalOrder (Y z) (Y v) := by
  induction v using vacuumModule_induction with
  | vacuum =>
    rw [center_vacuumFormalVertexAxioms_smul_vacuum, vacuumStateField_vacuum, normalOrder_idField]
  | ncoeff_apply x n v hv =>
    have hJ := (isLocalOfOrder_currentField_vacuumStateField_center hσ hσc x
      z).nthProduct_nthProduct_sub (Y v) n (-1)
    rw [Finset.range_zero, Finset.sum_empty, sub_eq_zero, nthProduct_neg_one, normalOrderₗ_apply,
      normalOrderₗ_apply] at hJ
    rw [vacuumStateField_ncoeff_currentField_apply, ← hJ, ← hv,
      ← vacuumStateField_ncoeff_currentField_apply, ncoeff_currentField, envelopingAction_apply,
      envelopingAction_apply, ← FormalVertexAxioms.centerToEnd_apply_eq_smul, centerToEnd_smul,
      FormalVertexAxioms.centerToEnd_apply_eq_smul]
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, normalOrder_add_right]
  | smul r v hv => rw [smul_comm, map_smul, hv, map_smul, normalOrder_smul_right]

end Field

/-! ### The modes of a product -/

/-- **The modes of `z₍₋₁₎ v` for a central state `z`** are the sums of the convergent series
`(z₍₋₁₎ v)₍ₙ₎ = ∑ⱼ z₍ⱼ₎ v₍ₙ₋₁₋ⱼ₎` in the completed enveloping algebra. -/
theorem hasSum_vacuumMode_center_smul (n : ℤ) (z : 𝔷) (v : VacuumModule Φ hΦ hΦs a) :
    HasSum (fun j ↦ vacuumMode j (z : VacuumModule Φ hΦ hΦs a) * vacuumMode (n - 1 - j) v)
      (vacuumMode n (z • v)) := by
  refine ((hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a).nhds_of_zero
    _).tendsto_right_iff.2 fun N _ ↦ ?_
  let Q := orderQuotientTower Φ hΦ hΦs a
  let _ : Module R (Q.obj (.op N)) := Module.restrictScalars R UK _
  have : IsScalarTower R UK (Q.obj (.op N)) := .restrictScalars R UK _
  have hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n) (Q.obj (.op N)) :=
    ModuleTower.smoothModules_quotients_obj
      (exists_forall_mul_mem_orderLeftIdeal_natCast Φ hΦ hΦs a) N
  -- On the class `m` of `1` in `U / I_N` the modes act by the fields, which commute.
  let F := vacuumStateField hΦ hΦs
    (isSmooth_envelopingAction_of_smoothModules_natCast Φ hΦ hΦs a hM)
    (envelopingAction_mul_sub_mul Φ hΦ hΦs a)
  have hF (k : ℤ) (v : VacuumModule Φ hΦ hΦs a) (m : Q.obj (.op N)) :
      ModuleTower.limSmul hM (vacuumMode k v) m = ((F v)[[k]]) m := limSmul_vacuumMode hM k v m
  have hcomm : (F z).IsLocalOfOrder (F v) 0 := isLocalOfOrder_vacuumStateField_center _ _ z v
  have hfin := hcomm.finite_support_ncoeff_apply_ncoeff_apply n (Q.limπ N 1)
  have hmode (k : ℤ) (v : VacuumModule Φ hΦ hΦs a) :
      Q.limπ N (vacuumMode k v) = ((F v)[[k]]) (Q.limπ N 1) := by
    rw [← hF, ← limπ_mul, mul_one]
  filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs
  simp only [SetLike.mem_coe, mem_completedOrderLeftIdeal]
  rw [map_sub, sub_eq_zero, map_sum,
    hmode, vacuumStateField_center_smul, ncoeff_normalOrder, hcomm.normalOrderCoeff_apply_eq_finsum,
    finsum_eq_sum_of_support_subset _ (hfin.toFinset_subset.1 hs)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [limπ_mul, hF, hmode]

/-! ### The mode family of the center -/

/-- The mode `z₍ₙ₎` of a central state, as an element of the center. -/
private def centerMode (n : ℤ) : 𝔷 →ₗ[R] Z :=
  (vacuumMode n ∘ₗ Submodule.subtype _).codRestrict (Subalgebra.toSubmodule Z) fun z ↦
    mem_center_vacuumFormalVertexAxioms_iff_forall_vacuumMode_mem_center.1 z.property n

private theorem coe_centerMode (n : ℤ) (z : 𝔷) :
    (centerMode n z : Û) = vacuumMode n (z : VacuumModule Φ hΦ hΦs a) :=
  (rfl)

variable (Φ hΦ hΦs a) in
/-- **The modes of the central states**: the modes `z₍ₙ₎` of the states `z` in the center of the
affine vertex algebra, as a mode family of this commutative differential algebra with values in the
center of the completed enveloping algebra. -/
def centerModeFamily :
    Derivation.ModeFamily (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation Z where
  mode := centerMode
  mode_one n := Subtype.ext <| by
    rw [coe_centerMode, FormalVertexAxioms.coe_center_one, vacuumFormalVertexAxioms_vacuum,
      vacuumMode_vacuum]
    split_ifs <;> simp
  mode_deriv n z := Subtype.ext <| by
    rw [coe_centerMode, FormalVertexAxioms.coe_centerDerivation_apply,
      vacuumFormalVertexAxioms_translation, vacuumMode_vacuumTranslation, neg_smul,
      ← coe_centerMode]
    -- The additive structure of the commutative ring `Z` is by definition that of `Û`, but not
    -- reducibly the one it has as a subalgebra, for which the coercion lemmas are stated.
    rfl
  tendsto_mode_atTop z := tendsto_subtype_rng.2 <| by
    simpa only [coe_centerMode, ZeroMemClass.coe_zero] using tendsto_vacuumMode_atTop _
  hasSum_mode_mul n z w := (Topology.IsInducing.subtypeVal.hasSum_iff (g := (Z).val) _ _).1 <| by
    simpa [Function.comp_def, coe_centerMode] using
      hasSum_vacuumMode_center_smul n z (w : VacuumModule Φ hΦ hΦs a)

@[simp]
theorem coe_centerModeFamily_mode (n : ℤ) (z : 𝔷) :
    ((centerModeFamily Φ hΦ hΦs a).mode n z : Û) =
      vacuumMode n (z : VacuumModule Φ hΦ hΦs a) :=
  coe_centerMode n z

/-- **The modes of central states on the modules with a central character.** If the center of `Û`
acts on `M` through the character `χ`, then the mode `z₍ₙ₎` of a central state `z` acts by the
scalar `χ(z₍ₙ₎)`. -/
theorem vacuumMode_smul_of_centralCharacterModules {χ : Z →ₐ[R] R} {M : ModuleCat.{w} Û}
    (hM : centralCharacterModules χ M) (n : ℤ) (z : 𝔷) (x : M) :
    vacuumMode n (z : VacuumModule Φ hΦ hΦs a) • x =
      algebraMap R Û (χ ((centerModeFamily Φ hΦ hΦs a).mode n z)) • x := by
  rw [← (centralCharacterModules_iff χ M).1 hM, coe_centerModeFamily_mode]

/-- A central state is determined by its mode of index `-1`. -/
theorem centerModeFamily_mode_neg_one_injective :
    Function.Injective ((centerModeFamily Φ hΦ hΦs a).mode (-1)) :=
  fun _ _ h ↦ Subtype.ext (vacuumMode_neg_one_injective (congrArg Subtype.val h))

variable (Φ hΦ hΦs a) in
/-- **The map from the completed mode algebra of the center** of the affine vertex algebra to the
center of `Û`. -/
def centerModeHom :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation.ModeAlgebra →A[R] Z :=
  Derivation.ModeAlgebra.lift (centerModeFamily Φ hΦ hΦs a)

/-- The universal modes of a central state go to its modes in `Û`. -/
@[simp]
theorem centerModeHom_mode (n : ℤ) (z : 𝔷) :
    centerModeHom Φ hΦ hΦs a ((Derivation.ModeAlgebra.modes _).mode n z) =
      (centerModeFamily Φ hΦ hΦs a).mode n z :=
  Derivation.ModeAlgebra.lift_mode _ n z

end TauCeti.CurrentAlgebra
