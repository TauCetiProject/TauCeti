/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Mode.Lift
public import TauCeti.Algebra.Lie.Current.Vacuum.VertexAlgebra
import TauCeti.Algebra.Lie.Current.ResidueProduct
import TauCeti.Algebra.Vertex.Borcherds.Field
import TauCeti.Algebra.Vertex.Dong

/-!
# Fields of vacuum states on smooth modules

Let `V` be the vacuum module of an invariant symmetric form `Φ` on a Lie algebra `L` at the central
value `a`, and let `M` be a module with a smooth action `σ` of the formal currents satisfying the
commutator relations of the residue central extension of `Φ` with central value `a`. The current
fields `J^x(z)` on `M` are mutually local (`TauCeti.CurrentAlgebra.isLocalOfOrder_currentField`).
This file attaches to every state `v ∈ V` a field `Y_M(v, z)` on `M`
(`TauCeti.CurrentAlgebra.vacuumStateField`), in such a way that

`Y_M(|0⟩, z) = id` and `Y_M(xₙ v, z) = J^x(z)₍ₙ₎ Y_M(v, z)` for all `x : L` and `n : ℤ`,

where the right side is the product of fields `VertexOperator.nthProduct`. Here `Y_M(v, z)` is an
iterated product of current fields, for example `Y_M(x₋₁|0⟩, z) = J^x(z)` and
`Y_M(x₋₁y₋₁|0⟩, z) = :J^x(z) J^y(z):`. That it only depends on the vector `v`, and not on the way
`v` is written in terms of currents, follows from the commutator formula for the operators
`B ↦ J^x(z)₍ₙ₎ B` on the space of all fields on `M`, which satisfy the relations of the modes `xₙ`
(`TauCeti.CurrentAlgebra.nthProduct_currentField_mul_sub_mul`).

For `M = V` these are the vertex operators of the affine vertex algebra
(`TauCeti.CurrentAlgebra.vacuumStateField_envelopingAction`). This comparison assumes that `V` is
additively torsion-free (`HasUniqueDiv`), as the vertex algebra structure on `V` does. The
construction of the fields does not: it works over every commutative ring.

## Main definitions

* `TauCeti.CurrentAlgebra.vacuumStateField`: the field on a smooth module of a vacuum state.

## Main results

* `TauCeti.CurrentAlgebra.vacuumStateField_vacuum`,
  `TauCeti.CurrentAlgebra.vacuumStateField_ncoeff_currentField_apply`: the two defining properties.
* `TauCeti.CurrentAlgebra.eq_vacuumStateField`: they characterize the fields.
* `TauCeti.CurrentAlgebra.exists_isLocalOfOrder_vacuumStateField`: the fields are mutually local.
* `TauCeti.CurrentAlgebra.lie_ncoeff_currentField_vacuumStateField`: the commutator formula with the
  modes of the currents.
* `TauCeti.CurrentAlgebra.comp_ncoeff_vacuumStateField`,
  `TauCeti.CurrentAlgebra.map_ncoeff_vacuumStateField_apply`: naturality in the module.
* `TauCeti.CurrentAlgebra.vacuumStateField_vacuumTranslation`: translation covariance.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.4 and §5.1, for the
  fields of the affine vertex algebra and its smooth modules.
* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, J. Pure Appl.
  Algebra 109 (1996), 143–195, for the products of mutually local fields on a module.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries VertexOperator
open Finset VertexOperator TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L M M' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {Φ : LinearMap.BilinForm R L} {a : R}
  {σ : currentAlgebra R L →ₗ[R] Module.End R M} {σ' : currentAlgebra R L →ₗ[R] Module.End R M'}

section Products

variable (hσ : IsSmooth σ)
  (hσc : ∀ u v, σ u * σ v - σ v * σ u =
    σ ⁅u, v⁆ + algebraMap R (Module.End R M) (a * residuePairing R L Φ u v))
include hσc

/-- The operators `B ↦ J^x(z)₍ₙ₎ B` on the space of all fields on a smooth module satisfy the
commutator relations of the affine modes `xₙ`. -/
theorem nthProduct_currentField_mul_sub_mul (x y : L) (m n : ℤ) :
    (nthProduct m (currentField σ hσ x) * nthProduct n (currentField σ hσ y) -
        nthProduct n (currentField σ hσ y) * nthProduct m (currentField σ hσ x) :
          Module.End R (VertexOperator R M)) =
      nthProduct (m + n) (currentField σ hσ ⁅x, y⁆) +
        algebraMap R _ (if m + n = 0 then a * n * Φ x y else 0) := by
  have h₁ : nonnegResidueProduct 1 (currentField σ hσ x) (currentField σ hσ y) =
      (-(a * Φ x y)) • idField := ext_ncoeff fun k ↦ by
    rw [ncoeff_nonnegResidueProduct_currentField_one Φ a hσ hσc, map_smul, Pi.smul_apply,
      ncoeff_idField]
    split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]
  refine LinearMap.ext fun B ↦ ?_
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    (isLocalOfOrder_currentField Φ a hσ hσc x y).nthProduct_nthProduct_sub, sum_range_succ,
    sum_range_one, nthProduct_natCast, nthProduct_natCast,
    nonnegResidueProduct_currentField_zero Φ a hσ hσc, h₁, map_smul, LinearMap.smul_apply,
    nthProduct_idField_left, LinearMap.add_apply, Module.algebraMap_end_apply]
  by_cases hmn : m + n = 0
  · have hm : (m : R) = -n := by rw [show m = -n by omega, Int.cast_neg]
    simp only [Nat.cast_zero, Nat.cast_one, Ring.choose_zero_right, Ring.choose_one_right,
      sub_zero, hmn, zero_sub, ite_true, ← Int.cast_smul_eq_zsmul R, hm]
    module
  · have h' : m + n - 1 ≠ -1 := by omega
    simp [hmn, h']

end Products

variable (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hσ : IsSmooth σ)
  (hσc : ∀ u v, σ u * σ v - σ v * σ u =
    σ ⁅u, v⁆ + algebraMap R (Module.End R M) (a * residuePairing R L Φ u v))
  (hσ' : IsSmooth σ')
  (hσc' : ∀ u v, σ' u * σ' v - σ' v * σ' u =
    σ' ⁅u, v⁆ + algebraMap R (Module.End R M') (a * residuePairing R L Φ u v))

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-- **The field of a vacuum state on a smooth module.** For a smooth action `σ` on `M` with the
commutator relations of the affine modes, this is the linear map `v ↦ Y_M(v, z)` from the vacuum
module to the fields on `M` with `Y_M(|0⟩, z) = id` and `Y_M(xₙ v, z) = J^x(z)₍ₙ₎ Y_M(v, z)`. -/
def vacuumStateField : VacuumModule Φ hΦ hΦs a →ₗ[R] VertexOperator R M :=
  vacuumModeLift (ρ := fun n ↦ nthProduct n ∘ₗ currentField σ hσ)
    (nthProduct_currentField_mul_sub_mul hσ hσc) hΦ hΦs (w := idField) fun x _ hn ↦
      (isLocalOfOrder_idField (currentField σ hσ x)).symm.nthProduct_eq_zero (by simpa using hn)

local notation "Y" => vacuumStateField hΦ hΦs hσ hσc

/-- The field of the vacuum is the identity field. -/
@[simp]
theorem vacuumStateField_vacuum : Y (vacuum Φ hΦ hΦs a) = idField :=
  vacuumModeLift_vacuum ..

-- Not a simp lemma: the simp normal form of a mode `J^x[[n]]` is the action of its current
-- (`ncoeff_currentField`).
/-- The field of `xₙ v` is the product `J^x(z)₍ₙ₎ Y_M(v, z)`. -/
theorem vacuumStateField_ncoeff_currentField_apply (x : L) (n : ℤ)
    (v : VacuumModule Φ hΦ hΦs a) :
    Y (((J x)[[n]]) v) = nthProduct n (currentField σ hσ x) (Y v) :=
  vacuumModeLift_ncoeff_currentField_apply ..

/-- The field of the generating state `x₋₁|0⟩` is the current field `J^x(z)`. -/
theorem vacuumStateField_ncoeff_currentField_vacuum (x : L) :
    Y (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) = currentField σ hσ x := by
  rw [vacuumStateField_ncoeff_currentField_apply, vacuumStateField_vacuum, nthProduct_neg_one,
    normalOrderₗ_apply, normalOrder_idField]

/-- **Uniqueness.** The fields of the vacuum states are determined by `Y_M(|0⟩, z) = id` and
`Y_M(xₙ v, z) = J^x(z)₍ₙ₎ Y_M(v, z)`. -/
theorem eq_vacuumStateField {F : VacuumModule Φ hΦ hΦs a →ₗ[R] VertexOperator R M}
    (h₀ : F (vacuum Φ hΦ hΦs a) = idField)
    (hF : ∀ (x : L) (n : ℤ) (v : VacuumModule Φ hΦ hΦs a),
      F (((J x)[[n]]) v) = nthProduct n (currentField σ hσ x) (F v)) : F = Y :=
  eq_vacuumModeLift _ hΦ hΦs _ h₀ hF

/-- If every current field is local with `B`, then for every state `v` the field `Y_M(v)` is local
with every current field and with `B`. -/
private theorem exists_isLocalOfOrder_vacuumStateField_aux {B : VertexOperator R M}
    (hB : ∀ x : L, ∃ N, (currentField σ hσ x).IsLocalOfOrder B N) (v : VacuumModule Φ hΦ hΦs a) :
    (∀ x : L, ∃ N, (currentField σ hσ x).IsLocalOfOrder (Y v) N) ∧
      ∃ N, (Y v).IsLocalOfOrder B N := by
  induction v using vacuumModule_induction with
  | vacuum =>
    rw [vacuumStateField_vacuum]
    exact ⟨fun x ↦ ⟨0, (isLocalOfOrder_idField _).symm⟩, 0, isLocalOfOrder_idField B⟩
  | ncoeff_apply x n v hv =>
    obtain ⟨hv, N, hN⟩ := hv
    obtain ⟨N₁, h₁⟩ := hv x
    obtain ⟨N₂, h₂⟩ := hB x
    rw [vacuumStateField_ncoeff_currentField_apply]
    refine ⟨fun y ↦ ?_, _, h₁.nthProduct_left h₂ hN n⟩
    obtain ⟨N₃, h₃⟩ := hv y
    exact ⟨_, h₁.nthProduct_right (isLocalOfOrder_currentField Φ a hσ hσc y x) h₃ n⟩
  | add v w hv hw =>
    obtain ⟨hv, N, hN⟩ := hv
    obtain ⟨hw, N', hN'⟩ := hw
    rw [map_add]
    refine ⟨fun x ↦ ?_, max N N', (hN.mono (le_max_left N N')).add_left
      (hN'.mono (le_max_right N N'))⟩
    obtain ⟨K, hK⟩ := hv x
    obtain ⟨K', hK'⟩ := hw x
    exact ⟨max K K', (hK.mono (le_max_left K K')).add_right (hK'.mono (le_max_right K K'))⟩
  | smul r v hv =>
    rw [map_smul]
    exact ⟨fun x ↦ (hv.1 x).imp fun _ h ↦ h.smul_right r, hv.2.imp fun _ h ↦ h.smul_left r⟩

/-- **Locality.** The fields on a smooth module of any two vacuum states are mutually local. -/
theorem exists_isLocalOfOrder_vacuumStateField (v w : VacuumModule Φ hΦ hΦs a) :
    ∃ N, (Y v).IsLocalOfOrder (Y w) N :=
  -- The first part of the auxiliary statement does not involve `B`, which is taken to be `J^0`.
  (exists_isLocalOfOrder_vacuumStateField_aux hΦ hΦs hσ hσc
    (exists_isLocalOfOrder_vacuumStateField_aux hΦ hΦs hσ hσc
      (fun x ↦ ⟨2, isLocalOfOrder_currentField Φ a hσ hσc x 0⟩) w).1 v).2

/-- **The commutator formula.** If `xⱼ v = 0` for all `j ≥ N`, then
`[xₘ, Y_M(v)₍ₙ₎] = ∑ j < N, (m choose j) Y_M(xⱼ v)₍ₘ₊ₙ₋ⱼ₎` on a smooth module `M`. -/
theorem lie_ncoeff_currentField_vacuumStateField (x : L) {v : VacuumModule Φ hΦ hΦs a} {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → ((J x)[[(j : ℤ)]]) v = 0) (m n : ℤ) :
    ⁅(currentField σ hσ x)[[m]], (Y v)[[n]]⁆ =
      ∑ j ∈ range N, Ring.choose m j • (Y (((J x)[[(j : ℤ)]]) v))[[m + n - j]] := by
  obtain ⟨K, hK⟩ := exists_isLocalOfOrder_vacuumStateField hΦ hΦs hσ hσc
    (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) v
  rw [vacuumStateField_ncoeff_currentField_vacuum] at hK
  rw [(hK.mono (Nat.le_add_right K N)).lie_ncoeff_eq_sum_nthProduct]
  simp only [← vacuumStateField_ncoeff_currentField_apply hΦ hΦs hσ hσc]
  refine (sum_subset (range_mono (Nat.le_add_left N K)) fun j _ hj ↦ ?_).symm
  rw [hN j (by simpa using hj), map_zero, map_zero, Pi.zero_apply, smul_zero]

/-- **Naturality.** A linear map between smooth modules which intertwines the current modes
intertwines the modes of the fields of all vacuum states. -/
theorem comp_ncoeff_vacuumStateField {f : M →ₗ[R] M'}
    (hf : ∀ (x : L) (n : ℤ),
      f ∘ₗ (currentField σ hσ x)[[n]] = (currentField σ' hσ' x)[[n]] ∘ₗ f)
    (v : VacuumModule Φ hΦ hΦs a) (n : ℤ) :
    f ∘ₗ (Y v)[[n]] = (vacuumStateField hΦ hΦs hσ' hσc' v)[[n]] ∘ₗ f := by
  induction v using vacuumModule_induction generalizing n with
  | vacuum => simp only [vacuumStateField_vacuum, ncoeff_idField]; split_ifs <;> ext <;> simp
  | ncoeff_apply x k v hv =>
    rw [vacuumStateField_ncoeff_currentField_apply, vacuumStateField_ncoeff_currentField_apply]
    exact comp_ncoeff_nthProduct f (hf x) hv k n
  | add v w hv hw =>
    simp only [map_add, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, hv, hw]
  | smul r v hv =>
    simp only [map_smul, Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp, hv]

section Module

variable {hΦ hΦs}
  [Module (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M]
  [IsScalarTower R (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M]
  [Module (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M']
  [IsScalarTower R (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M']
  (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n) (ModuleCat.of
    (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M))
  (hM' : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n) (ModuleCat.of
    (CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a) M'))

local notation "Y[" hM "]" => vacuumStateField hΦ hΦs
  (isSmooth_envelopingAction_of_smoothModules_natCast Φ hΦ hΦs a hM)
  (envelopingAction_mul_sub_mul Φ hΦ hΦs a)

/-- Linear maps over the level enveloping algebra intertwine the modes of the fields of vacuum
states. -/
theorem map_ncoeff_vacuumStateField_apply
    (f : M →ₗ[CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a] M')
    (v : VacuumModule Φ hΦ hΦs a) (n : ℤ) (m : M) :
    f (((Y[hM] v)[[n]]) m) = ((Y[hM'] v)[[n]]) (f m) :=
  LinearMap.congr_fun (comp_ncoeff_vacuumStateField hΦ hΦs _ _ _ _ (f := f.restrictScalars R)
    (fun x k ↦ LinearMap.ext fun m ↦ by simp) v n) m

end Module

/-- **Translation covariance.** The field of `T v` is the derivative of the field of `v`. -/
theorem vacuumStateField_vacuumTranslation (v : VacuumModule Φ hΦ hΦs a) :
    Y (vacuumTranslation Φ hΦ hΦs a v) = derivative (Y v) := by
  induction v using vacuumModule_induction with
  | vacuum => rw [vacuumTranslation_vacuum, map_zero, vacuumStateField_vacuum, derivative_idField]
  | ncoeff_apply x n v hv =>
    rw [vacuumTranslation_ncoeff_currentField_apply, map_sub, map_smul,
      vacuumStateField_ncoeff_currentField_apply, vacuumStateField_ncoeff_currentField_apply,
      vacuumStateField_ncoeff_currentField_apply, hv, derivative_nthProduct,
      nthProduct_derivative_left, neg_smul, neg_add_eq_sub,
      ← Int.cast_smul_eq_zsmul R]
  | add v w hv hw => simp only [map_add, hv, hw]
  | smul r v hv => simp only [map_smul, hv]

/-- On the vacuum module itself, the field of a state is its vertex operator in the affine vertex
algebra. -/
theorem vacuumStateField_envelopingAction [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)] :
    vacuumStateField hΦ hΦs
      ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
        (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))
      (envelopingAction_mul_sub_mul Φ hΦ hΦs a) = (vacuumFormalVertexAxioms Φ hΦ hΦs a).field :=
  (eq_vacuumStateField hΦ hΦs _ _
    (by rw [← vacuumFormalVertexAxioms_vacuum, FormalVertexAxioms.field_vacuum])
    (vacuumFormalVertexAxioms_field_ncoeff_currentField_apply Φ hΦ hΦs a)).symm

end TauCeti.CurrentAlgebra
