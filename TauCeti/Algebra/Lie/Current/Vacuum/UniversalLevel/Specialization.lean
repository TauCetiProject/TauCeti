/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.UniversalLevel.Basic
public import TauCeti.Algebra.Lie.Current.Vacuum.VertexAlgebra
public import TauCeti.Algebra.Vertex.PolarProduct
import TauCeti.Algebra.Vertex.Module.GeneratingSet

/-!
# The vertex Poisson structure on the center of the affine vertex algebra

Let `ĝ = L((t)) ⊕ R K` be the residue central extension of an invariant symmetric form `Φ` on `L`,
let `V_a` be its vacuum module at the central value `a` (`TauCeti.CurrentAlgebra.VacuumModule`), and
let `W` be its vacuum module of universal level, on which `K` acts by an operator `κ`
(`TauCeti.CurrentAlgebra.UniversalVacuumModule`). Both are formal vertex algebras.

For every `a` the quotient map `U(ĝ) → U(ĝ) / (ι K - a)` induces a surjective morphism of vertex
algebras `W → V_a` (`TauCeti.CurrentAlgebra.universalVacuumSpecialization`) with kernel `ℏ W`, where
`ℏ = κ - a`. So `W` is a one-parameter family of vertex algebras whose specialization at `ℏ = 0` is
`V_a`, as soon as `ℏ` is injective
(`TauCeti.CurrentAlgebra.isSpecialization_of_injective_universalLevelParameter`). Over a field of
characteristic zero this is the Poincaré--Birkhoff--Witt theorem
(`TauCeti.CurrentAlgebra.isSpecialization_universalVacuumSpecialization`).

The polar products of this specialization are the **vertex Poisson structure** on the center of the
affine vertex algebra `V_a` (`TauCeti.CurrentAlgebra.vacuumPolarProduct`): for central states `u`
and `v` with lifts `u'` and `v'` to `W`,

`u₍ₙ₎ᴾ v = (u'₍ₙ₎ v') / ℏ mod ℏ`, for `n ≥ 0`.

Its identities are those of `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct`. The case
of interest is the critical level, where the center is large. The structure is not zero in general:
if the states `x₋₁|0⟩` and `y₋₁|0⟩` of `x` and `y` in `L` are central, for instance for abelian
`L` at `a = 0`, the only polar product of them that can be nonzero is
`(x₋₁|0⟩)₍₁₎ᴾ (y₋₁|0⟩) = -Φ(x, y) |0⟩`
(`TauCeti.CurrentAlgebra.vacuumPolarProduct_of_coe_eq`).

## Main definitions

* `TauCeti.CurrentAlgebra.universalVacuumSpecialization`: the specialization `W → V_a`.
* `TauCeti.CurrentAlgebra.universalLevelParameter`: the parameter `ℏ = κ - a`.
* `TauCeti.CurrentAlgebra.vacuumPolarProduct`: the vertex Poisson structure on the center of `V_a`.

## Main results

* `TauCeti.CurrentAlgebra.exact_universalLevelParameter`: the kernel of `W → V_a` is `ℏ W`.
* `TauCeti.CurrentAlgebra.isSpecialization_universalVacuumSpecialization`: over a field of
  characteristic zero, `V_a` is the specialization of `W` at `ℏ = 0`.
* `TauCeti.CurrentAlgebra.vacuumPolarProduct_of_coe_eq`: the polar products of `x₋₁|0⟩` and
  `y₋₁|0⟩`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §8.1.4, for the vertex Poisson structure
  on the center of the affine vertex algebra at the critical level.
* V. Kac, *Introduction to vertex algebras, Poisson vertex algebras, and integrable Hamiltonian
  PDE*, in *Perspectives in Lie theory*, Springer INdAM Ser. 19 (2017), §4.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra VertexOperator
open LieAlgebra.ofTwoCocycle (centralElement centralElement_mem_center envelopingι
  envelopingι_apply)
open TauCeti.FormalVertexAxioms.VertexSubalgebra

attribute [local instance 1100] HahnSeries.instAlgebra
-- The canonical map of the enveloping algebra is a Lie algebra morphism for the commutator bracket.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "UE" => UniversalEnvelopingAlgebra R (ofTwoCocycle c)
local notation "ιE" => UniversalEnvelopingAlgebra.ι R (L := ofTwoCocycle c)
local notation "J₀" => extensionOrderLeftIdeal Φ hΦ hΦs 0

local notation "J" => currentField (universalCurrentAction Φ hΦ hΦs)
  (isSmooth_universalCurrentAction Φ hΦ hΦs)

variable {Φ hΦ hΦs}

/-! ### Specialization of the level -/

section Specialization

variable (a : R)

local notation "mk" => CentralQuotient.mk (centralElement c) a
local notation "UK" => CentralQuotient R (centralElement c) a

variable (Φ hΦ hΦs) in
/-- The `R`-linear map `W → V_a` induced by the quotient map `U(ĝ) → U(ĝ) / (ι K - a)`. -/
def universalVacuumToVacuum :
    UniversalVacuumModule Φ hΦ hΦs →ₗ[R] VacuumModule Φ hΦ hΦs a where
  toFun := Submodule.mapQ J₀ (orderLeftIdeal Φ hΦ hΦs a 0) (mk : UE →+* UK).toSemilinearMap
    (le_sup_left.trans (comap_mk_orderLeftIdeal Φ hΦ hΦs a 0).ge)
  map_add' := map_add _
  map_smul' r v := by
    rw [← algebraMap_smul UE r v, LinearMap.map_smulₛₗ, RingHom.coe_coe, AlgHom.commutes,
      algebraMap_smul, RingHom.id_apply]

/-- The specialization is semilinear along the quotient map of enveloping algebras. -/
theorem universalVacuumToVacuum_smul (x : UE)
    (v : UniversalVacuumModule Φ hΦ hΦs) :
    universalVacuumToVacuum Φ hΦ hΦs a (x • v) =
      mk x • universalVacuumToVacuum Φ hΦ hΦs a v :=
  LinearMap.map_smulₛₗ
    (Submodule.mapQ J₀ (orderLeftIdeal Φ hΦ hΦs a 0) (mk : UE →+* UK).toSemilinearMap
    (le_sup_left.trans (comap_mk_orderLeftIdeal Φ hΦ hΦs a 0).ge)) x v

/-- The specialization sends `x |0⟩` to the class of `x` applied to `|0⟩`. -/
theorem universalVacuumToVacuum_smul_universalVacuum (x : UE) :
    universalVacuumToVacuum Φ hΦ hΦs a (x • universalVacuum Φ hΦ hΦs) =
      mk x • vacuum Φ hΦ hΦs a := by
  rw [← mk_eq_smul_universalVacuum, ← mk_eq_smul_vacuum]
  exact Submodule.mapQ_apply (h := le_sup_left.trans (comap_mk_orderLeftIdeal Φ hΦ hΦs a 0).ge)
    _ _ _ x

/-- The specialization sends the vacuum to the vacuum. -/
@[simp]
theorem universalVacuumToVacuum_universalVacuum :
    universalVacuumToVacuum Φ hΦ hΦs a (universalVacuum Φ hΦ hΦs) =
      vacuum Φ hΦ hΦs a := by
  simpa using universalVacuumToVacuum_smul_universalVacuum (Φ := Φ) (hΦ := hΦ)
    (hΦs := hΦs) a 1

/-- The specialization is surjective. -/
theorem universalVacuumToVacuum_surjective :
    Function.Surjective (universalVacuumToVacuum Φ hΦ hΦs a) := by
  intro v
  obtain ⟨u, rfl⟩ := exists_smul_vacuum_eq v
  obtain ⟨x, rfl⟩ := CentralQuotient.mk_surjective _ a u
  exact ⟨x • universalVacuum Φ hΦ hΦs, by
    rw [universalVacuumToVacuum_smul_universalVacuum]⟩

/-- The specialization intertwines the actions of the currents. -/
theorem universalVacuumToVacuum_universalCurrentAction (u : currentAlgebra R L)
    (v : UniversalVacuumModule Φ hΦ hΦs) :
    universalVacuumToVacuum Φ hΦ hΦs a (universalCurrentAction Φ hΦ hΦs u v) =
      envelopingι c a u • universalVacuumToVacuum Φ hΦ hΦs a v := by
  rw [universalCurrentAction_apply, universalVacuumToVacuum_smul, envelopingι_apply,
    CentralQuotient.ι_apply]

/-- The specialization intertwines the modes of the current fields. -/
theorem universalVacuumToVacuum_ncoeff_currentField (x : L) (n : ℤ)
    (v : UniversalVacuumModule Φ hΦ hΦs) :
    universalVacuumToVacuum Φ hΦ hΦs a (((J x)[[n]]) v) =
      ((currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
        ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
          (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0)) x)[[n]])
        (universalVacuumToVacuum Φ hΦ hΦs a v) := by
  rw [ncoeff_currentField, ncoeff_currentField, envelopingAction_apply,
    universalVacuumToVacuum_universalCurrentAction]

/-- The central element acts on the specialization by `a`. -/
theorem universalVacuumToVacuum_universalCentralAction
    (v : UniversalVacuumModule Φ hΦ hΦs) :
    universalVacuumToVacuum Φ hΦ hΦs a (universalCentralAction Φ hΦ hΦs v) =
      a • universalVacuumToVacuum Φ hΦ hΦs a v := by
  rw [universalCentralAction_apply, universalVacuumToVacuum_smul,
    ← CentralQuotient.ι_apply, CentralQuotient.ι_self, algebraMap_smul]

variable (Φ hΦ hΦs) in
/-- The **level parameter** `ℏ = κ - a` on the vacuum module of universal level. -/
def universalLevelParameter : Module.End R (UniversalVacuumModule Φ hΦ hΦs) :=
  universalCentralAction Φ hΦ hΦs - algebraMap R _ a

/-- The level parameter acts by `ι K - a`. -/
theorem universalLevelParameter_apply (v : UniversalVacuumModule Φ hΦ hΦs) :
    universalLevelParameter Φ hΦ hΦs a v = (ιE (centralElement c) - algebraMap R UE a) • v := by
  rw [universalLevelParameter, LinearMap.sub_apply, universalCentralAction_apply, sub_smul,
    algebraMap_smul, Module.algebraMap_end_apply]

/-- **The kernel of the specialization is `ℏ W`.** -/
theorem exact_universalLevelParameter :
    Function.Exact (universalLevelParameter Φ hΦ hΦs a)
      (universalVacuumToVacuum Φ hΦ hΦs a) := by
  intro v
  obtain ⟨x, rfl⟩ := exists_smul_universalVacuum_eq v
  have hcentral (y : UE) := Subalgebra.mem_center_iff.1 (ι_mem_center_of_mem_center
    (R := R) (centralElement_mem_center c)) y
  rw [universalVacuumToVacuum_smul_universalVacuum, smul_vacuum_eq_zero_iff]
  refine (Submodule.ext_iff.1 (comap_mk_orderLeftIdeal Φ hΦ hΦs a 0) x).trans ?_
  rw [Submodule.mem_sup]
  simp only [Submodule.mem_span_singleton, Set.mem_range]
  constructor
  · rintro ⟨y, hy, _, ⟨z, rfl⟩, rfl⟩
    refine ⟨z • universalVacuum Φ hΦ hΦs, ?_⟩
    rw [universalLevelParameter_apply, add_smul, smul_universalVacuum_eq_zero_iff.2 hy, zero_add,
      smul_smul, smul_eq_mul, mul_sub, sub_mul, hcentral z, Algebra.commutes a z]
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := exists_smul_universalVacuum_eq w
    refine ⟨x - z * (ιE (centralElement c) - algebraMap R UE a), ?_, _, ⟨z, rfl⟩,
      sub_add_cancel _ _⟩
    rw [← smul_universalVacuum_eq_zero_iff, sub_smul, ← hw, universalLevelParameter_apply,
      smul_smul, mul_sub, sub_mul, hcentral z, Algebra.commutes a z, sub_self]

variable [HasUniqueDiv (UniversalVacuumModule Φ hΦ hΦs)] [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

variable (Φ hΦ hΦs) in
/-- **Specialization of the level** is a morphism of vertex algebras from the vertex algebra of
universal level to the affine vertex algebra at the central value `a`. -/
def universalVacuumSpecialization :
    (universalVacuumFormalVertexAxioms Φ hΦ hΦs).Hom (vacuumFormalVertexAxioms Φ hΦ hΦs a) :=
  .ofAdjoinEqTop (universalVacuumToVacuum Φ hΦ hΦs a) adjoin_universalVacuum_eq_top
    (by simp) <| by
      rintro _ (rfl | ⟨x, rfl⟩) n v
      · rw [universalVacuumFormalVertexAxioms_field_universalCentralAction_vacuum,
          universalVacuumToVacuum_universalCentralAction,
          universalVacuumToVacuum_universalVacuum, ncoeff_comp, ncoeff_idField,
          map_smul, ← vacuumFormalVertexAxioms_vacuum, FormalVertexAxioms.field_vacuum, map_smul,
          Pi.smul_apply, ncoeff_idField]
        split_ifs <;> simp [universalVacuumToVacuum_universalCentralAction]
      · rw [universalVacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum,
          universalVacuumToVacuum_ncoeff_currentField,
          universalVacuumToVacuum_ncoeff_currentField,
          universalVacuumToVacuum_universalVacuum,
          vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum]

/-- The underlying map of the specialization morphism. -/
@[simp]
theorem coe_universalVacuumSpecialization :
    ⇑(universalVacuumSpecialization Φ hΦ hΦs a) =
      universalVacuumToVacuum Φ hΦ hΦs a :=
  FormalVertexAxioms.Hom.coe_ofAdjoinEqTop ..

/-- **The affine vertex algebra at the central value `a` is the specialization of the vertex
algebra of universal level at `ℏ = 0`**, as soon as `ℏ = κ - a` is injective. -/
theorem isSpecialization_of_injective_universalLevelParameter
    (hinj : Function.Injective (universalLevelParameter Φ hΦ hΦs a)) :
    (universalVacuumSpecialization Φ hΦ hΦs a).IsSpecialization
      (universalLevelParameter Φ hΦ hΦs a) where
  commute_ncoeff_field u n := by
    have hcomm : Commute (universalCentralAction Φ hΦ hΦs)
        (((universalVacuumFormalVertexAxioms Φ hΦ hΦs).field u)[[n]]) := by
      refine LinearMap.ext fun v ↦ ?_
      have h := FormalVertexAxioms.WeakModule.Hom.map_ncoeff_field_apply_of_mem_adjoin
        (B := (universalVacuumFormalVertexAxioms Φ hΦ hΦs).adjointWeakModule)
        (C := (universalVacuumFormalVertexAxioms Φ hΦ hΦs).adjointWeakModule)
        (universalCentralAction Φ hΦ hΦs) (a := u) ?_
        (adjoin_universalVacuum_eq_top (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) ▸ mem_top u) n v
      · rwa [FormalVertexAxioms.adjointWeakModule_field] at h
      rintro _ (rfl | ⟨x, rfl⟩) m w
      · rw [FormalVertexAxioms.adjointWeakModule_field,
          universalVacuumFormalVertexAxioms_field_universalCentralAction_vacuum,
          ncoeff_comp, ncoeff_idField]
        split_ifs <;> simp
      · rw [FormalVertexAxioms.adjointWeakModule_field,
          universalVacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum,
          ncoeff_currentField]
        exact LinearMap.congr_fun
          (commute_universalCentralAction_universalCurrentAction _).eq w
    exact hcomm.sub_left (Algebra.commute_algebraMap_left a _)
  commute_translation := by
    rw [universalVacuumFormalVertexAxioms_translation]
    exact commute_universalCentralAction_universalVacuumTranslation.sub_left
      (Algebra.commute_algebraMap_left a _)
  injective := hinj
  exact := by
    rw [coe_universalVacuumSpecialization]
    exact exact_universalLevelParameter a
  surjective := by
    rw [coe_universalVacuumSpecialization]
    exact universalVacuumToVacuum_surjective a

end Specialization

end TauCeti.CurrentAlgebra

/-! ### The vertex Poisson structure -/

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

/-- **The level parameter is regular**: over a field, `ℏ = κ - a` is injective on the vacuum module
of universal level, by the Poincaré--Birkhoff--Witt theorem. -/
theorem universalLevelParameter_injective :
    Function.Injective (universalLevelParameter Φ hΦ hΦs a) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨x, rfl⟩ := exists_smul_universalVacuum_eq v
  rw [universalLevelParameter_apply, smul_smul, smul_universalVacuum_eq_zero_iff] at hv
  rw [smul_universalVacuum_eq_zero_iff]
  exact (ι_centralElement_sub_algebraMap_mul_mem_extensionOrderLeftIdeal_iff Φ hΦ hΦs a
    (n := 0)).1 hv

variable [CharZero K]

/-- **The affine vertex algebra is a specialization.** Over a field of characteristic zero, the
affine vertex algebra at the central value `a` is the specialization at `ℏ = κ - a = 0` of the
vertex algebra of universal level. -/
theorem isSpecialization_universalVacuumSpecialization :
    (universalVacuumSpecialization Φ hΦ hΦs a).IsSpecialization
      (universalLevelParameter Φ hΦ hΦs a) :=
  isSpecialization_of_injective_universalLevelParameter a
    (universalLevelParameter_injective Φ hΦ hΦs a)

/-- **The vertex Poisson structure on the center of the affine vertex algebra** at the central value
`a`: the products `u₍ₙ₎ᴾ v = (u'₍ₙ₎ v') / ℏ mod ℏ` of central states `u` and `v`, for lifts `u'` and
`v'` to universal level and `n ≥ 0`. The identities of a vertex Poisson algebra are the lemmas on
`TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct`, applied to
`TauCeti.CurrentAlgebra.isSpecialization_universalVacuumSpecialization`. -/
abbrev vacuumPolarProduct (n : ℕ) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center →ₗ[K]
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).center →ₗ[K]
        (vacuumFormalVertexAxioms Φ hΦ hΦs a).center :=
  (isSpecialization_universalVacuumSpecialization Φ hΦ hΦs a).polarProduct n

variable {Φ hΦ hΦs a} in
/-- If the state `y₋₁|0⟩` is central, then `⁅x, y⁆ = 0` and `a Φ(x, y) = 0` for every `x`, since
these give the products `(x₋₁|0⟩)₍₀₎ (y₋₁|0⟩)` and `(x₋₁|0⟩)₍₁₎ (y₋₁|0⟩)` up to sign. -/
private theorem lie_eq_zero_and_mul_eq_zero_of_mem_center {x y : L}
    (hy : ((currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
      ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
        (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0)) y)[[-1]]) (vacuum Φ hΦ hΦs a) ∈
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) : ⁅x, y⁆ = 0 ∧ a * Φ x y = 0 := by
  have hcentral (k : ℤ) (hk : 0 ≤ k) := (FormalVertexAxioms.mem_center _ _).1 hy
    (((currentField _ ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
      (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0)) x)[[-1]]) (vacuum Φ hΦ hΦs a)) k hk
  simp only [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum] at hcentral
  have h₀ := hcentral 0 le_rfl
  have h₁ := hcentral 1 zero_le_one
  rw [ncoeff_zero_currentField_ncoeff_currentField_vacuum, ncoeff_currentField,
    envelopingAction_apply] at h₀
  rw [ncoeff_one_currentField_ncoeff_currentField_vacuum] at h₁
  have hvac : vacuum Φ hΦ hΦs a ≠ 0 := fun h ↦ orderLeftIdeal_ne_top Φ hΦ hΦs a le_rfl <|
    (Ideal.eq_top_iff_one _).2 (smul_vacuum_eq_zero_iff.1 (by rw [h, smul_zero]))
  exact ⟨envelopingι_single_smul_vacuum_injective (neg_one_lt_zero (R := ℤ)) (h₀.trans (by simp)),
    neg_eq_zero.1 ((smul_eq_zero.1 h₁).resolve_right hvac)⟩

variable {Φ hΦ hΦs a} in
/-- **The polar products of the generating states.** If the states `u = x₋₁|0⟩` and `v = y₋₁|0⟩` are
central in the affine vertex algebra, then `u₍₁₎ᴾ v = -Φ(x, y) |0⟩`, and the other polar products of
`u` and `v` vanish. -/
theorem vacuumPolarProduct_of_coe_eq {x y : L}
    {u v : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (hu : (u : VacuumModule Φ hΦ hΦs a) = envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
      (HahnSeries.single (-1) 1 ⊗ₜ x) • vacuum Φ hΦ hΦs a)
    (hv : (v : VacuumModule Φ hΦ hΦs a) = envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
      (HahnSeries.single (-1) 1 ⊗ₜ y) • vacuum Φ hΦ hΦs a) (n : ℕ) :
    vacuumPolarProduct Φ hΦ hΦs a n u v = algebraMap K _ (if n = 1 then -Φ x y else 0) := by
  rw [← envelopingAction_apply, ← ncoeff_currentField _
    ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
      (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))] at hu hv
  obtain ⟨hxy, hΦxy⟩ := lie_eq_zero_and_mul_eq_zero_of_mem_center (hv ▸ v.property)
  refine Subtype.ext <| (FormalVertexAxioms.Hom.IsSpecialization.coe_polarProduct_eq _
    (u := ((currentField _ (isSmooth_universalCurrentAction Φ hΦ hΦs) x)[[-1]])
      (universalVacuum Φ hΦ hΦs))
    (v := ((currentField _ (isSmooth_universalCurrentAction Φ hΦ hΦs) y)[[-1]])
      (universalVacuum Φ hΦ hΦs))
    (q := (if n = 1 then -Φ x y else 0) • universalVacuum Φ hΦ hΦs) ?_ ?_ ?_).trans ?_
  · rw [coe_universalVacuumSpecialization, hu,
      universalVacuumToVacuum_ncoeff_currentField,
      universalVacuumToVacuum_universalVacuum]
  · rw [coe_universalVacuumSpecialization, hv,
      universalVacuumToVacuum_ncoeff_currentField,
      universalVacuumToVacuum_universalVacuum]
  · have h := LinearMap.congr_fun (ncoeff_currentField_mul_sub_mul_of_operator Φ
      (isSmooth_universalCurrentAction Φ hΦ hΦs) universalCurrentAction_mul_sub_mul x y n (-1))
      (universalVacuum Φ hΦ hΦs)
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ncoeff_currentField_universalVacuum_eq_zero x n.cast_nonneg, map_zero, sub_zero, hxy] at h
    rw [universalVacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum, h,
      universalLevelParameter]
    rcases eq_or_ne n 1 with rfl | hn
    · simp [smul_smul, hΦxy]
    · simp [hn, show (n : ℤ) + -1 ≠ 0 by omega]
  · rw [coe_universalVacuumSpecialization, map_smul,
      universalVacuumToVacuum_universalVacuum,
      FormalVertexAxioms.coe_algebraMap_center, vacuumFormalVertexAxioms_vacuum]

end TauCeti.CurrentAlgebra
