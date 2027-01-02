/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Center
public import TauCeti.Algebra.Lie.Current.Vacuum.UniversalLevel.Basic
public import TauCeti.Algebra.Vertex.PolarProduct

/-!
# The vertex Poisson structure on the center of the affine vertex algebra

Let `ĝ = L((t)) ⊕ R K` be the residue central extension of an invariant symmetric form `Φ` on `L`,
let `V_a` be its vacuum module at the central value `a` (`TauCeti.CurrentAlgebra.VacuumModule`), and
let `W` be its vacuum module of universal level, on which `K` acts by an operator `κ`
(`TauCeti.CurrentAlgebra.UniversalLevelVacuumModule`). When their underlying modules have unique
divisibility (`HasUniqueDiv`), for instance over a `ℚ`-algebra, both are formal vertex algebras.

For every `a` the quotient map `U(ĝ) → U(ĝ) / (ι K - a)` induces a surjective linear map `W → V_a`
with kernel `ℏ W`, where `ℏ = κ - a`. Under the same hypothesis it is a morphism of vertex algebras
(`TauCeti.CurrentAlgebra.universalLevelVacuumSpecialization`). So `W` is a one-parameter family of
vertex algebras whose specialization at `ℏ = 0` is `V_a`, as soon as `ℏ` is injective
(`TauCeti.CurrentAlgebra.isSpecialization_of_injective_universalLevelParameter`). Over a field of
characteristic zero this is the Poincaré--Birkhoff--Witt theorem
(`TauCeti.CurrentAlgebra.isSpecialization_universalLevelVacuumSpecialization`).

The polar products of this specialization are the **vertex Poisson structure** on the center of the
affine vertex algebra `V_a` (`TauCeti.CurrentAlgebra.vacuumPolarProduct`): for central states `u`
and `v` with lifts `u'` and `v'` to `W`,

`u₍ₙ₎ᴾ v = (u'₍ₙ₎ v') / ℏ mod ℏ`, for `n ≥ 0`.

Its identities are those of `TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct`. The case
of interest is the critical level, where the center is large. The structure is not zero in general:
if the states `x₋₁|0⟩` and `y₋₁|0⟩` of `x` and `y` in `L` are central, for instance for abelian
`L` at `a = 0`, the only polar product of them that can be nonzero is
`(x₋₁|0⟩)₍₁₎ᴾ (y₋₁|0⟩) = -Φ(x, y) |0⟩`
(`TauCeti.CurrentAlgebra.vacuumPolarProduct_eq_ite_of_coe_eq`).

## Main definitions

* `TauCeti.CurrentAlgebra.universalLevelVacuumSpecialization`: the specialization `W → V_a`.
* `TauCeti.CurrentAlgebra.universalLevelParameter`: the parameter `ℏ = κ - a`.
* `TauCeti.CurrentAlgebra.vacuumPolarProduct`: the vertex Poisson structure on the center of `V_a`.

## Main results

* `TauCeti.CurrentAlgebra.exact_universalLevelParameter`: the kernel of `W → V_a` is `ℏ W`.
* `TauCeti.CurrentAlgebra.isSpecialization_universalLevelVacuumSpecialization`: over a field of
  characteristic zero, `V_a` is the specialization of `W` at `ℏ = 0`.
* `TauCeti.CurrentAlgebra.vacuumPolarProduct_eq_ite_of_coe_eq`: the polar products of `x₋₁|0⟩` and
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

local notation "J" => currentField (universalLevelCurrentAction Φ hΦ hΦs)
  (isSmooth_universalLevelCurrentAction Φ hΦ hΦs)

variable {Φ hΦ hΦs}

/-! ### Specialization of the level -/

section Specialization

variable (a : R)

local notation "mk" => CentralQuotient.mk (centralElement c) a

variable (Φ hΦ hΦs) in
/-- The `R`-linear map `W → V_a` induced by the quotient map `U(ĝ) → U(ĝ) / (ι K - a)`. -/
def universalLevelVacuumToVacuum :
    UniversalLevelVacuumModule Φ hΦ hΦs →ₗ[R] VacuumModule Φ hΦ hΦs a :=
  ((cyclicMk J₀).restrictScalars R).liftOfSurjective (cyclicMk_surjective J₀)
    ⟨(LinearMap.toSpanSingleton _ _ (vacuum Φ hΦ hΦs a)).restrictScalars R ∘ₗ (mk).toLinearMap,
      fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, cyclicMk_eq_zero_iff] at hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          LinearMap.toSpanSingleton_apply, AlgHom.toLinearMap_apply, smul_vacuum_eq_zero_iff]
        exact Submodule.mem_comap.1
          (le_sup_left.trans (comap_mk_orderLeftIdeal Φ hΦ hΦs a 0).ge hx)⟩

/-- The specialization sends the class of `x` to the class of `x` applied to `|0⟩`. -/
@[simp]
theorem universalLevelVacuumToVacuum_cyclicMk (x : UE) :
    universalLevelVacuumToVacuum Φ hΦ hΦs a (cyclicMk J₀ x) = mk x • vacuum Φ hΦ hΦs a :=
  LinearMap.equivOfSurjective_apply (f := (cyclicMk J₀).restrictScalars R) _ _

/-- The specialization sends the vacuum to the vacuum. -/
@[simp]
theorem universalLevelVacuumToVacuum_universalLevelVacuum :
    universalLevelVacuumToVacuum Φ hΦ hΦs a (universalLevelVacuum Φ hΦ hΦs) =
      vacuum Φ hΦ hΦs a := by
  rw [universalLevelVacuum, ← cyclicMk_one, universalLevelVacuumToVacuum_cyclicMk, map_one,
    one_smul]

/-- The specialization is semilinear along the quotient map of enveloping algebras. -/
@[simp]
theorem universalLevelVacuumToVacuum_smul (x : UE)
    (v : UniversalLevelVacuumModule Φ hΦ hΦs) :
    universalLevelVacuumToVacuum Φ hΦ hΦs a (x • v) =
      mk x • universalLevelVacuumToVacuum Φ hΦ hΦs a v := by
  obtain ⟨y, rfl⟩ := cyclicMk_surjective _ v
  rw [smul_cyclicMk, universalLevelVacuumToVacuum_cyclicMk, universalLevelVacuumToVacuum_cyclicMk,
    map_mul, mul_smul]

/-- The specialization is surjective. -/
theorem universalLevelVacuumToVacuum_surjective :
    Function.Surjective (universalLevelVacuumToVacuum Φ hΦ hΦs a) := by
  intro v
  obtain ⟨u, rfl⟩ := exists_smul_vacuum_eq v
  obtain ⟨x, rfl⟩ := CentralQuotient.mk_surjective _ a u
  exact ⟨cyclicMk J₀ x, universalLevelVacuumToVacuum_cyclicMk a x⟩

/-- The specialization intertwines the actions of the currents. -/
@[simp]
theorem universalLevelVacuumToVacuum_universalLevelCurrentAction (u : currentAlgebra R L)
    (v : UniversalLevelVacuumModule Φ hΦ hΦs) :
    universalLevelVacuumToVacuum Φ hΦ hΦs a (universalLevelCurrentAction Φ hΦ hΦs u v) =
      envelopingι c a u • universalLevelVacuumToVacuum Φ hΦ hΦs a v := by
  rw [universalLevelCurrentAction_apply, universalLevelVacuumToVacuum_smul, envelopingι_apply,
    CentralQuotient.ι_apply]

-- Not a simp lemma: the simp normal form of a mode `J^x[[n]]` is the action of its current
-- (`ncoeff_currentField`).
/-- The specialization intertwines the modes of the current fields. -/
theorem universalLevelVacuumToVacuum_ncoeff_currentField (x : L) (n : ℤ)
    (v : UniversalLevelVacuumModule Φ hΦ hΦs) :
    universalLevelVacuumToVacuum Φ hΦ hΦs a (((J x)[[n]]) v) =
      ((currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
        ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
          (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0)) x)[[n]])
        (universalLevelVacuumToVacuum Φ hΦ hΦs a v) := by
  rw [ncoeff_currentField, ncoeff_currentField, envelopingAction_apply,
    universalLevelVacuumToVacuum_universalLevelCurrentAction]

/-- The central element acts on the specialization by `a`. -/
@[simp]
theorem universalLevelVacuumToVacuum_universalLevelCentralAction
    (v : UniversalLevelVacuumModule Φ hΦ hΦs) :
    universalLevelVacuumToVacuum Φ hΦ hΦs a (universalLevelCentralAction Φ hΦ hΦs v) =
      a • universalLevelVacuumToVacuum Φ hΦ hΦs a v := by
  rw [universalLevelCentralAction_apply, universalLevelVacuumToVacuum_smul,
    ← CentralQuotient.ι_apply, CentralQuotient.ι_self, algebraMap_smul]

/-- The specialization intertwines the actions of the vector fields regular at the origin. -/
@[simp]
theorem universalLevelVacuumToVacuum_universalLevelVacuumVectorField {h : R⸨X⸩}
    (hh : 0 ≤ h.orderTop) (v : UniversalLevelVacuumModule Φ hΦ hΦs) :
    universalLevelVacuumToVacuum Φ hΦ hΦs a (universalLevelVacuumVectorField Φ hΦ hΦs h hh v) =
      vacuumVectorField Φ hΦ hΦs a h hh (universalLevelVacuumToVacuum Φ hΦ hΦs a v) := by
  obtain ⟨x, rfl⟩ := cyclicMk_surjective _ v
  rw [universalLevelVacuumVectorField_cyclicMk, universalLevelVacuumToVacuum_cyclicMk,
    universalLevelVacuumToVacuum_cyclicMk, vacuumVectorField_smul_vacuum,
    vectorFieldEnvelopingDerivation_mk]

variable (Φ hΦ hΦs) in
/-- The **level parameter** `ℏ = κ - a` on the vacuum module of universal level. -/
def universalLevelParameter : Module.End R (UniversalLevelVacuumModule Φ hΦ hΦs) :=
  universalLevelCentralAction Φ hΦ hΦs - algebraMap R _ a

/-- The level parameter is the action of `K` minus the scalar `a`. -/
theorem universalLevelParameter_def :
    universalLevelParameter Φ hΦ hΦs a =
      universalLevelCentralAction Φ hΦ hΦs - algebraMap R _ a :=
  (rfl)

/-- The level parameter acts by `ι K - a`. -/
theorem universalLevelParameter_apply (v : UniversalLevelVacuumModule Φ hΦ hΦs) :
    universalLevelParameter Φ hΦ hΦs a v = (ιE (centralElement c) - algebraMap R UE a) • v := by
  rw [universalLevelParameter_def, LinearMap.sub_apply, universalLevelCentralAction_apply, sub_smul,
    algebraMap_smul, Module.algebraMap_end_apply]

/-- **The kernel of the specialization is `ℏ W`.** -/
theorem exact_universalLevelParameter :
    Function.Exact (universalLevelParameter Φ hΦ hΦs a)
      (universalLevelVacuumToVacuum Φ hΦ hΦs a) := by
  intro v
  obtain ⟨x, rfl⟩ := cyclicMk_surjective _ v
  have hcomm (z : UE) :=
    (commute_ι_sub_algebraMap_of_mem_center (centralElement_mem_center c) a z).eq
  rw [universalLevelVacuumToVacuum_cyclicMk, smul_vacuum_eq_zero_iff]
  refine (Submodule.ext_iff.1 (comap_mk_orderLeftIdeal Φ hΦ hΦs a 0) x).trans ?_
  rw [Submodule.mem_sup]
  simp only [Submodule.mem_span_singleton, Set.mem_range, (cyclicMk_surjective J₀).exists,
    universalLevelParameter_apply, smul_cyclicMk, hcomm, cyclicMk_eq_iff]
  constructor
  · rintro ⟨y, hy, _, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, by simpa using neg_mem hy⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, by simpa using neg_mem hz, _, ⟨z, rfl⟩, sub_add_cancel _ _⟩

variable [HasUniqueDiv (UniversalLevelVacuumModule Φ hΦ hΦs)]
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

variable (Φ hΦ hΦs) in
/-- **Specialization of the level** is a morphism of vertex algebras from the vertex algebra of
universal level to the affine vertex algebra at the central value `a`. -/
def universalLevelVacuumSpecialization :
    (universalLevelVacuumFormalVertexAxioms Φ hΦ hΦs).Hom (vacuumFormalVertexAxioms Φ hΦ hΦs a) :=
  .ofAdjoinEqTop (universalLevelVacuumToVacuum Φ hΦ hΦs a)
    adjoin_current_centralAction_universalLevelVacuum_eq_top (by simp) <| by
      rintro _ (rfl | ⟨x, rfl⟩) n v
      · have hvac : (vacuumFormalVertexAxioms Φ hΦ hΦs a).field (vacuum Φ hΦ hΦs a) = idField := by
          rw [← vacuumFormalVertexAxioms_vacuum, FormalVertexAxioms.field_vacuum]
        simp only [universalLevelVacuumFormalVertexAxioms_field_universalLevelCentralAction_vacuum,
          universalLevelVacuumToVacuum_universalLevelCentralAction,
          universalLevelVacuumToVacuum_universalLevelVacuum,
          ncoeff_idField_comp, map_smul, hvac, Pi.smul_apply, ncoeff_idField]
        split_ifs <;> simp
      · rw [universalLevelVacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum,
          universalLevelVacuumToVacuum_ncoeff_currentField,
          universalLevelVacuumToVacuum_ncoeff_currentField,
          universalLevelVacuumToVacuum_universalLevelVacuum,
          vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum]

/-- The underlying map of the specialization morphism. -/
@[simp]
theorem coe_universalLevelVacuumSpecialization :
    ⇑(universalLevelVacuumSpecialization Φ hΦ hΦs a) =
      universalLevelVacuumToVacuum Φ hΦ hΦs a :=
  FormalVertexAxioms.Hom.coe_ofAdjoinEqTop ..

/-- **The affine vertex algebra at the central value `a` is the specialization of the vertex
algebra of universal level at `ℏ = 0`**, as soon as `ℏ = κ - a` is injective. -/
theorem isSpecialization_of_injective_universalLevelParameter
    (hinj : Function.Injective (universalLevelParameter Φ hΦ hΦs a)) :
    (universalLevelVacuumSpecialization Φ hΦ hΦs a).IsSpecialization
      (universalLevelParameter Φ hΦ hΦs a) where
  commute_ncoeff_field u n := by
    rw [universalLevelParameter_def]
    exact (commute_universalLevelCentralAction_ncoeff_field u n).sub_left
      (Algebra.commute_algebraMap_left a _)
  commute_translation := by
    rw [universalLevelVacuumFormalVertexAxioms_translation, universalLevelParameter_def]
    exact commute_universalLevelCentralAction_universalLevelVacuumTranslation.sub_left
      (Algebra.commute_algebraMap_left a _)
  injective := hinj
  exact := by
    rw [coe_universalLevelVacuumSpecialization]
    exact exact_universalLevelParameter a
  surjective := by
    rw [coe_universalLevelVacuumSpecialization]
    exact universalLevelVacuumToVacuum_surjective a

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
  obtain ⟨x, rfl⟩ := cyclicMk_surjective _ v
  rw [universalLevelParameter_apply, smul_cyclicMk, cyclicMk_eq_zero_iff] at hv
  rw [cyclicMk_eq_zero_iff]
  exact (ι_centralElement_sub_algebraMap_mul_mem_extensionOrderLeftIdeal_iff Φ hΦ hΦs a
    (n := 0)).1 hv

variable [CharZero K]

/-- **The affine vertex algebra is a specialization.** Over a field of characteristic zero, the
affine vertex algebra at the central value `a` is the specialization at `ℏ = κ - a = 0` of the
vertex algebra of universal level. -/
theorem isSpecialization_universalLevelVacuumSpecialization :
    (universalLevelVacuumSpecialization Φ hΦ hΦs a).IsSpecialization
      (universalLevelParameter Φ hΦ hΦs a) :=
  isSpecialization_of_injective_universalLevelParameter a
    (universalLevelParameter_injective Φ hΦ hΦs a)

/-- **The vertex Poisson structure on the center of the affine vertex algebra** at the central value
`a`: the products `u₍ₙ₎ᴾ v = (u'₍ₙ₎ v') / ℏ mod ℏ` of central states `u` and `v`, for lifts `u'` and
`v'` to universal level and `n ≥ 0`. The identities of a vertex Poisson algebra are the lemmas on
`TauCeti.FormalVertexAxioms.Hom.IsSpecialization.polarProduct`, applied to
`TauCeti.CurrentAlgebra.isSpecialization_universalLevelVacuumSpecialization`. -/
abbrev vacuumPolarProduct (n : ℕ) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center →ₗ[K]
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).center →ₗ[K]
        (vacuumFormalVertexAxioms Φ hΦ hΦs a).center :=
  (isSpecialization_universalLevelVacuumSpecialization Φ hΦ hΦs a).polarProduct n

variable {Φ hΦ hΦs a} in
/-- **The polar products of the generating states.** If the states `u = x₋₁|0⟩` and `v = y₋₁|0⟩` are
central in the affine vertex algebra, then `u₍₁₎ᴾ v = -Φ(x, y) |0⟩`, and the other polar products of
`u` and `v` vanish. -/
theorem vacuumPolarProduct_eq_ite_of_coe_eq {x y : L}
    {u v : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (hu : (u : VacuumModule Φ hΦ hΦs a) = envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
      (HahnSeries.single (-1) 1 ⊗ₜ x) • vacuum Φ hΦ hΦs a)
    (hv : (v : VacuumModule Φ hΦ hΦs a) = envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
      (HahnSeries.single (-1) 1 ⊗ₜ y) • vacuum Φ hΦ hΦs a) (n : ℕ) :
    vacuumPolarProduct Φ hΦ hΦs a n u v = algebraMap K _ (if n = 1 then -Φ x y else 0) := by
  rw [← envelopingAction_apply, ← ncoeff_currentField _
    ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
      (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))] at hu hv
  obtain ⟨hxy, hΦxy⟩ := ncoeff_currentField_vacuum_mem_center_iff.1 (hv ▸ v.property) x
  refine Subtype.ext <| (FormalVertexAxioms.Hom.IsSpecialization.coe_polarProduct_eq _
    (u := ((currentField _ (isSmooth_universalLevelCurrentAction Φ hΦ hΦs) x)[[-1]])
      (universalLevelVacuum Φ hΦ hΦs))
    (v := ((currentField _ (isSmooth_universalLevelCurrentAction Φ hΦ hΦs) y)[[-1]])
      (universalLevelVacuum Φ hΦ hΦs))
    (q := (if n = 1 then -Φ x y else 0) • universalLevelVacuum Φ hΦ hΦs) ?_ ?_ ?_).trans ?_
  · rw [coe_universalLevelVacuumSpecialization, hu,
      universalLevelVacuumToVacuum_ncoeff_currentField,
      universalLevelVacuumToVacuum_universalLevelVacuum]
  · rw [coe_universalLevelVacuumSpecialization, hv,
      universalLevelVacuumToVacuum_ncoeff_currentField,
      universalLevelVacuumToVacuum_universalLevelVacuum]
  · have h := LinearMap.congr_fun (ncoeff_currentField_mul_sub_mul_of_operator Φ
      (isSmooth_universalLevelCurrentAction Φ hΦ hΦs) universalLevelCurrentAction_mul_sub_mul
      x y n (-1))
      (universalLevelVacuum Φ hΦ hΦs)
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ncoeff_currentField_universalLevelVacuum_eq_zero x n.cast_nonneg, map_zero, sub_zero,
      hxy] at h
    rw [universalLevelVacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum, h,
      universalLevelParameter_def]
    rcases eq_or_ne n 1 with rfl | hn
    · simp [smul_smul, hΦxy]
    · simp [hn, show (n : ℤ) + -1 ≠ 0 by omega]
  · rw [coe_universalLevelVacuumSpecialization, map_smul,
      universalLevelVacuumToVacuum_universalLevelVacuum,
      FormalVertexAxioms.coe_algebraMap_center, vacuumFormalVertexAxioms_vacuum]

end TauCeti.CurrentAlgebra
