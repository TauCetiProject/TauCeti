/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Idele.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

/-!
# Degree of function-field ideles

`TauCeti.IdeleGroup.degree` composes the idele divisor homomorphism
`TauCeti.IdeleGroup.divisorHom` with the divisor degree `TauCeti.Divisor.degree`.
The product formula `TauCeti.Divisor.degree_principal` makes it trivial on principal ideles.
Thus `TauCeti.IdeleGroup.degreeClass` is defined on the idele class group
`TauCeti.IdeleClassGroup`, the quotient `C_F = J_F / Fˣ` by principal ideles alone. The descent
equation is `TauCeti.IdeleGroup.degreeClass_comp_mk'`, and `TauCeti.IdeleGroup.degreeClass_mk`
evaluates the descended map on a representative.

Every function field has an idele class of nonzero degree
(`TauCeti.IdeleClassGroup.exists_degreeClass_ne_one`), so the group of degrees is infinite
(`TauCeti.IdeleClassGroup.infinite_range_degreeClass`) and of finite index in `ℤ`
(`TauCeti.IdeleClassGroup.finiteIndex_range_degreeClass`), and the degree-zero idele classes have
infinite index (`TauCeti.IdeleClassGroup.index_ker_degreeClass`).

The unit idele classes `TauCeti.IdeleClassGroup.unitIdeleClasses`, the image in `C_F` of the unit
ideles `U_F = ∏_P 𝒪_Pˣ`, have preimage `U_F Fˣ` in `J_F`
(`TauCeti.IdeleClassGroup.comap_mk'_unitIdeleClasses`) and degree zero
(`TauCeti.IdeleClassGroup.unitIdeleClasses_le_ker_degreeClass`).

See Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
[VIII §1](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf).
-/

public section
noncomputable section

namespace TauCeti.IdeleGroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The degree on idele classes, obtained by descending `degree` modulo principal ideles. -/
def degreeClass (hF : IsFunctionField k F) : IdeleClassGroup hF →* Multiplicative ℤ :=
  QuotientGroup.lift (unitEmbedding hF).range degree <|
    (MonoidHom.range_le_ker_iff (unitEmbedding hF) degree).2
      (MonoidHom.ext fun z => by simp [MonoidHom.comp_apply])

/-- Precomposing `degreeClass` with the quotient homomorphism recovers the idele degree. -/
@[simp]
theorem degreeClass_comp_mk' (hF : IsFunctionField k F) :
    (degreeClass hF).comp (QuotientGroup.mk' (unitEmbedding hF).range) = degree := by
  rw [degreeClass, QuotientGroup.lift_comp_mk']

/-- Evaluating `degreeClass` on a representative gives its idele degree. -/
@[simp]
theorem degreeClass_mk (hF : IsFunctionField k F) (x : IdeleGroup k F) :
    degreeClass hF (x : IdeleClassGroup hF) = degree x := by
  rw [degreeClass, QuotientGroup.lift_mk]

end TauCeti.IdeleGroup

namespace TauCeti.IdeleClassGroup

open AlgebraicGeometry IdeleGroup Subgroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

/-- Some idele class has nonzero degree, for instance the class of an idele whose divisor is a
single place. -/
theorem exists_degreeClass_ne_one : ∃ c : IdeleClassGroup hF, degreeClass hF c ≠ 1 := by
  obtain ⟨P⟩ := Place.nonempty hF
  obtain ⟨x, hx⟩ := divisor_surjective (WeilDivisor.ofPoint P)
  refine ⟨(x : IdeleClassGroup hF), ?_⟩
  rw [degreeClass_mk, degree_apply, hx, Divisor.degree_ofPoint, Ne, ofAdd_eq_one]
  exact_mod_cast Nat.one_le_iff_ne_zero.1 (P.one_le_degree_of_isFunctionField hF)

/-- The group of degrees of idele classes is infinite. -/
theorem infinite_range_degreeClass : Infinite (degreeClass hF).range := by
  obtain ⟨c, hc⟩ := exists_degreeClass_ne_one hF
  have hd : (degreeClass hF c).toAdd ≠ 0 := by rwa [Ne, toAdd_eq_zero]
  -- The powers of the degree of `c` are pairwise distinct.
  refine Infinite.of_injective (fun n : ℕ ↦ (⟨degreeClass hF (c ^ n), c ^ n, rfl⟩ :
    (degreeClass hF).range)) fun m n hmn ↦ ?_
  have h := congrArg (fun x : (degreeClass hF).range ↦ (x : Multiplicative ℤ).toAdd) hmn
  simp only [map_pow, toAdd_pow, nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hd h

/-- The group of degrees of idele classes has finite index in `ℤ`: it contains the nonzero
multiples of the degree of any idele class of nonzero degree. -/
instance finiteIndex_range_degreeClass : (degreeClass hF).range.FiniteIndex := by
  obtain ⟨c, hc⟩ := exists_degreeClass_ne_one hF
  refine ⟨ne_zero_of_dvd_ne_zero ?_ (index_dvd_of_le (zpowers_le.2 ⟨c, rfl⟩))⟩
  rwa [← ofAdd_toAdd (degreeClass hF c), index_zpowers_ofAdd, Int.natAbs_ne_zero, Ne,
    toAdd_eq_zero]

/-- The degree-zero idele classes have infinite index in `C_F`, so their index is `0`. -/
theorem index_ker_degreeClass : (degreeClass hF).ker.index = 0 := by
  have := infinite_range_degreeClass hF
  rw [index_ker, Nat.card_eq_zero_of_infinite]

/-- **The unit idele classes**: the image in `C_F` of the unit ideles `U_F = ∏_P 𝒪_Pˣ`. -/
def unitIdeleClasses : Subgroup (IdeleClassGroup hF) :=
  (unitIdeles k F).map (QuotientGroup.mk' (unitEmbedding hF).range)

/-- The unit idele classes are the image of the unit ideles under the quotient map. -/
theorem unitIdeleClasses_def :
    unitIdeleClasses hF = (unitIdeles k F).map (QuotientGroup.mk' (unitEmbedding hF).range) :=
  (rfl)

/-- The preimage in `J_F` of the unit idele classes is `U_F Fˣ`. -/
theorem comap_mk'_unitIdeleClasses :
    (unitIdeleClasses hF).comap (QuotientGroup.mk' (unitEmbedding hF).range) =
      unitIdeles k F ⊔ (unitEmbedding hF).range := by
  rw [unitIdeleClasses_def, comap_map_eq, QuotientGroup.ker_mk']

variable {hF} in
/-- An idele class is a unit idele class when it is the class of a unit idele. -/
@[simp]
theorem mem_unitIdeleClasses_iff {c : IdeleClassGroup hF} :
    c ∈ unitIdeleClasses hF ↔ ∃ u ∈ unitIdeles k F, (u : IdeleClassGroup hF) = c :=
  mem_map

/-- Unit idele classes have degree zero. -/
theorem unitIdeleClasses_le_ker_degreeClass :
    unitIdeleClasses hF ≤ (degreeClass hF).ker := by
  rintro _ ⟨u, hu, rfl⟩
  rw [MonoidHom.mem_ker, QuotientGroup.coe_mk', degreeClass_mk, degree_apply,
    divisor_eq_zero_iff.2 hu, map_zero, ofAdd_zero]

end TauCeti.IdeleClassGroup
