/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Relrank
public import TauCeti.FieldTheory.Galois.FixedField

import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FiniteOrbit
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Fixed fields of subgroups of finite index

Let `U` be a group of automorphisms of a field extension `M / K`, of any cardinality, and let
`x : M`. Over the fixed field `M^U`, the element `x` is integral exactly when its `U`-orbit is
finite. Its minimal polynomial is then the product of `X - y` over that orbit, so it is
separable, its roots are the orbit, and its degree is the index of the stabilizer of `x` in `U`.
In particular, whenever `M` is algebraic over `M^U`, the extension `M / M^U` is Galois
(`IntermediateField.isGalois_fixedField_of_isAlgebraic`). This is Artin's description of the
minimal polynomial over the fixed field of a finite group, with finiteness of the group replaced by
finiteness of a single orbit. These statements are the case of the fixed field in
`TauCeti.FieldTheory.Galois.FiniteOrbit`, which treats every group acting on a field.

For subgroups `V ≤ U` with `[U : V]` finite, every element of `M^V` has stabilizer containing
`V`, so its degree over `M^U` divides `[U : V]`. By the primitive element theorem `M^V / M^U` is
then a finite separable extension whose degree divides `[U : V]`. The degree equals `[U : V]`
when `V` is closed, meaning that `V` is the full group of automorphisms fixing `M^V`; this case
needs no finiteness hypothesis, an infinite index giving an infinite extension.

No normality of `V` and no topology on `U` is assumed. The results therefore apply to subgroups of
the abstract group `Aut(ℂ)`, whose finite-index subgroups need not be closed. This is how fields
of moduli are shown to be finite over `ℚ`: the stabilizer of an object in a finite orbit of
`Aut(ℂ)` has finite index, and its fixed field is then a finite extension of `ℚ`.

## Main results

* `IntermediateField.smulCommClass_fixedField` and `IntermediateField.isInvariant_fixedField`: `U`
  acts linearly over `M^U`, and `M^U` is its field of invariants.
* `IntermediateField.isIntegral_fixedField_iff_finite_orbit`: `x` is integral over `M^U` exactly
  when its `U`-orbit is finite.
* `IntermediateField.map_minpoly_fixedField_eq_prod_orbit`: the minimal polynomial of `x` over
  `M^U` is the product of `X - y` over the orbit of `x`.
* `IntermediateField.orbit_eq_rootSet_minpoly_fixedField`: the orbit is the root set of the
  minimal polynomial.
* `IntermediateField.natDegree_minpoly_fixedField_eq_index_stabilizer`: the degree of `x` over
  `M^U` is the index of its stabilizer in `U`.
* `IntermediateField.isSeparable_fixedField_of_isIntegral`: every element integral over `M^U` is
  separable over it.
* `IntermediateField.isGalois_fixedField_of_isAlgebraic`: if `M` is algebraic over `M^U` (in
  particular whenever `M / K` is algebraic), then `M / M^U` is Galois.
* `IntermediateField.isSeparable_extendScalars_fixedField`: for `V ≤ U`, an integral
  `M^V / M^U` is separable.
* `IntermediateField.finiteDimensional_fixedField_of_relIndex_ne_zero` and
  `IntermediateField.isSeparable_fixedField_of_relIndex_ne_zero`: for `V ≤ U` of finite index,
  `M^V / M^U` is finite and separable.
* `IntermediateField.relfinrank_fixedField_dvd_relIndex` and
  `IntermediateField.relfinrank_fixedField_le_relIndex`: its degree divides, and is at most,
  `[U : V]`.
* `IntermediateField.relfinrank_fixedField_eq_relIndex`: for closed `V ≤ U`, the degree is
  `[U : V]`.
* `IntermediateField.relIndex_fixingSubgroup_eq_relfinrank`: for `E ≤ L` with `M / E`
  normal and `L / E` separable, the index of `Gal(M/L)` in `Gal(M/E)` is `[L : E]`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof bounds degrees by orbit polynomials and concludes with a primitive element.
* B. Köck, *Belyi's theorem revisited*, Beiträge zur Algebra und Geometrie 45 (2004), (1.6) Lemma,
  for subgroups of finite index in `Aut(ℂ)`.
-/

public section

open Polynomial MulAction

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

section Orbit

variable {U : Subgroup (M ≃ₐ[K] M)} {x : M}

/-- The action of `U` is linear over the fixed field of `U`. -/
instance smulCommClass_fixedField (U : Subgroup (M ≃ₐ[K] M)) :
    SMulCommClass U (fixedField U) M where
  smul_comm u a y := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * u • y) (a.property u)

/-- The fixed field of `U` is the field of invariants of `U`. -/
instance isInvariant_fixedField (U : Subgroup (M ≃ₐ[K] M)) :
    Algebra.IsInvariant (fixedField U) M U where
  isInvariant x hx := ⟨⟨x, hx⟩, rfl⟩

/-- **An element with a finite orbit is integral over the fixed field**: it is a root of the
product of `X - y` over its orbit, whose coefficients are fixed by `U`. -/
theorem isIntegral_fixedField_of_finite_orbit (hx : (orbit U x).Finite) :
    IsIntegral (fixedField U) x :=
  Algebra.IsInvariant.isIntegral_of_finite_orbit (G := U) _ hx

/-- An element integral over the fixed field of `U` has a finite `U`-orbit, contained in the roots
of its minimal polynomial. -/
theorem finite_orbit_of_isIntegral_fixedField (hx : IsIntegral (fixedField U) x) :
    (orbit U x).Finite :=
  hx.finite_orbit U

/-- **An element is integral over the fixed field of a group of automorphisms exactly when its
orbit is finite.** -/
theorem isIntegral_fixedField_iff_finite_orbit :
    IsIntegral (fixedField U) x ↔ (orbit U x).Finite :=
  ⟨finite_orbit_of_isIntegral_fixedField, isIntegral_fixedField_of_finite_orbit⟩

/-- **Artin's minimal polynomial for a finite orbit**: over the fixed field of a group `U` of
automorphisms, the minimal polynomial of an element with finite `U`-orbit is, read in `M[X]`,
the product of `X - y` over that orbit. -/
theorem map_minpoly_fixedField_eq_prod_orbit (hx : (orbit U x).Finite) :
    (minpoly (fixedField U) x).map (algebraMap (fixedField U) M) =
      ∏ y ∈ hx.toFinset, (X - C y) := by
  have h := Algebra.IsInvariant.map_minpoly_eq_prod_orbit (fixedField U) (G := U) (x := x) hx
  exact h

/-- **The orbit of an integral element is the root set of its minimal polynomial** over the fixed
field. -/
theorem orbit_eq_rootSet_minpoly_fixedField (hx : IsIntegral (fixedField U) x) :
    orbit U x = (minpoly (fixedField U) x).rootSet M :=
  Algebra.IsInvariant.orbit_eq_rootSet_minpoly _ U hx

variable (U x) in
/-- **The degree over the fixed field is the index of the stabilizer.** When the orbit is
infinite both sides are `0`: the element is then not integral over the fixed field. -/
theorem natDegree_minpoly_fixedField_eq_index_stabilizer :
    (minpoly (fixedField U) x).natDegree = (stabilizer U x).index :=
  Algebra.IsInvariant.natDegree_minpoly_eq_index_stabilizer _ U x

/-- **Elements integral over a fixed field are separable over it**, whatever the
characteristic: the minimal polynomial is a product of distinct linear factors. -/
theorem isSeparable_fixedField_of_isIntegral (hx : IsIntegral (fixedField U) x) :
    IsSeparable (fixedField U) x :=
  Algebra.IsInvariant.isSeparable_of_isIntegral _ U hx

variable (U) in
/-- **Infinite Artin's theorem**: if `M` is algebraic over the fixed field `M^U` of a subgroup `U`
of `Aut_K(M)` (in particular whenever `M / K` is algebraic), then `M / M^U` is Galois. Every
element of `M` is integral over `M^U`, so its `U`-orbit is finite and its minimal polynomial over
`M^U` splits as the separable product of `X - y` over that orbit. -/
instance (priority := low) isGalois_fixedField_of_isAlgebraic
    [Algebra.IsAlgebraic (fixedField U) M] : IsGalois (fixedField U) M :=
  Algebra.IsInvariant.isGalois_of_isAlgebraic _ U

end Orbit

section FiniteIndex

variable {U V : Subgroup (M ≃ₐ[K] M)}

-- Every element of `U` fixes the fixed field of `U`.
private theorem mem_fixingSubgroup_fixedField (U : Subgroup (M ≃ₐ[K] M)) (u : U) :
    (u : M ≃ₐ[K] M) ∈ (fixedField U).fixingSubgroup :=
  (le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl u.property

-- The stabilizer in `U` of an element of `M^V` contains `V ∩ U`.
private theorem subgroupOf_le_stabilizer {y : M} (hy : y ∈ fixedField V) :
    V.subgroupOf U ≤ stabilizer U y := fun u hu ↦ by
  rw [mem_stabilizer_iff, Subgroup.smul_def, AlgEquiv.smul_def]
  exact (mem_fixedField_iff V y).mp hy u (Subgroup.mem_subgroupOf.mp hu)

/-- **The degree of an element of `M^V` over `M^U` divides `[U : V]`**, since its stabilizer in
`U` contains `V ∩ U`. -/
theorem natDegree_minpoly_fixedField_dvd_relIndex {y : M} (hy : y ∈ fixedField V) :
    (minpoly (fixedField U) y).natDegree ∣ V.relIndex U := by
  rw [natDegree_minpoly_fixedField_eq_index_stabilizer]
  exact Subgroup.index_dvd_of_le (subgroupOf_le_stabilizer hy)

/-- If `V ∩ U` has finite index in `U`, every element of `M^V` has a finite `U`-orbit, and so is
integral over `M^U`. -/
theorem finite_orbit_of_mem_fixedField {y : M} (hy : y ∈ fixedField V) (h : V.relIndex U ≠ 0) :
    (orbit U y).Finite := by
  refine Set.finite_of_ncard_ne_zero ?_
  rw [← index_stabilizer]
  exact ne_zero_of_dvd_ne_zero h (Subgroup.index_dvd_of_le (subgroupOf_le_stabilizer hy))

/-- **Fixed fields form separable extensions**: for `V ≤ U`, if `M^V` is integral over `M^U`, then
it is separable over `M^U`, whatever the characteristic. -/
theorem isSeparable_extendScalars_fixedField (hVU : V ≤ U)
    [Algebra.IsIntegral (fixedField U) (extendScalars (fixedField_le hVU))] :
    Algebra.IsSeparable (fixedField U) (extendScalars (fixedField_le hVU)) :=
  ⟨fun y ↦ by
    rw [IsSeparable, minpoly_eq]
    exact isSeparable_fixedField_of_isIntegral
      ((Algebra.IsIntegral.isIntegral y).map (val (extendScalars (fixedField_le hVU))))⟩

-- For `V ≤ U` of finite index, `M^V` is integral over `M^U`.
private theorem isIntegral_extendScalars_fixedField (hVU : V ≤ U) (h : V.relIndex U ≠ 0) :
    Algebra.IsIntegral (fixedField U) (extendScalars (fixedField_le hVU)) :=
  ⟨fun y ↦ by
    rw [← isIntegral_algHom_iff (val _) (val _).injective]
    exact isIntegral_fixedField_of_finite_orbit (finite_orbit_of_mem_fixedField y.property h)⟩

/-- **A subgroup of finite index has a finite fixed field**: if `V ≤ U` has finite index, then
`M^V` is a finite extension of `M^U`. -/
theorem finiteDimensional_fixedField_of_relIndex_ne_zero (hVU : V ≤ U) (h : V.relIndex U ≠ 0) :
    FiniteDimensional (fixedField U) (extendScalars (fixedField_le hVU)) := by
  set E := extendScalars (fixedField_le hVU)
  have := isIntegral_extendScalars_fixedField hVU h
  have := isSeparable_extendScalars_fixedField hVU
  -- an infinite separable extension has finite subextensions of arbitrarily large degree, and a
  -- primitive element of one of them would have degree larger than `[U : V]`
  by_contra hfin
  obtain ⟨L, hL, hn⟩ := exists_lt_finrank_of_infinite_dimensional hfin (V.relIndex U)
  have := Algebra.isSeparable_tower_bot_of_isSeparable (fixedField U) L E
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (fixedField U) L
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq _ α).mp hα,
    minpoly_eq, minpoly_eq] at hn
  exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h)
    (natDegree_minpoly_fixedField_dvd_relIndex (α : E).property))

/-- **A subgroup of finite index has a separable fixed field**: if `V ≤ U` has finite index, then
`M^V` is a separable extension of `M^U`. -/
theorem isSeparable_fixedField_of_relIndex_ne_zero (hVU : V ≤ U) (h : V.relIndex U ≠ 0) :
    Algebra.IsSeparable (fixedField U) (extendScalars (fixedField_le hVU)) :=
  have := finiteDimensional_fixedField_of_relIndex_ne_zero hVU h
  isSeparable_extendScalars_fixedField hVU

/-- **The degree of the fixed field of a subgroup of finite index divides the index**: for
`V ≤ U`, the degree `[M^V : M^U]` divides `[U : V]`. If `[U : V]` is infinite the statement says
nothing, since `relIndex` is then `0`. -/
theorem relfinrank_fixedField_dvd_relIndex (hVU : V ≤ U) :
    (fixedField U).relfinrank (fixedField V) ∣ V.relIndex U := by
  rcases eq_or_ne (V.relIndex U) 0 with h | h
  · rw [h]
    exact dvd_zero _
  set E := extendScalars (fixedField_le hVU)
  have := finiteDimensional_fixedField_of_relIndex_ne_zero hVU h
  have := isSeparable_extendScalars_fixedField hVU
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (fixedField U) E
  rw [relfinrank_eq_finrank_of_le (fixedField_le hVU),
    ← (Field.primitive_element_iff_minpoly_natDegree_eq _ α).mp hα, minpoly_eq]
  exact natDegree_minpoly_fixedField_dvd_relIndex α.property

/-- **The degree of the fixed field of a subgroup of finite index is at most the index**: for
`V ≤ U` with `[U : V]` finite, `[M^V : M^U] ≤ [U : V]`. -/
theorem relfinrank_fixedField_le_relIndex (hVU : V ≤ U) (h : V.relIndex U ≠ 0) :
    (fixedField U).relfinrank (fixedField V) ≤ V.relIndex U :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero h) (relfinrank_fixedField_dvd_relIndex hVU)

-- If `M^V` is finite over `M^U` and `V` is closed, a primitive element of `M^V` over `M^U` has
-- stabilizer `V ∩ U` in `U`, so its degree is `[U : V]`.
private theorem relIndex_eq_finrank_of_fixingSubgroup_eq (hVU : V ≤ U)
    (hV : (fixedField V).fixingSubgroup = V)
    [FiniteDimensional (fixedField U) (extendScalars (fixedField_le hVU))] :
    V.relIndex U = Module.finrank (fixedField U) (extendScalars (fixedField_le hVU)) := by
  set E := extendScalars (fixedField_le hVU)
  have := isSeparable_extendScalars_fixedField hVU
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (fixedField U) E
  have hE : (fixedField U)⟮(α : M)⟯ = E := by
    rw [← lift_adjoin_simple, hα, lift_top]
  -- an element of `U` fixing `α` fixes `(fixedField U)⟮α⟯ = M^V`, so lies in the closed `V`
  have hstab : stabilizer U (α : M) = V.subgroupOf U := by
    refine le_antisymm (fun u hu ↦ ?_) (subgroupOf_le_stabilizer α.property)
    set σ := fixingSubgroupEquiv (fixedField U) ⟨u, mem_fixingSubgroup_fixedField U u⟩
    have hσ : σ ∈ ((fixedField U)⟮(α : M)⟯).fixingSubgroup := by
      rw [fixingSubgroup_adjoin_simple, mem_stabilizer_iff, AlgEquiv.smul_def,
        coe_fixingSubgroupEquiv_apply]
      simpa [Subgroup.smul_def, AlgEquiv.smul_def] using hu
    rw [Subgroup.mem_subgroupOf, ← hV, mem_fixingSubgroup_iff]
    intro z hz
    have hzE : z ∈ (fixedField U)⟮(α : M)⟯ := by
      rw [hE, mem_extendScalars]
      exact hz
    simpa [σ] using (mem_fixingSubgroup_iff _ _).mp hσ z hzE
  rw [Subgroup.relIndex, ← hstab, ← natDegree_minpoly_fixedField_eq_index_stabilizer,
    ← minpoly_eq, (Field.primitive_element_iff_minpoly_natDegree_eq _ α).mp hα]

/-- **The degree of the fixed field of a closed subgroup is its index**: if `V ≤ U` and `V` is
the full group of automorphisms fixing `M^V`, then `[M^V : M^U] = [U : V]`. Here `V` may have
infinite index, and then `M^V / M^U` is an infinite extension, so that both sides are `0`. -/
theorem relfinrank_fixedField_eq_relIndex (hVU : V ≤ U) (hV : (fixedField V).fixingSubgroup = V) :
    (fixedField U).relfinrank (fixedField V) = V.relIndex U := by
  rw [relfinrank_eq_finrank_of_le (fixedField_le hVU)]
  by_cases hfin : FiniteDimensional (fixedField U) (extendScalars (fixedField_le hVU))
  · exact (relIndex_eq_finrank_of_fixingSubgroup_eq hVU hV).symm
  · rw [Module.finrank_of_infinite_dimensional hfin, eq_comm]
    by_contra h
    exact hfin (finiteDimensional_fixedField_of_relIndex_ne_zero hVU h)

/-- **The index of the subgroup fixing a larger field is the degree**: for intermediate fields
`E ≤ L` of `M / K` with `M / E` normal and `L / E` separable, not necessarily finite,
`[Gal(M/E) : Gal(M/L)] = [L : E]`. Both sides are `0` if `L / E` is infinite. -/
theorem relIndex_fixingSubgroup_eq_relfinrank {E L : IntermediateField K M} [Normal E M]
    (h : E ≤ L) [Algebra.IsSeparable E (extendScalars h)] :
    L.fixingSubgroup.relIndex E.fixingSubgroup = E.relfinrank L := by
  rw [relIndex_fixingSubgroup_eq_index_extendScalars h,
    ← finrank_eq_fixingSubgroup_index_of_normal, relfinrank_eq_finrank_of_le h]

end FiniteIndex

end IntermediateField
