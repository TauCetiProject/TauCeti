/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.LinearAlgebra.Projectivization.PSL.Stabilizer
public import TauCeti.NumberTheory.ModularForms.Cusps.DiagonalRatio
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
-- Non-public: `TauCeti.GL2Borel.stabilizer_mk_infty` identifies the stabilizer of `∞` with the
-- Borel subgroup, and `TauCeti.gl2WeylElement_smul_mk_infty` carries `∞` to `0`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
-- Non-public: `IsIntegrallyClosedIn.exists_algebraMap_eq_of_add_eq_of_mul_eq` shows that the
-- diagonal entries of a conjugate lie in `A`.
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
-- Non-public: fractional ideals as additive subgroups.
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Cusp stabilizers of the component groups `Γ₀(𝔫, 𝔞)`

Let `A` be a domain with fraction field `K`, `𝔫` an ideal of `A` and `𝔞` a fractional ideal. The
cusps of a subgroup `Γ ≤ GL₂(K)` are its orbits on `ℙ¹(K)`, and the stabilizer `Γ_c` of a cusp `c`
contains the translations of `Γ` at `c`: the elements of `Γ` in the translation subgroup at `c`,
the image in `GL₂(K)` of Mathlib's unipotent radical `Matrix.SpecialLinearGroup.lineStab` of the
line `c`, which is the conjugate `σ N(K) σ⁻¹` of the upper unipotent group `N(K)` by any `σ` with
`σ ∞ = c`.

At `∞ = [1 : 0]` everything is explicit for the component group `Γ₀(𝔫, 𝔞)`
(`TauCeti.Gamma0Component`): its stabilizer consists of the matrices `!![a, b; 0, d]` with
`a, d ∈ Aˣ` and `b ∈ 𝔞⁻¹`, its translations are the `!![1, b; 0, 1]` with `b ∈ 𝔞⁻¹`, so the
translation lattice at `∞` is `𝔞⁻¹`, and the diagonal identifies the quotient of the stabilizer by
the translations with `Aˣ × Aˣ`, so that the translations have index `#Aˣ²`.

At an arbitrary cusp `c = σ ∞` the diagonal `Subgroup.cuspDiag Γ c` of `σ⁻¹ γ σ` still embeds `Γ_c`
modulo its translations into `Kˣ × Kˣ`. For `γ` in `Γ₀(𝔫, 𝔞)` the two diagonal entries have sum
`tr γ ∈ A` and product `det γ ∈ Aˣ`, so they are integral over `A`; when `A` is integrally closed
they are units of `A`. Hence for every subgroup `Γ` of a component group the index of the
translations in `Γ_c` divides `#Aˣ²`, and it is finite when `Aˣ` is. Likewise the diagonal ratio
`Subgroup.cuspDiagRatio Γ c`, by which `Γ_c` rotates its translations, takes values in the units of
`A`, a finite group when `Aˣ` is finite. At the cusps `∞` and `0` of `Γ₀(𝔫, 𝔞)` itself every unit
occurs, through the diagonal matrices `!![u, 0; 0, 1]`.

For the ring of integers of an imaginary quadratic field the unit group is finite, so for the
Bianchi groups and their subgroups the translations have finite index in every cusp stabilizer;
this is what lets one test cuspidality of cohomology classes on the translation subgroups alone.

## Main results

* `TauCeti.Gamma0Component.upperRightHom_mem_iff`: the translation `!![1, b; 0, 1]` lies in
  `Γ₀(𝔫, 𝔞)` iff `b ∈ 𝔞⁻¹`.
* `TauCeti.Gamma0Component.mem_stabilizer_infty_iff`: the stabilizer of `∞` in `Γ₀(𝔫, 𝔞)` is
  `{!![a, b; 0, d] : a, d ∈ Aˣ, b ∈ 𝔞⁻¹}`.
* `TauCeti.Gamma0Component.range_cuspDiag_infty` and
  `TauCeti.Gamma0Component.range_cuspDiag_zero`: the diagonals at `∞` and at `0` take exactly the
  values in `Aˣ × Aˣ`.
* `TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_infty`: the translations have index
  `#Aˣ²` in the stabilizer of `∞`.
* `TauCeti.Gamma0Component.range_cuspDiag_le` and
  `TauCeti.Gamma0Component.range_cuspDiagRatio_le`: for `A` integrally closed and `Γ` a subgroup
  of `Γ₀(𝔫, 𝔞)`, the diagonal entries and the diagonal ratio at any cusp are units of `A`.
* `TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_dvd`: for `A` integrally closed and `Γ`
  a subgroup of `Γ₀(𝔫, 𝔞)`, the index of the translations in the stabilizer of any cusp divides
  `#Aˣ²`.
* `TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_ne_zero`: that index is finite when `Aˣ`
  is finite.
* `TauCeti.Gamma0Component.finite_range_cuspDiagRatio`: the diagonal ratios at a cusp form a finite
  group when `Aˣ` is finite.
* `TauCeti.Gamma0Component.range_cuspDiagRatio_infty` and
  `TauCeti.Gamma0Component.range_cuspDiagRatio_zero`: at `∞` and at `0` the diagonal ratios of
  `Γ₀(𝔫, 𝔞)` are exactly the units of `A`.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups acting on hyperbolic space*, Springer, 1998,
  Chapter 7, §2.
* J. Bygott, *Modular forms and modular symbols over imaginary quadratic fields*, PhD thesis,
  University of Exeter, 1998.
-/

public section

open Matrix MulAction FractionalIdeal Projectivization
open scoped LinearAlgebra.Projectivization nonZeroDivisors Pointwise
open Matrix.SpecialLinearGroup (lineStab toGL)

namespace TauCeti.Gamma0Component

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {𝔫 : Ideal A} {𝔞 : FractionalIdeal A⁰ K}

/-! ### The cusp `∞` -/

/-- **The translation lattice at `∞` is `𝔞⁻¹`**: the translation `!![1, b; 0, 1]` lies in
`Γ₀(𝔫, 𝔞)` iff `b ∈ 𝔞⁻¹`. -/
theorem upperRightHom_mem_iff {b : K} :
    GeneralLinearGroup.upperRightHom b ∈ Gamma0Component 𝔫 𝔞 ↔ b ∈ 𝔞⁻¹ := by
  refine ⟨fun h ↦ by simpa using (mem_iff.mp h).2.2.1,
    fun h ↦ mem_iff.mpr ⟨?_, ?_, by simpa using h, ?_, 1, ?_⟩⟩ <;>
    simp [det_fin_two]

omit [IsDomain A] in
/-- If the images of `a, d ∈ A` multiply to the image of a unit of `A`, then `a` and `d` are
units. -/
private theorem isUnit_of_algebraMap_mul_eq {a d : A} {u : Aˣ}
    (h : algebraMap A K a * algebraMap A K d = algebraMap A K u) : IsUnit a ∧ IsUnit d := by
  have had : IsUnit (a * d) := by
    convert u.isUnit
    exact IsFractionRing.injective A K (by rw [map_mul, h])
  exact ⟨isUnit_of_mul_isUnit_left had, isUnit_of_mul_isUnit_right had⟩

/-- The upper-triangular elements of `Γ₀(𝔫, 𝔞)` are the `!![a, b; 0, d]` with `a, d ∈ Aˣ` and
`b ∈ 𝔞⁻¹`. -/
private theorem mem_inf_GL2Borel_iff {γ : GL (Fin 2) K} :
    γ ∈ Gamma0Component 𝔫 𝔞 ⊓ GL2Borel K ↔ ∃ a d : Aˣ, ∃ b ∈ 𝔞⁻¹,
      GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom a)
        (Units.map (algebraMap A K).toMonoidHom d) b = γ := by
  constructor
  · rintro ⟨hγ, hB⟩
    obtain ⟨h00, h11, h01, -, u, hu⟩ := mem_iff.mp hγ
    have h10 := GL2Borel.mem_iff.mp hB
    obtain ⟨a, ha⟩ := (mem_one_iff A⁰).mp h00
    obtain ⟨d, hd⟩ := (mem_one_iff A⁰).mp h11
    -- The diagonal entries multiply to the unit determinant, so both are units.
    obtain ⟨ha', hd'⟩ := isUnit_of_algebraMap_mul_eq (a := a) (d := d) (u := u)
      (by rw [ha, hd, hu, det_fin_two, h10, mul_zero, sub_zero])
    refine ⟨ha'.unit, hd'.unit, _, h01, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hd, h10]
  · rintro ⟨a, d, b, hb, rfl⟩
    refine ⟨mem_iff.mpr ⟨?_, ?_, by simpa using hb, ?_, a * d, ?_⟩, GL2Borel.mk_mem _ _ _⟩ <;>
      simp [det_fin_two]

/-- **The stabilizer of `∞` in `Γ₀(𝔫, 𝔞)`** consists of the matrices `!![a, b; 0, d]` with
`a, d ∈ Aˣ` and `b ∈ 𝔞⁻¹`. -/
theorem mem_stabilizer_infty_iff {γ : Gamma0Component 𝔫 𝔞} :
    γ ∈ stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(1 : K), 0] (by simp)) ↔ ∃ a d : Aˣ, ∃ b ∈ 𝔞⁻¹,
      GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom a)
        (Units.map (algebraMap A K).toMonoidHom d) b = γ := by
  rw [← stabilizer_subgroupOf, Subgroup.mem_subgroupOf, GL2Borel.stabilizer_mk_infty,
    ← mem_inf_GL2Borel_iff]
  exact ⟨fun h ↦ ⟨γ.property, h⟩, fun h ↦ h.2⟩

/-! ### The diagonal of a cusp stabilizer -/

omit [IsDomain A] in
/-- The pairs of units of `A`, as a subgroup of `Kˣ × Kˣ`, have `#Aˣ²` elements. -/
private theorem natCard_range_prodMap_unitsMap :
    Nat.card ((Units.map (algebraMap A K).toMonoidHom).prodMap
      (Units.map (algebraMap A K).toMonoidHom)).range = Nat.card Aˣ ^ 2 := by
  have hinj := Units.map_injective (f := (algebraMap A K).toMonoidHom)
    (IsFractionRing.injective A K)
  rw [Nat.card_congr (MonoidHom.ofInjective (f := (Units.map (algebraMap A K).toMonoidHom).prodMap
    (Units.map (algebraMap A K).toMonoidHom)) (by
      rw [MonoidHom.coe_prodMap]; exact hinj.prodMap hinj)).toEquiv.symm, Nat.card_prod, sq]

/-- **The diagonal of a cusp stabilizer is integral**: for a subgroup `Γ` of `Γ₀(𝔫, 𝔞)` and `A`
integrally closed, both diagonal entries of an element of `Γ_c` are units of `A`, since they have
sum `tr γ ∈ A` and product `det γ ∈ Aˣ`. -/
theorem range_cuspDiag_le [IsIntegrallyClosed A] {Γ : Subgroup (GL (Fin 2) K)}
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (Γ.cuspDiag c).range ≤ ((Units.map (algebraMap A K).toMonoidHom).prodMap
      (Units.map (algebraMap A K).toMonoidHom)).range := by
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp ‹IsIntegrallyClosed A›
  rintro _ ⟨γ, rfl⟩
  obtain ⟨h00, h11, -, -, u, hu⟩ := mem_iff.mp (hΓ (γ : Γ).property)
  obtain ⟨t, ht⟩ := (mem_one_iff A⁰).mp (add_mem h00 h11)
  set x : K := ((Γ.cuspDiag c γ).1 : K)
  set y : K := ((Γ.cuspDiag c γ).2 : K)
  have hs : x + y = algebraMap A K t := by
    rw [Subgroup.cuspDiag_fst_val_add_snd_val, trace_fin_two, ht]
  have hp : x * y = algebraMap A K u := by
    rw [← Units.val_mul, Subgroup.cuspDiag_fst_mul_snd, GeneralLinearGroup.val_det_apply, hu]
  -- The diagonal entries are roots of `X ^ 2 - t X + u`, so they lie in `A`, and are units there.
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_add_eq_of_mul_eq hs hp
  obtain ⟨d, hd⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_add_eq_of_mul_eq
    ((add_comm y x).trans hs) ((mul_comm y x).trans hp)
  obtain ⟨ha', hd'⟩ := isUnit_of_algebraMap_mul_eq (a := a) (d := d) (u := u)
    (by rw [ha, hd, hp])
  exact ⟨(ha'.unit, hd'.unit),
    Prod.ext (Units.ext (by simpa using ha)) (Units.ext (by simpa using hd))⟩

/-- **The diagonal at `∞`** of `Γ₀(𝔫, 𝔞)` takes every value in `Aˣ × Aˣ`, and no others: the
diagonal of `!![a, b; 0, d]` is `(a, d)`. -/
theorem range_cuspDiag_infty :
    ((Gamma0Component 𝔫 𝔞).cuspDiag (mk K ![(1 : K), 0] (by simp))).range =
      ((Units.map (algebraMap A K).toMonoidHom).prodMap
        (Units.map (algebraMap A K).toMonoidHom)).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    obtain ⟨a, d, b, -, hγ⟩ := mem_stabilizer_infty_iff.mp γ.property
    refine ⟨(a, d), Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · simp [Subgroup.cuspDiag_fst_val (one_smul _ _), ← hγ]
    · simp [Subgroup.cuspDiag_snd_val (one_smul _ _), ← hγ]
  · rintro _ ⟨⟨a, d⟩, rfl⟩
    have hmem : GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom a)
        (Units.map (algebraMap A K).toMonoidHom d) 0 ∈ Gamma0Component 𝔫 𝔞 :=
      (mem_inf_GL2Borel_iff.mpr ⟨a, d, 0, FractionalIdeal.zero_mem _, rfl⟩).1
    refine ⟨⟨⟨_, hmem⟩, mem_stabilizer_infty_iff.mpr
      ⟨a, d, 0, FractionalIdeal.zero_mem _, rfl⟩⟩, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · simp [Subgroup.cuspDiag_fst_val (one_smul _ _)]
    · simp [Subgroup.cuspDiag_snd_val (one_smul _ _)]

/-- **The diagonal at `0`** of `Γ₀(𝔫, 𝔞)` takes every value in `Aˣ × Aˣ`, and no others:
conjugating by the Weyl element, the diagonal at `0 = [0 : 1]` of `γ` is `(γ₁₁, γ₀₀)`. -/
theorem range_cuspDiag_zero :
    ((Gamma0Component 𝔫 𝔞).cuspDiag (mk K ![(0 : K), 1] (by simp))).range =
      ((Units.map (algebraMap A K).toMonoidHom).prodMap
        (Units.map (algebraMap A K).toMonoidHom)).range := by
  -- Conjugating by the Weyl element swaps the diagonal entries.
  have h1 (γ : stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(0 : K), 1] (by simp))) :
      (((Gamma0Component 𝔫 𝔞).cuspDiag _ γ).1 : K) =
        ((γ : Gamma0Component 𝔫 𝔞) : GL (Fin 2) K) 1 1 := by
    rw [Subgroup.cuspDiag_fst_val gl2WeylElement_smul_mk_infty]
    simp [gl2WeylElement_inv, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have h2 (γ : stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(0 : K), 1] (by simp))) :
      (((Gamma0Component 𝔫 𝔞).cuspDiag _ γ).2 : K) =
        ((γ : Gamma0Component 𝔫 𝔞) : GL (Fin 2) K) 0 0 := by
    rw [Subgroup.cuspDiag_snd_val gl2WeylElement_smul_mk_infty]
    simp [gl2WeylElement_inv, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    -- The diagonal entries `a, d` of `γ` lie in `A`, with `a d = det γ ∈ Aˣ`.
    obtain ⟨h00, h11, -, -, u, hu⟩ := mem_iff.mp (γ : Gamma0Component 𝔫 𝔞).property
    obtain ⟨a, ha⟩ := (mem_one_iff A⁰).mp h00
    obtain ⟨d, hd⟩ := (mem_one_iff A⁰).mp h11
    obtain ⟨ha', hd'⟩ := isUnit_of_algebraMap_mul_eq (a := a) (d := d) (u := u) (by
      rw [ha, hd, ← h1, ← h2, mul_comm, ← Units.val_mul, Subgroup.cuspDiag_fst_mul_snd,
        GeneralLinearGroup.val_det_apply, hu])
    refine ⟨(hd'.unit, ha'.unit), Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · simp [h1, hd]
    · simp [h2, ha]
  · rintro _ ⟨⟨a, d⟩, rfl⟩
    have hmem : GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom d)
        (Units.map (algebraMap A K).toMonoidHom a) 0 ∈ Gamma0Component 𝔫 𝔞 :=
      (mem_inf_GL2Borel_iff.mpr ⟨d, a, 0, FractionalIdeal.zero_mem _, rfl⟩).1
    have hfix : GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom d)
        (Units.map (algebraMap A K).toMonoidHom a) 0 • mk K ![(0 : K), 1] (by simp) =
          mk K ![(0 : K), 1] (by simp) := by
      rw [smul_mk, mk_eq_mk_iff']
      refine ⟨(Units.map (algebraMap A K).toMonoidHom a : K), ?_⟩
      ext i
      fin_cases i <;> simp [GeneralLinearGroup.fin_two_smul]
    refine ⟨⟨⟨_, hmem⟩, hfix⟩, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · simp [h1]
    · simp [h2]

/-! ### The index of the translations -/

/-- **The translations have index `#Aˣ²` in the stabilizer of `∞`** in `Γ₀(𝔫, 𝔞)`: the diagonal
`!![a, b; 0, d] ↦ (a, d)` identifies the stabilizer modulo the translations with `Aˣ × Aˣ`. Both
sides are `0` when `Aˣ` is infinite. -/
theorem relIndex_map_toGL_lineStab_infty :
    (((lineStab (mk K ![(1 : K), 0] (by simp)).submodule).map toGL).subgroupOf
        (Gamma0Component 𝔫 𝔞)).relIndex
      (stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(1 : K), 0] (by simp))) = Nat.card Aˣ ^ 2 := by
  rw [Subgroup.relIndex_eq_natCard_range_cuspDiag, range_cuspDiag_infty,
    natCard_range_prodMap_unitsMap]

/-- **The translations have index dividing `#Aˣ²` in every cusp stabilizer** of a subgroup `Γ` of
`Γ₀(𝔫, 𝔞)`, for `A` integrally closed: for `σ` with `σ ∞ = c`, the diagonal of `σ⁻¹ γ σ` embeds the
stabilizer of `c` modulo the translations into `Aˣ × Aˣ`. -/
theorem relIndex_map_toGL_lineStab_dvd [IsIntegrallyClosed A] {Γ : Subgroup (GL (Fin 2) K)}
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) ∣
      Nat.card Aˣ ^ 2 := by
  rw [Subgroup.relIndex_eq_natCard_range_cuspDiag, ← natCard_range_prodMap_unitsMap (K := K)]
  exact Subgroup.card_dvd_of_le (range_cuspDiag_le hΓ c)

/-- **The translations have finite index in every cusp stabilizer** of a subgroup of `Γ₀(𝔫, 𝔞)`,
for `A` integrally closed with finitely many units, such as the ring of integers of an imaginary
quadratic field. -/
theorem relIndex_map_toGL_lineStab_ne_zero [IsIntegrallyClosed A] [Finite Aˣ]
    {Γ : Subgroup (GL (Fin 2) K)} (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) ≠ 0 :=
  ne_zero_of_dvd_ne_zero (pow_ne_zero 2 (Nat.card_pos (α := Aˣ)).ne')
    (relIndex_map_toGL_lineStab_dvd hΓ c)

/-! ### The diagonal ratio -/

omit [IsDomain A] [IsFractionRing A K] in
/-- If both diagonal entries are units of `A`, so is the diagonal ratio. -/
private theorem cuspDiagRatio_mem_range {Γ : Subgroup (GL (Fin 2) K)} {c : ℙ K (Fin 2 → K)}
    {γ : stabilizer Γ c} (h : Γ.cuspDiag c γ ∈ ((Units.map (algebraMap A K).toMonoidHom).prodMap
      (Units.map (algebraMap A K).toMonoidHom)).range) :
    Γ.cuspDiagRatio c γ ∈ (Units.map (algebraMap A K).toMonoidHom).range := by
  obtain ⟨⟨a, d⟩, h⟩ := h
  refine ⟨a / d, ?_⟩
  rw [Subgroup.cuspDiagRatio_apply, ← h, MonoidHom.coe_prodMap, Prod.map_fst, Prod.map_snd,
    map_div]

/-- **The diagonal ratio of a cusp stabilizer is a unit of `A`**, for a subgroup of `Γ₀(𝔫, 𝔞)`
and `A` integrally closed. -/
theorem range_cuspDiagRatio_le [IsIntegrallyClosed A] {Γ : Subgroup (GL (Fin 2) K)}
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (Γ.cuspDiagRatio c).range ≤ (Units.map (algebraMap A K).toMonoidHom).range := by
  rintro _ ⟨γ, rfl⟩
  exact cuspDiagRatio_mem_range (range_cuspDiag_le hΓ c ⟨γ, rfl⟩)

/-- **The diagonal ratios at a cusp form a finite group**, for a subgroup of `Γ₀(𝔫, 𝔞)` and `A`
integrally closed with finitely many units. -/
theorem finite_range_cuspDiagRatio [IsIntegrallyClosed A] [Finite Aˣ]
    {Γ : Subgroup (GL (Fin 2) K)} (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    Finite (Γ.cuspDiagRatio c).range :=
  ((Set.finite_range (Units.map (algebraMap A K).toMonoidHom)).subset
    (range_cuspDiagRatio_le hΓ c)).to_subtype

/-- **Every unit of `A` is a diagonal ratio at `∞`** in `Γ₀(𝔫, 𝔞)`, and there are no others,
since the diagonal at `∞` takes exactly the values in `Aˣ × Aˣ`. -/
theorem range_cuspDiagRatio_infty :
    ((Gamma0Component 𝔫 𝔞).cuspDiagRatio (mk K ![(1 : K), 0] (by simp))).range =
      (Units.map (algebraMap A K).toMonoidHom).range :=
  Subgroup.range_cuspDiagRatio_eq_of_range_cuspDiag_eq <| by
    rw [range_cuspDiag_infty, MonoidHom.range_prodMap]

/-- **Every unit of `A` is a diagonal ratio at `0`** in `Γ₀(𝔫, 𝔞)`, and there are no others,
since the diagonal at `0` takes exactly the values in `Aˣ × Aˣ`. -/
theorem range_cuspDiagRatio_zero :
    ((Gamma0Component 𝔫 𝔞).cuspDiagRatio (mk K ![(0 : K), 1] (by simp))).range =
      (Units.map (algebraMap A K).toMonoidHom).range :=
  Subgroup.range_cuspDiagRatio_eq_of_range_cuspDiag_eq <| by
    rw [range_cuspDiag_zero, MonoidHom.range_prodMap]

end TauCeti.Gamma0Component
