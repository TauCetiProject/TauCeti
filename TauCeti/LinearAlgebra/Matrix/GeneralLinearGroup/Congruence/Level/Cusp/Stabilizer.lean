/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.LinearAlgebra.Projectivization.PSL.Stabilizer
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
-- Non-public: `TauCeti.GL2Borel.stabilizer_mk_infty` identifies the stabilizer of `∞` with the
-- Borel subgroup, and `TauCeti.GL2Borel.quotientEquivOnePoint` shows every cusp is a translate of
-- `∞`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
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

At an arbitrary cusp `c = σ ∞` the diagonal of `σ⁻¹ γ σ` still embeds `Γ_c` modulo its translations
into `Kˣ × Kˣ`. For `γ` in `Γ₀(𝔫, 𝔞)` the two diagonal entries have sum `tr γ ∈ A` and product
`det γ ∈ Aˣ`, so they are integral over `A`; when `A` is integrally closed they are units of `A`.
Hence for every subgroup `Γ` of a component group the index of the translations in `Γ_c` divides
`#Aˣ²`, and it is finite when `Aˣ` is. For the ring of integers of an imaginary quadratic field the
unit group is finite, so for the Bianchi groups and their subgroups the translations have finite
index in every cusp stabilizer; this is what lets one test cuspidality of cohomology classes on the
translation subgroups alone.

## Main results

* `TauCeti.Gamma0Component.upperRightHom_mem_iff`: the translation `!![1, b; 0, 1]` lies in
  `Γ₀(𝔫, 𝔞)` iff `b ∈ 𝔞⁻¹`.
* `TauCeti.Gamma0Component.mem_stabilizer_infty_iff`: the stabilizer of `∞` in `Γ₀(𝔫, 𝔞)` is
  `{!![a, b; 0, d] : a, d ∈ Aˣ, b ∈ 𝔞⁻¹}`.
* `TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_infty`: the translations have index
  `#Aˣ²` in the stabilizer of `∞`.
* `TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_dvd`: for `A` integrally closed and `Γ`
  a subgroup of `Γ₀(𝔫, 𝔞)`, the index of the translations in the stabilizer of any cusp divides
  `#Aˣ²`.
* `TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_ne_zero`: that index is finite when `Aˣ`
  is finite.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups acting on hyperbolic space*, Springer, 1998,
  Chapter 7, §2.
* J. Bygott, *Modular forms and modular symbols over imaginary quadratic fields*, PhD thesis,
  University of Exeter, 1998.
-/

public section

open Matrix MulAction FractionalIdeal Projectivization Polynomial
open scoped LinearAlgebra.Projectivization nonZeroDivisors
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
    have had : IsUnit (a * d) := by
      convert u.isUnit
      apply IsFractionRing.injective A K
      rw [map_mul, ha, hd, hu, det_fin_two, h10, mul_zero, sub_zero]
    refine ⟨(isUnit_of_mul_isUnit_left had).unit, (isUnit_of_mul_isUnit_right had).unit, _, h01,
      Units.ext ?_⟩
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

/-- For `σ` carrying `∞` to `c`, the diagonal of the upper-triangular matrix `σ⁻¹ γ σ`, for `γ` in
the stabilizer of `c` in `Γ`. Its kernel is the group of translations of `Γ` at `c`. -/
private noncomputable def diagConj (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) : stabilizer Γ c →* Kˣ × Kˣ :=
  GL2Borel.diag.comp <|
    ((MulAut.conj σ⁻¹).toMonoidHom.comp (Γ.subtype.comp (stabilizer Γ c).subtype)).codRestrict
      (GL2Borel K) fun γ ↦ by
        have hγ : ((γ : Γ) : GL (Fin 2) K) • c = c := mem_stabilizer_iff.mp γ.property
        rw [← GL2Borel.stabilizer_mk_infty, mem_stabilizer_iff]
        simp [mul_smul, hσ, hγ, inv_smul_eq_iff]

private theorem diagConj_fst (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((diagConj Γ c σ hσ γ).1 : K) = (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 0 0 := by
  simp [diagConj]

private theorem diagConj_snd (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((diagConj Γ c σ hσ γ).2 : K) = (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 1 1 := by
  simp [diagConj]

/-- The product of the two diagonal entries is the determinant. -/
private theorem diagConj_fst_mul_snd (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    (diagConj Γ c σ hσ γ).1 * (diagConj Γ c σ hσ γ).2 =
      GeneralLinearGroup.det ((γ : Γ) : GL (Fin 2) K) := by
  rw [diagConj, MonoidHom.comp_apply, ← GL2Borel.det_diag]
  simp [mul_comm]

/-- The sum of the two diagonal entries is the trace. -/
private theorem diagConj_fst_add_snd (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((diagConj Γ c σ hσ γ).1 : K) + (diagConj Γ c σ hσ γ).2 =
      trace (((γ : Γ) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  rw [diagConj_fst, diagConj_snd, ← trace_fin_two, Units.val_mul, Units.val_mul,
    trace_units_conj']

/-- The kernel of `diagConj` is the group of translations of `Γ` at `c`. -/
private theorem ker_diagConj (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) :
    (diagConj Γ c σ hσ).ker =
      (((lineStab c.submodule).map toGL).subgroupOf Γ).subgroupOf (stabilizer Γ c) := by
  subst hσ
  ext γ
  rw [MonoidHom.mem_ker, diagConj, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    GL2Borel.mem_ker_diag_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    SpecialLinearGroup.map_toGL_lineStab_smul, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
    submodule_mk, SpecialLinearGroup.mem_map_toGL_lineStab_infty_iff]
  refine exists_congr fun b ↦ ?_
  rw [Subtype.ext_iff, MonoidHom.codRestrict_apply, GL2Borel.coe_unipotentHom, eq_comm]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]

/-- The index of the translations in a cusp stabilizer is the order of the image of `diagConj`. -/
private theorem relIndex_eq_natCard_range_diagConj (Γ : Subgroup (GL (Fin 2) K))
    (c : ℙ K (Fin 2 → K)) (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) =
      Nat.card (diagConj Γ c σ hσ).range := by
  rw [Subgroup.relIndex, ← ker_diagConj, Subgroup.index_ker]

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

/-- Every point of `ℙ¹(K)` is a translate of `∞ = [1 : 0]`. -/
private theorem exists_smul_mk_infty_eq (c : ℙ K (Fin 2 → K)) :
    ∃ σ : GL (Fin 2) K, σ • mk K ![(1 : K), 0] (by simp) = c := by
  classical
  obtain ⟨q, hq⟩ := (GL2Borel.quotientEquivOnePoint K).surjective
    ((OnePoint.equivProjectivization K).symm c)
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨σ, ?_⟩
  rw [GL2Borel.quotientEquivOnePoint_mk] at hq
  rw [← OnePoint.equivProjectivization_apply_infinity, ← OnePoint.equivProjectivization_smul, hq,
    Equiv.apply_symm_apply]

omit [IsDomain A] in
/-- If `x + y ∈ A` and `x y` is a unit of `A`, with `A` integrally closed, then `x` and `y` are
units of `A`: both are roots of the monic polynomial `X² - (x + y) X + x y` over `A`. -/
private theorem exists_units_of_add_mem_of_mul_eq [IsIntegrallyClosed A] {x y : K}
    (hxy : x + y ∈ (1 : FractionalIdeal A⁰ K)) {u : Aˣ} (hu : x * y = algebraMap A K u) :
    ∃ a d : Aˣ, algebraMap A K a = x ∧ algebraMap A K d = y := by
  obtain ⟨t, ht⟩ := (mem_one_iff A⁰).mp hxy
  have key {z w : K} (h₁ : algebraMap A K t = z + w) (h₂ : z * w = algebraMap A K u) :
      ∃ r : A, algebraMap A K r = z := by
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - C t * X + C (u : A), by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, h₁, ← h₂]
    ring
  obtain ⟨a, ha⟩ := key ht hu
  obtain ⟨d, hd⟩ := key (ht.trans (add_comm x y)) ((mul_comm y x).trans hu)
  have had : IsUnit (a * d) := by
    convert u.isUnit
    exact IsFractionRing.injective A K (by rw [map_mul, ha, hd, hu])
  exact ⟨(isUnit_of_mul_isUnit_left had).unit, (isUnit_of_mul_isUnit_right had).unit, ha, hd⟩

/-- For a subgroup of `Γ₀(𝔫, 𝔞)` and `A` integrally closed, the diagonal entries of `σ⁻¹ γ σ` are
units of `A`: they have sum `tr γ ∈ A` and product `det γ ∈ Aˣ`. -/
private theorem range_diagConj_le [IsIntegrallyClosed A] {Γ : Subgroup (GL (Fin 2) K)}
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) (σ : GL (Fin 2) K)
    (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) :
    (diagConj Γ c σ hσ).range ≤ ((Units.map (algebraMap A K).toMonoidHom).prodMap
      (Units.map (algebraMap A K).toMonoidHom)).range := by
  rintro _ ⟨γ, rfl⟩
  obtain ⟨h00, h11, -, -, u, hu⟩ := mem_iff.mp (hΓ (γ : Γ).property)
  obtain ⟨a, d, ha, hd⟩ := exists_units_of_add_mem_of_mul_eq
    (x := ((diagConj Γ c σ hσ γ).1 : K)) (y := (diagConj Γ c σ hσ γ).2) (u := u)
    (by rw [diagConj_fst_add_snd, trace_fin_two]; exact add_mem h00 h11)
    (by rw [← Units.val_mul, diagConj_fst_mul_snd, GeneralLinearGroup.val_det_apply, hu])
  exact ⟨(a, d), Prod.ext (Units.ext (by simpa using ha)) (Units.ext (by simpa using hd))⟩

/-! ### The index of the translations -/

/-- **The translations have index `#Aˣ²` in the stabilizer of `∞`** in `Γ₀(𝔫, 𝔞)`: the diagonal
`!![a, b; 0, d] ↦ (a, d)` identifies the stabilizer modulo the translations with `Aˣ × Aˣ`. Both
sides are `0` when `Aˣ` is infinite. -/
theorem relIndex_map_toGL_lineStab_infty :
    (((lineStab (mk K ![(1 : K), 0] (by simp)).submodule).map toGL).subgroupOf
        (Gamma0Component 𝔫 𝔞)).relIndex
      (stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(1 : K), 0] (by simp))) = Nat.card Aˣ ^ 2 := by
  have h : (diagConj (Gamma0Component 𝔫 𝔞) _ 1 (one_smul _ _)).range =
      ((Units.map (algebraMap A K).toMonoidHom).prodMap
        (Units.map (algebraMap A K).toMonoidHom)).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨γ, rfl⟩
      obtain ⟨a, d, b, -, hγ⟩ := mem_stabilizer_infty_iff.mp γ.property
      refine ⟨(a, d), Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
      · simp [diagConj_fst, ← hγ]
      · simp [diagConj_snd, ← hγ]
    · rintro _ ⟨⟨a, d⟩, rfl⟩
      have hmem : GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom a)
          (Units.map (algebraMap A K).toMonoidHom d) 0 ∈ Gamma0Component 𝔫 𝔞 :=
        (mem_inf_GL2Borel_iff.mpr ⟨a, d, 0, FractionalIdeal.zero_mem _, rfl⟩).1
      refine ⟨⟨⟨_, hmem⟩, mem_stabilizer_infty_iff.mpr
        ⟨a, d, 0, FractionalIdeal.zero_mem _, rfl⟩⟩, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
      · simp [diagConj_fst]
      · simp [diagConj_snd]
  rw [relIndex_eq_natCard_range_diagConj _ _ 1 (one_smul _ _), h,
    natCard_range_prodMap_unitsMap]

/-- **The translations have index dividing `#Aˣ²` in every cusp stabilizer** of a subgroup `Γ` of
`Γ₀(𝔫, 𝔞)`, for `A` integrally closed: for `σ` with `σ ∞ = c`, the diagonal of `σ⁻¹ γ σ` embeds the
stabilizer of `c` modulo the translations into `Aˣ × Aˣ`. -/
theorem relIndex_map_toGL_lineStab_dvd [IsIntegrallyClosed A] {Γ : Subgroup (GL (Fin 2) K)}
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) ∣
      Nat.card Aˣ ^ 2 := by
  obtain ⟨σ, hσ⟩ := exists_smul_mk_infty_eq c
  rw [relIndex_eq_natCard_range_diagConj Γ c σ hσ, ← natCard_range_prodMap_unitsMap (K := K)]
  exact Subgroup.card_dvd_of_le (range_diagConj_le hΓ c σ hσ)

/-- **The translations have finite index in every cusp stabilizer** of a subgroup of `Γ₀(𝔫, 𝔞)`,
for `A` integrally closed with finitely many units, such as the ring of integers of an imaginary
quadratic field. -/
theorem relIndex_map_toGL_lineStab_ne_zero [IsIntegrallyClosed A] [Finite Aˣ]
    {Γ : Subgroup (GL (Fin 2) K)} (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) ≠ 0 :=
  ne_zero_of_dvd_ne_zero (pow_ne_zero 2 (Nat.card_pos (α := Aˣ)).ne')
    (relIndex_map_toGL_lineStab_dvd hΓ c)

end TauCeti.Gamma0Component
