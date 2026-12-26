/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.LinearAlgebra.Projectivization.PSL.Stabilizer
-- The `ℤ`-rank of a fractional ideal of a number field.
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
-- Non-public: `TauCeti.Gamma0Component.upperRightHom_mem_iff`, the translations at `∞`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Cusp.Stabilizer
-- Non-public: `Matrix.SpecialLinearGroup.toGL_smul_projectivization`, the `SL₂` and `GL₂` actions
-- on `ℙ¹` agree.
import TauCeti.LinearAlgebra.Projectivization.Action
-- Non-public: fractional ideals as additive subgroups, and membership rules for products.
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Translation lattices at the cusps of the component groups `Γ₀(𝔫, 𝔞)`

Let `A` be a domain with fraction field `K`, `𝔫` an ideal of `A` and `𝔞` a fractional ideal. For
`σ ∈ GL₂(K)` the translations of the component group `Γ₀(𝔫, 𝔞)` at the cusp `c = σ ∞` are the
elements `σ !![1, b; 0, 1] σ⁻¹` of `Γ₀(𝔫, 𝔞)`
(`Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_iff_exists_conj`). Writing
`σ !![1, b; 0, 1] σ⁻¹ = 1 + b N` with `N = σ !![0, 1; 0, 0] σ⁻¹`, a nonzero nilpotent matrix, the
membership conditions of `Γ₀(𝔫, 𝔞)` say that the four entries `b N i j` lie in the fractional ideals
`A`, `𝔞⁻¹`, `𝔞𝔫` and `A`; the determinant is `1`. These conditions are `A`-linear in `b`, so the
parameters `b` form an `A`-submodule `translationIdeal 𝔫 𝔞 σ` of `K`. Since some entry of `N` is
nonzero, `b` lies in that entry's inverse times a fractional ideal, so this submodule is a
fractional ideal; it is nonzero for `𝔫 ≠ 0` and `𝔞 ≠ 0`, because a common denominator of the
entries of `N` times a nonzero element of `A ∩ 𝔞⁻¹ ∩ 𝔞𝔫` satisfies all four conditions.

At `∞` itself (`σ = 1`) the translation ideal is `𝔞⁻¹`. Replacing `σ` by `σ g` with `g` upper
triangular, which does not move the cusp, multiplies it by `g₁₁ / g₀₀`, and replacing `σ` by
`γ σ` with `γ ∈ Γ₀(𝔫, 𝔞)`, which moves the cusp within its orbit, does not change it. So the
translation ideal of a cusp of `Γ₀(𝔫, 𝔞)` is determined up to multiplication by `Kˣ`.

For the ring of integers of a number field `K` a nonzero fractional ideal is a free `ℤ`-module of
rank `[K : ℚ]`. Hence for nonzero `𝔫` and `𝔞` the translations of `Γ₀(𝔫, 𝔞)` at every cusp form a
free abelian group of rank `[K : ℚ]`: for an imaginary quadratic field, a rank-two lattice at
every cusp, as at `∞`, where it is `𝔞⁻¹`.

## Main definitions

* `TauCeti.Gamma0Component.translationIdeal 𝔫 𝔞 σ`: the fractional ideal of `b ∈ K` with
  `σ !![1, b; 0, 1] σ⁻¹ ∈ Γ₀(𝔫, 𝔞)`.
* `TauCeti.Gamma0Component.translationIdealEquiv`: for `σ ∞ = c`, the isomorphism from the
  translation ideal to the translations of `Γ₀(𝔫, 𝔞)` at `c`.

## Main results

* `TauCeti.Gamma0Component.mem_translationIdeal_iff`: the defining property.
* `TauCeti.Gamma0Component.toAddSubgroup_translationIdeal`: the translation ideal is the group
  of strict periods `Subgroup.strictPeriods` of `σ⁻¹ Γ₀(𝔫, 𝔞) σ`.
* `TauCeti.Gamma0Component.translationIdeal_one`: at `∞` the translation ideal is `𝔞⁻¹`.
* `TauCeti.Gamma0Component.translationIdeal_mul_of_upperTriangular` and
  `TauCeti.Gamma0Component.translationIdeal_mul_left`: the dependence on `σ`.
* `TauCeti.Gamma0Component.translationIdeal_ne_zero`: for `𝔫 ≠ 0` and `𝔞 ≠ 0` the translation
  ideal is nonzero.
* `TauCeti.Gamma0Component.nonempty_mulEquiv_map_toGL_lineStab_subgroupOf`: over the ring of
  integers of a number field `K`, for `𝔫 ≠ 0` and `𝔞 ≠ 0`, the translations of `Γ₀(𝔫, 𝔞)` at every
  cusp form a free abelian group of rank `[K : ℚ]`.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups acting on hyperbolic space*, Springer, 1998,
  Chapter 7, §2.
* J. Bygott, *Modular forms and modular symbols over imaginary quadratic fields*, PhD thesis,
  University of Exeter, 1998.
-/

public section

open Matrix FractionalIdeal Projectivization
open scoped LinearAlgebra.Projectivization nonZeroDivisors Pointwise
open Matrix.SpecialLinearGroup (lineStab toGL)
open Matrix.GeneralLinearGroup (upperRightHom)

namespace TauCeti.Gamma0Component

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-! ### Membership of a conjugated translation -/

/-- The fractional ideals in which the entries of an element of `Γ₀(𝔫, 𝔞)` lie: `A`, `𝔞⁻¹`,
`𝔞𝔫` and `A`. -/
private noncomputable def entryIdeal (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) :
    Fin 2 → Fin 2 → FractionalIdeal A⁰ K :=
  ![![1, 𝔞⁻¹], ![𝔞 * 𝔫, 1]]

/-- The nilpotent matrix `σ !![0, 1; 0, 0] σ⁻¹`, so that `σ !![1, b; 0, 1] σ⁻¹ = 1 + b N`. -/
private noncomputable def nilp (σ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (σ : Matrix (Fin 2) (Fin 2) K) * single 0 1 1 * ((σ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)

omit [IsDomain A] [Algebra A K] [IsFractionRing A K] in
private theorem coe_conj_upperRightHom (σ : GL (Fin 2) K) (b : K) :
    ((σ * upperRightHom b * σ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 + b • nilp σ := by
  have h : ((upperRightHom b : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      1 + b • single 0 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Units.val_mul, Units.val_mul, h, mul_add, add_mul, mul_one, Units.mul_inv, nilp,
    Matrix.mul_smul, Matrix.smul_mul]

omit [IsDomain A] [Algebra A K] [IsFractionRing A K] in
private theorem nilp_ne_zero (σ : GL (Fin 2) K) : nilp σ ≠ 0 := by
  intro h
  have h' : ((σ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * nilp σ * (σ : Matrix _ _ K) =
      single 0 1 1 := by
    simp only [nilp, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  rw [h, Matrix.mul_zero, Matrix.zero_mul] at h'
  simpa using congrFun (congrFun h' 0) 1

/-- A conjugated translation `σ !![1, b; 0, 1] σ⁻¹ = 1 + b N` lies in `Γ₀(𝔫, 𝔞)` iff each entry
`b N i j` lies in the corresponding fractional ideal; its determinant is `1`. -/
private theorem conj_upperRightHom_mem_iff {𝔫 : Ideal A} {𝔞 : FractionalIdeal A⁰ K}
    {σ : GL (Fin 2) K} {b : K} :
    σ * upperRightHom b * σ⁻¹ ∈ Gamma0Component 𝔫 𝔞 ↔
      ∀ i j, b * nilp σ i j ∈ entryIdeal 𝔫 𝔞 i j := by
  have hdet : ((σ * upperRightHom b * σ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv,
      det_one, one_mul]
    simp [det_fin_two]
  have h1 : (1 : K) ∈ (1 : FractionalIdeal A⁰ K) := one_mem_one _
  rw [mem_iff, hdet, coe_conj_upperRightHom]
  simp only [Fin.forall_fin_two, entryIdeal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    one_apply_eq, one_apply_ne zero_ne_one, one_apply_ne one_ne_zero, zero_add,
    add_mem_cancel_left h1, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨h00, h11, h01, h10, _⟩ ↦ ⟨⟨h00, h01⟩, h10, h11⟩,
    fun ⟨⟨h00, h01⟩, h10, h11⟩ ↦ ⟨h00, h11, h01, h10, 1, by simp⟩⟩

/-! ### The translation ideal -/

/-- The parameters `b` of the conjugated translations in `Γ₀(𝔫, 𝔞)`, as the `A`-submodule of the
`b` such that each entry `b N i j` of `σ !![1, b; 0, 1] σ⁻¹ - 1` lies in its fractional ideal. -/
private noncomputable def translationSubmodule (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K)
    (σ : GL (Fin 2) K) : Submodule A K :=
  ⨅ i, ⨅ j, (entryIdeal 𝔫 𝔞 i j : Submodule A K).comap (LinearMap.mulRight A (nilp σ i j))

private theorem mem_translationSubmodule_iff_entries {𝔫 : Ideal A} {𝔞 : FractionalIdeal A⁰ K}
    {σ : GL (Fin 2) K} {b : K} :
    b ∈ translationSubmodule 𝔫 𝔞 σ ↔ ∀ i j, b * nilp σ i j ∈ entryIdeal 𝔫 𝔞 i j := by
  simp only [translationSubmodule, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mulRight_apply, mem_coeToSubmodule]

private theorem mem_translationSubmodule_iff {𝔫 : Ideal A} {𝔞 : FractionalIdeal A⁰ K}
    {σ : GL (Fin 2) K} {b : K} :
    b ∈ translationSubmodule 𝔫 𝔞 σ ↔ σ * upperRightHom b * σ⁻¹ ∈ Gamma0Component 𝔫 𝔞 :=
  mem_translationSubmodule_iff_entries.trans conj_upperRightHom_mem_iff.symm

/-- The parameters lie in the fractional ideal `n⁻¹ J` cut out by any nonzero entry `n` of `N`. -/
private theorem isFractional_translationSubmodule (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K)
    (σ : GL (Fin 2) K) : IsFractional A⁰ (translationSubmodule 𝔫 𝔞 σ) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, nilp σ i j ≠ 0 := by
    by_contra! h
    exact nilp_ne_zero σ (Matrix.ext h)
  refine isFractional_of_le (J := spanSingleton A⁰ (nilp σ i j)⁻¹ * entryIdeal 𝔫 𝔞 i j)
    fun b hb ↦ mem_singleton_mul.mpr ⟨_, mem_translationSubmodule_iff_entries.mp hb i j, by
      field_simp⟩

variable (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (σ : GL (Fin 2) K)

/-- The **translation ideal** of `Γ₀(𝔫, 𝔞)` at the cusp `σ ∞`: the fractional ideal of the `b ∈ K`
with `σ !![1, b; 0, 1] σ⁻¹ ∈ Γ₀(𝔫, 𝔞)`. It parametrizes the translations of `Γ₀(𝔫, 𝔞)` at `σ ∞`
(`TauCeti.Gamma0Component.translationIdealEquiv`). -/
noncomputable def translationIdeal : FractionalIdeal A⁰ K :=
  ⟨translationSubmodule 𝔫 𝔞 σ, isFractional_translationSubmodule 𝔫 𝔞 σ⟩

variable {𝔫 𝔞 σ}

@[simp]
theorem mem_translationIdeal_iff {b : K} :
    b ∈ translationIdeal 𝔫 𝔞 σ ↔ σ * upperRightHom b * σ⁻¹ ∈ Gamma0Component 𝔫 𝔞 :=
  mem_translationSubmodule_iff

/-- The translation ideal at `σ ∞` is the group of strict periods of the conjugate
`σ⁻¹ Γ₀(𝔫, 𝔞) σ`. -/
theorem toAddSubgroup_translationIdeal :
    (translationIdeal 𝔫 𝔞 σ : Submodule A K).toAddSubgroup =
      ((ConjAct.toConjAct σ)⁻¹ • Gamma0Component 𝔫 𝔞).strictPeriods := by
  ext b
  rw [Submodule.mem_toAddSubgroup, mem_coeToSubmodule, mem_translationIdeal_iff,
    Subgroup.mem_strictPeriods_conjAct_inv_iff]

variable (𝔫 𝔞) in
/-- **The translation ideal at `∞` is `𝔞⁻¹`**. -/
@[simp]
theorem translationIdeal_one : translationIdeal 𝔫 𝔞 1 = 𝔞⁻¹ := by
  ext b
  rw [mem_translationIdeal_iff, inv_one, mul_one, one_mul, upperRightHom_mem_iff]

/-- Replacing `σ` by `σ g` for an upper triangular `g`, which fixes `∞` and so does not move the
cusp `σ ∞`, multiplies the translation ideal by `g₁₁ / g₀₀`. -/
theorem translationIdeal_mul_of_upperTriangular {g : GL (Fin 2) K} (hg : g 1 0 = 0) :
    translationIdeal 𝔫 𝔞 (σ * g) = spanSingleton A⁰ (g 1 1 / g 0 0) * translationIdeal 𝔫 𝔞 σ := by
  have ha := g.a_ne_zero_of_c_eq_zero hg
  have hd := g.d_ne_zero_of_c_eq_zero hg
  ext b
  have key : σ * g * upperRightHom b * (σ * g)⁻¹ = σ * (g * upperRightHom b * g⁻¹) * σ⁻¹ := by
    group
  rw [mem_singleton_mul, mem_translationIdeal_iff, key,
    GeneralLinearGroup.upperRightHom_conj_of_upperTriangular hg]
  constructor
  · exact fun h ↦ ⟨_, mem_translationIdeal_iff.mpr h, by field_simp⟩
  · rintro ⟨z, hz, rfl⟩
    convert mem_translationIdeal_iff.mp hz using 4
    field_simp

/-- Replacing `σ` by `γ σ` for `γ ∈ Γ₀(𝔫, 𝔞)`, which moves the cusp `σ ∞` within its orbit, does
not change the translation ideal. -/
theorem translationIdeal_mul_left {γ : GL (Fin 2) K} (hγ : γ ∈ Gamma0Component 𝔫 𝔞) :
    translationIdeal 𝔫 𝔞 (γ * σ) = translationIdeal 𝔫 𝔞 σ := by
  ext b
  have key : γ * σ * upperRightHom b * (γ * σ)⁻¹ = γ * (σ * upperRightHom b * σ⁻¹) * γ⁻¹ := by
    group
  rw [mem_translationIdeal_iff, mem_translationIdeal_iff, key,
    Subgroup.mul_mem_cancel_right _ (inv_mem hγ), Subgroup.mul_mem_cancel_left _ hγ]

/-- **The translation ideal is nonzero** for `𝔫 ≠ 0` and `𝔞 ≠ 0`. -/
theorem translationIdeal_ne_zero (h𝔫 : 𝔫 ≠ ⊥) (h𝔞 : 𝔞 ≠ 0) : translationIdeal 𝔫 𝔞 σ ≠ 0 := by
  -- Nonzero elements of `A` lying in `𝔞⁻¹` and in `𝔞𝔫`; their product lies in every entry ideal.
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s : A, s ≠ 0 ∧ algebraMap A K s ∈ 𝔞⁻¹ :=
    ⟨𝔞.den, nonZeroDivisors.ne_zero 𝔞.den.prop, den_mem_inv h𝔞⟩
  obtain ⟨s₂, hs₂, hs₂'⟩ :=
    exists_ne_zero_mem_isInteger (mul_ne_zero h𝔞 (coeIdeal_ne_zero.mpr h𝔫) : 𝔞 * 𝔫 ≠ 0)
  have hs : ∀ i j, algebraMap A K (s₁ * s₂) ∈ entryIdeal 𝔫 𝔞 i j := by
    have h1 : algebraMap A K s₁ * algebraMap A K s₂ ∈ (1 : FractionalIdeal A⁰ K) := by
      rw [← map_mul]
      exact coe_mem_one _ _
    simp only [Fin.forall_fin_two, entryIdeal, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul]
    exact ⟨⟨h1, mul_mem_of_mem_one_right hs₁' (coe_mem_one _ _)⟩,
      mul_mem_of_mem_one_left (coe_mem_one _ _) hs₂', h1⟩
  -- A common denominator `r` of the entries of `N`.
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples A⁰ Finset.univ
    (fun p : Fin 2 × Fin 2 ↦ nilp σ p.1 p.2)
  refine coeToSubmodule_ne_bot.mp <| (Submodule.ne_bot_iff _).mpr
    ⟨algebraMap A K (r * (s₁ * s₂)), ?_, ?_⟩
  · refine mem_translationSubmodule_iff_entries.mpr fun i j ↦ ?_
    obtain ⟨t, ht⟩ := hr (i, j) (Finset.mem_univ _)
    have h : algebraMap A K (r * (s₁ * s₂)) * nilp σ i j =
        algebraMap A K t * algebraMap A K (s₁ * s₂) := by
      rw [ht, Algebra.smul_def, map_mul]
      ring
    rw [h]
    exact mul_mem_of_mem_one_left (coe_mem_one _ _) (hs i j)
  · exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mul_mem r.property (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hs₁ hs₂))))

/-! ### The translations at a cusp -/

variable (𝔫 𝔞) in
/-- **The translations of `Γ₀(𝔫, 𝔞)` at `c = σ ∞`** are isomorphic to the translation ideal: `b`
corresponds to the translation `σ !![1, b; 0, 1] σ⁻¹`. -/
noncomputable def translationIdealEquiv {c : ℙ K (Fin 2 → K)}
    (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) :
    Multiplicative (translationIdeal 𝔫 𝔞 σ) ≃*
      ((lineStab c.submodule).map toGL).subgroupOf (Gamma0Component 𝔫 𝔞) :=
  (AddEquiv.toMultiplicative
    { toFun b := ⟨b, Subgroup.mem_strictPeriods_conjAct_inv_iff.mpr
        (mem_translationIdeal_iff.mp b.property)⟩
      invFun b := ⟨b, mem_translationIdeal_iff.mpr
        (Subgroup.mem_strictPeriods_conjAct_inv_iff.mp b.property)⟩
      map_add' _ _ := rfl }).trans
    (Subgroup.strictPeriodsConjEquiv _ σ hσ)

@[simp]
theorem coe_translationIdealEquiv_apply {c : ℙ K (Fin 2 → K)}
    (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (b : Multiplicative (translationIdeal 𝔫 𝔞 σ)) :
    ((translationIdealEquiv 𝔫 𝔞 hσ b : Gamma0Component 𝔫 𝔞) : GL (Fin 2) K) =
      σ * upperRightHom (b.toAdd : K) * σ⁻¹ := by
  rw [translationIdealEquiv, MulEquiv.trans_apply, Subgroup.coe_strictPeriodsConjEquiv_apply]
  rfl

/-! ### Rank over the integers of a number field -/

open NumberField in
/-- **The translation lattice at every cusp has rank `[K : ℚ]`**: over the ring of integers of a
number field `K`, for nonzero `𝔫` and `𝔞`, the translations of `Γ₀(𝔫, 𝔞)` at any point `c` of
`ℙ¹(K)` form a free abelian group of rank `[K : ℚ]`. For an imaginary quadratic field this is a
rank-two lattice. -/
theorem nonempty_mulEquiv_map_toGL_lineStab_subgroupOf {K : Type*} [Field K] [NumberField K]
    {𝔫 : Ideal (𝓞 K)} (h𝔫 : 𝔫 ≠ ⊥) {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h𝔞 : 𝔞 ≠ 0)
    (c : ℙ K (Fin 2 → K)) :
    Nonempty (((lineStab c.submodule).map toGL).subgroupOf (Gamma0Component 𝔫 𝔞) ≃*
      Multiplicative (Fin (Module.finrank ℚ K) → ℤ)) := by
  obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (SpecialLinearGroup (Fin 2) K)
    (mk K ![(1 : K), 0] (by simp)) c
  set σ : GL (Fin 2) K := toGL τ
  have hσ : σ • mk K ![(1 : K), 0] (by simp) = c :=
    (SpecialLinearGroup.toGL_smul_projectivization τ _).trans hτ
  have hI := translationIdeal_ne_zero (σ := σ) h𝔫 h𝔞
  have hrank : Module.finrank ℤ (translationIdeal 𝔫 𝔞 σ) = Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank]
    exact fractionalIdeal_rank K (Units.mk0 _ hI)
  exact ⟨(translationIdealEquiv 𝔫 𝔞 hσ).symm.trans
    (Module.finBasisOfFinrankEq ℤ _ hrank).equivFun.toAddEquiv.toMultiplicative⟩

end TauCeti.Gamma0Component
