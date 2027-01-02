/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.LevelArithmetic
public import TauCeti.NumberTheory.Quaternion.Definite
import TauCeti.Algebra.Central.Conjugation
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Quaternion.ModuleTopology

/-!
# The stabilisers of a totally definite quaternion algebra

Let `F` be a totally real number field and let `D = ℍ[F,a,b]` be a totally definite quaternion
algebra, with finite adelic points `D(𝔸ᶠ) = ℍ[𝔸ᶠ,a,b]`. For a compact subgroup `U` of `D(𝔸ᶠ)ˣ` and
a unit `x` of `D(𝔸ᶠ)`, this file proves that the group

`Γ_{x,U} = Dˣ ∩ x U x⁻¹ = TauCeti.QuaternionAlgebra.levelArithmetic x U`

is finite modulo its subgroup `Fˣ ∩ Γ_{x,U} = Fˣ ∩ U` of scalars, and that it is finite if `F = ℚ`.
If `U` is also open, `Γ_{x,U}` is finite exactly when `𝓞 F` has finitely many units. The level `U`
is not assumed to be open in the finiteness statements.

The elements of `D` with bounded reduced norm at every real embedding and finite adelic image in a
given compact set are finite in number, because the reduced norm is positive definite at the real
places and `F` is discrete in its adeles. For `d ∈ D`, the conjugates `γ d γ⁻¹` with `γ ∈ Γ_{x,U}`
have the reduced norm of `d`, and their finite adelic images lie in the compact set of conjugates of
`d` by `x U x⁻¹`. So there are finitely many of them, and `Γ_{x,U}` is finite modulo the scalars by
`Subgroup.isFiniteRelIndex_range_unitsMap_algebraMap_of_finite_conj`. This argument does not use
Dirichlet's unit theorem.

## Main results

* `TauCeti.QuaternionAlgebra.IsTotallyDefinite.finite_setOf_normForm_le_and_map_mem`: the
  discreteness statement.
* `TauCeti.QuaternionAlgebra.IsTotallyDefinite.isFiniteRelIndex_levelArithmetic`: the scalars have
  finite index in `Γ_{x,U}`.
* `TauCeti.QuaternionAlgebra.IsTotallyDefinite.finite_levelArithmetic_iff`: `Γ_{x,U}` is finite
  exactly when `(𝓞 F)ˣ` is finite, for `U` compact and open.
* `TauCeti.QuaternionAlgebra.finite_levelArithmetic_rat`: `Γ_{x,U}` is finite if `F = ℚ`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), Chapter 11.
* B. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999).
-/

public section

open IsDedekindDomain NumberField
open scoped Quaternion NumberField.AdeleRing
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] {a b : F}
  [TopologicalSpace ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]]
  [IsModuleTopology (FiniteAdeleRing (𝓞 F) F)
    ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]]
  {U : Subgroup ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ}

/-- If `a, b < 0`, the real quaternions of `ℍ[ℝ,a,b]` of reduced norm at most `c` have bounded
coordinates. -/
private theorem exists_forall_abs_equivTuple_le {a b : ℝ} (ha : a < 0) (hb : b < 0) (c : ℝ) :
    ∃ r : ℝ, ∀ x : ℍ[ℝ,a,b], normForm a 0 b x ≤ c → ∀ k, |equivTuple a 0 b x k| ≤ r := by
  have hab := mul_pos_of_neg_of_neg ha hb
  refine ⟨√c + √(c / -a) + √(c / -b) + √(c / (a * b)), fun x hx k ↦ ?_⟩
  rw [normForm_apply_coordinates] at hx
  have h₀ := sq_nonneg x.re
  have h₁ := mul_nonneg (neg_nonneg.2 ha.le) (sq_nonneg x.imI)
  have h₂ := mul_nonneg (neg_nonneg.2 hb.le) (sq_nonneg x.imJ)
  have h₃ := mul_nonneg hab.le (sq_nonneg x.imK)
  have hre : |x.re| ≤ √c := Real.abs_le_sqrt (by linarith)
  have hI : |x.imI| ≤ √(c / -a) :=
    Real.abs_le_sqrt ((le_div_iff₀ (neg_pos.2 ha)).2 (by linarith))
  have hJ : |x.imJ| ≤ √(c / -b) :=
    Real.abs_le_sqrt ((le_div_iff₀ (neg_pos.2 hb)).2 (by linarith))
  have hK : |x.imK| ≤ √(c / (a * b)) := Real.abs_le_sqrt ((le_div_iff₀ hab).2 (by linarith))
  have := Real.sqrt_nonneg c
  have := Real.sqrt_nonneg (c / -a)
  have := Real.sqrt_nonneg (c / -b)
  have := Real.sqrt_nonneg (c / (a * b))
  fin_cases k <;> simp <;> linarith

/-- **Discreteness for a totally definite quaternion algebra.** Only finitely many elements of a
totally definite quaternion algebra `D` have bounded reduced norm at every real embedding and finite
adelic image in a given compact subset of `D(𝔸ᶠ)`. -/
theorem IsTotallyDefinite.finite_setOf_normForm_le_and_map_mem (h : IsTotallyDefinite a 0 b)
    {C : Set ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]} (hC : IsCompact C)
    (c : ℝ) :
    {x : ℍ[F,a,b] | (∀ σ : F →+* ℝ, σ (normForm a 0 b x) ≤ c) ∧
      map a 0 b (algebraMap F (FiniteAdeleRing (𝓞 F) F)) rfl (map_zero _) rfl x ∈ C}.Finite := by
  have := h.isTotallyReal
  have hneg := isHamiltonAtAllRealEmbeddings_iff_forall_neg.1 h.isHamiltonAtAllRealEmbeddings
  -- The definite reduced norm bounds the coordinates at the infinite places, which are all real.
  let σ (w : InfinitePlace F) : F →+* ℝ :=
    InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  choose r hr using fun w ↦ exists_forall_abs_equivTuple_le (hneg (σ w)).1 (hneg (σ w)).2 c
  obtain ⟨M, hM⟩ := (Set.finite_range r).bddAbove
  refine ((GlobalNumberFields.finite_setOf_comp_mem_of_isCompact_prod
    (isCompact_univ_pi fun _ : Fin 4 ↦ isCompact_univ_pi_closedBall F M)
    (hC.image (isHomeomorph_equivTuple _ _ _).continuous)).preimage
      (equivTuple a 0 b).injective.injOn).subset fun x hx ↦ ⟨fun k _ w _ ↦ ?_, _, hx.2, ?_⟩
  · have hk := hr w (map a 0 b (σ w) rfl (map_zero _) rfl x)
      ((normForm_map ..).trans_le (hx.1 _)) k
    rw [equivTuple_map, ← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal] at hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (InfinitePlace.Completion.norm_algebraMap ..).trans_le (hk.trans (hM ⟨w, rfl⟩))
  · exact funext fun k ↦ equivTuple_map ..

/-- **The stabilisers of a totally definite quaternion algebra are finite modulo scalars.** If
`D = ℍ[F,a,b]` is totally definite and `U` is a compact subgroup of `D(𝔸ᶠ)ˣ`, then the scalars have
finite index in `Γ_{x,U} = Dˣ ∩ x U x⁻¹`, for every `x`. -/
theorem IsTotallyDefinite.isFiniteRelIndex_levelArithmetic (h : IsTotallyDefinite a 0 b)
    (hU : IsCompact (U : Set ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ))
    (x : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ) :
    (Units.map (algebraMap F ℍ[F,a,b] : F →* _)).range.IsFiniteRelIndex (levelArithmetic x U) := by
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F (FiniteAdeleRing (𝓞 F) F) a) 0
    (algebraMap F (FiniteAdeleRing (𝓞 F) F) b)
  have hb : b ≠ 0 := by
    obtain ⟨σ⟩ := (isTotallyDefinite_iff.1 h).2.1
    rintro rfl
    simpa using (isHamiltonAtAllRealEmbeddings_iff_forall_neg.1 h.isHamiltonAtAllRealEmbeddings σ).2
  have : Algebra.IsCentral F ℍ[F,a,b] := isCentral_of_isLeftRegular_j_sq_or_isLeftRegular_discr
    (IsRegular.of_ne_zero two_ne_zero).left (.inl (IsRegular.of_ne_zero hb).left)
  refine Subgroup.isFiniteRelIndex_range_unitsMap_algebraMap_of_finite_conj fun d ↦ ?_
  let f := map a 0 b (algebraMap F (FiniteAdeleRing (𝓞 F) F)) rfl (map_zero _) rfl
  -- The conjugates have the reduced norm of `d`, and finite parts in the image of `U` under `g`.
  let g (u : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ) :=
    ((x * u * x⁻¹ : _ˣ) : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]) * f d *
      ((x * u * x⁻¹)⁻¹ : _ˣ)
  have hg : Continuous g := by fun_prop
  obtain ⟨c, hc⟩ := (Set.finite_range fun σ : F →+* ℝ ↦ σ (normForm a 0 b d)).bddAbove
  refine (h.finite_setOf_normForm_le_and_map_mem (hU.image hg) c).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩
  refine ⟨fun σ ↦ ?_, _, mem_levelArithmetic_iff.1 hγ, ?_⟩
  · refine le_of_eq_of_le (congrArg σ ?_) (hc ⟨σ, rfl⟩)
    simp only [← normFormMonoidHom_apply, map_mul]
    rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  · have hconj : x * (x⁻¹ * finiteAdelicUnitEmbedding (𝓞 F) a b γ * x) * x⁻¹ =
        finiteAdelicUnitEmbedding (𝓞 F) a b γ := by group
    simp only [g, f, hconj, ← map_inv, coe_finiteAdelicUnitEmbedding, map_mul]

/-- The centre of `Γ_{x,U}` has finite index, for `D` totally definite and `U` compact. -/
theorem IsTotallyDefinite.finiteIndex_center_levelArithmetic (h : IsTotallyDefinite a 0 b)
    (hU : IsCompact (U : Set ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ))
    (x : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ) :
    (Subgroup.center (levelArithmetic x U)).FiniteIndex := by
  have := (h.isFiniteRelIndex_levelArithmetic hU x).to_finiteIndex_subgroupOf
  refine Subgroup.finiteIndex_of_le
    (H := (Units.map (algebraMap F ℍ[F,a,b] : F →* _)).range.subgroupOf (levelArithmetic x U)) ?_
  rintro ⟨_, _⟩ ⟨z, rfl⟩
  exact Subgroup.mem_center_iff.2 fun γ ↦ Subtype.ext (Units.ext (Algebra.commutes _ _).symm)

variable (x : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ)

/-- For `D` totally definite and `U` compact, `Γ_{x,U}` is finite exactly when the group of units of
`𝓞 F` that lie in `U` is finite. -/
theorem IsTotallyDefinite.finite_levelArithmetic_iff_finite_levelUnits (h : IsTotallyDefinite a 0 b)
    (hU : IsCompact (U : Set ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ)) :
    Finite (levelArithmetic x U) ↔ Finite (levelScalars U).levelUnits := by
  have hcard := relIndex_mul_natCard_levelUnits_levelScalars
    (le_integralUnits_of_isCompact (isCompact_levelScalars hU)) x
  have hrel := (h.isFiniteRelIndex_levelArithmetic hU x).relIndex_ne_zero
  refine ⟨fun _ ↦ Nat.finite_of_card_ne_zero (right_ne_zero_of_mul (hcard.trans_ne ?_)),
    fun _ ↦ Nat.finite_of_card_ne_zero (hcard.symm.trans_ne (mul_ne_zero hrel ?_))⟩ <;>
  exact Nat.card_pos.ne'

/-- For `D` totally definite and `U` compact and open, `Γ_{x,U}` is finite exactly when `(𝓞 F)ˣ` is
finite. -/
theorem IsTotallyDefinite.finite_levelArithmetic_iff (h : IsTotallyDefinite a 0 b)
    (hUc : IsCompact (U : Set ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ))
    (hUo : IsOpen (U : Set ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ a,algebraMap F _ b]ˣ)) :
    Finite (levelArithmetic x U) ↔ Finite (𝓞 F)ˣ := by
  refine ⟨fun hΓ ↦ ?_, fun _ ↦
    (h.finite_levelArithmetic_iff_finite_levelUnits x hUc).2 inferInstance⟩
  have := (h.finite_levelArithmetic_iff_finite_levelUnits x hUc).1 hΓ
  have := (levelScalars U).finiteIndex_levelUnits (isOpen_levelScalars hUo)
  refine Nat.finite_of_card_ne_zero ?_
  rw [← (levelScalars U).levelUnits.card_mul_index]
  exact mul_ne_zero Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite

/-- **Finite stabilisers over `ℚ`.** If `D = ℍ[ℚ,a,b]` with `a, b < 0` and `U` is a compact subgroup
of `D(𝔸ᶠ)ˣ`, then `Γ_{x,U} = Dˣ ∩ x U x⁻¹` is finite for every `x`. -/
theorem finite_levelArithmetic_rat {a b : ℚ}
    [TopologicalSpace ℍ[FiniteAdeleRing (𝓞 ℚ) ℚ,algebraMap ℚ _ a,algebraMap ℚ _ b]]
    [IsModuleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ)
      ℍ[FiniteAdeleRing (𝓞 ℚ) ℚ,algebraMap ℚ _ a,algebraMap ℚ _ b]]
    (ha : a < 0) (hb : b < 0)
    {U : Subgroup ℍ[FiniteAdeleRing (𝓞 ℚ) ℚ,algebraMap ℚ _ a,algebraMap ℚ _ b]ˣ}
    (hU : IsCompact (U : Set ℍ[FiniteAdeleRing (𝓞 ℚ) ℚ,algebraMap ℚ _ a,algebraMap ℚ _ b]ˣ))
    (x : ℍ[FiniteAdeleRing (𝓞 ℚ) ℚ,algebraMap ℚ _ a,algebraMap ℚ _ b]ˣ) :
    Finite (levelArithmetic x U) :=
  have : Finite (𝓞 ℚ)ˣ := .of_equiv ℤˣ (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv).symm
  ((isTotallyDefinite_rat_iff.2 ⟨ha, hb⟩).finite_levelArithmetic_iff_finite_levelUnits x hU).2
    inferInstance

end TauCeti.QuaternionAlgebra
