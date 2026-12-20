/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BlockEquation
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PoleBound
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic

/-!
# Meromorphic summation along admissible directions

For a contracting complex unit `q : ℂˣ` (`‖(q : ℂ)‖ < 1`), an integral slope labelling
`μ : m → ℤ` on a finite type `m`, and a constant block-diagonal matrix
`C ∈ leviSubgroup μ ℂ`, consider the graded model `A₀(z) = scaleRowsBySlopeFun μ C.val z`
and a perturbed system `A₀(z) + U(z)` where `U` is strictly block upper triangular and
holomorphic on `ℂˣ`.

For every admissible direction `c : ℂˣ`, this file constructs a meromorphic block upper
unitriangular gauge `summationGauge` from `A₀` to `A₀ + U` satisfying `HasSlopePoleBound q μ c`
(`exists_hasSlopePoleBound_gauge`) and proves its uniqueness on `admissibleDomain q c`
(`eqOn_of_hasSlopePoleBound_gauge`). The gauge depends only on the class of `c` modulo `q^ℤ`
(`summationGauge_eqOn_of_quotientGroup_mk_eq`). For two perturbations `U` and `V`, the unique
pole-bounded gauge from `A₀ + U` to `A₀ + V` is `F_{V,c} * F_{U,c}⁻¹`
(`eqOn_summationGauge_mul_inv`).

It also bridges admissibility for the full family of diagonal blocks `C.toSquareBlock μ s`
(`s : ℤ`) to the finite set `Set.range μ`, proves the existence of admissible directions,
and identifies the pointwise graded model and Birkhoff–Guenther perturbation with their germs
at `0`.

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Complex Filter Matrix Set TauCeti.BlockTriangularGroup Topology

namespace TauCeti

/-! ### Levi-block admissibility -/

section Admissibility

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- Admissibility for all integer-indexed diagonal blocks of `C` is equivalent to admissibility
for the blocks whose slope lies in `Set.range μ`. -/
theorem isAdmissibleDirection_toSquareBlock_iff_range
    (q : Kˣ) (μ : m → ℤ) (C : Matrix m m K) (c : Kˣ) :
    IsAdmissibleDirection q id (fun s : ℤ ↦ C.toSquareBlock μ s) c ↔
      IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
        (fun s ↦ C.toSquareBlock μ s.val) c := by
  have hempty {s : ℤ} (hs : s ∉ Set.range μ) : spectrum K (C.toSquareBlock μ s) = ∅ := by
    have : IsEmpty {a : m // μ a = s} := ⟨fun ⟨a, ha⟩ ↦ hs ⟨a, ha⟩⟩
    ext α; simp
  simp only [isAdmissibleDirection_iff, id_eq]
  refine ⟨fun h ⟨s, _⟩ ⟨t, _⟩ hst α hα β hβ k ↦ h s t hst α hα β hβ k,
    fun h s t hst α hα β hβ k ↦ ?_⟩
  by_cases hs : s ∈ Set.range μ
  · by_cases ht : t ∈ Set.range μ
    · exact h ⟨s, hs⟩ ⟨t, ht⟩ hst α hα β hβ k
    · exact (hempty ht ▸ hβ).elim
  · exact (hempty hs ▸ hα).elim

/-- Only finitely many classes in `Kˣ ⧸ Subgroup.zpowers q` are forbidden for the diagonal blocks
of a Levi matrix `C ∈ leviSubgroup μ K`. -/
theorem finite_forbiddenDirections_toSquareBlock
    (q : Kˣ) (μ : m → ℤ) {C : GL m K} (hC : C ∈ leviSubgroup μ K) :
    (forbiddenDirections q id (fun s : ℤ ↦ C.val.toSquareBlock μ s)).Finite := by
  have heq : forbiddenDirections q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) =
      forbiddenDirections q (Subtype.val : Set.range μ → ℤ)
        (fun s ↦ C.val.toSquareBlock μ s.val) := by
    ext x
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [mk_mem_forbiddenDirections_iff, isAdmissibleDirection_toSquareBlock_iff_range]
  rw [heq]
  exact finite_forbiddenDirections q (Subtype.val : Set.range μ → ℤ) fun s ↦ by
    rw [← coe_leviDiagBlock hC s.val]
    exact (leviDiagBlock hC s.val).isUnit

/-- For contracting `q : ℂˣ` and any Levi matrix `C ∈ leviSubgroup μ ℂ`, there exists an
admissible direction `c : ℂˣ`. -/
theorem exists_isAdmissibleDirection_toSquareBlock
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (μ : m → ℤ) {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ) :
    ∃ c : ℂˣ, IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c := by
  have hpos (r : Set.Ioc ‖(q : ℂ)‖ (1 : ℝ)) : 0 < r.val := (norm_nonneg _).trans_lt r.property.1
  let u (r : Set.Ioc ‖(q : ℂ)‖ (1 : ℝ)) : ℂˣ :=
    Units.mk0 (r.val : ℂ) (Complex.ofReal_ne_zero.mpr (hpos r).ne')
  have hnorm (r : Set.Ioc ‖(q : ℂ)‖ (1 : ℝ)) :
      ‖(q : ℂ)‖ < ‖(u r : ℂ)‖ ∧ ‖(u r : ℂ)‖ ≤ 1 := by
    rw [show ‖(u r : ℂ)‖ = r.val by
      simp [u, Complex.norm_real, Real.norm_of_nonneg (hpos r).le]]
    exact r.property
  let emb : Set.Ioc ‖(q : ℂ)‖ (1 : ℝ) → (ℂˣ ⧸ Subgroup.zpowers q) := fun r ↦ QuotientGroup.mk (u r)
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦ by
    have hu := eq_of_norm_mem_Ioc_of_quotient_zpowers_eq q (hnorm r₁) (hnorm r₂) h
    exact Subtype.ext (Complex.ofReal_injective (congrArg Units.val hu))
  have hinf : (Set.univ : Set (ℂˣ ⧸ Subgroup.zpowers q)).Infinite :=
    have : Infinite (Set.Ioc ‖(q : ℂ)‖ (1 : ℝ)) := (Set.Ioc_infinite hq).to_subtype
    Set.infinite_univ_iff.mpr (Infinite.of_injective emb hemb_inj)
  obtain ⟨x, -, hx⟩ := (hinf.sdiff (finite_forbiddenDirections_toSquareBlock q μ hC)).nonempty
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨c, mk_notMem_forbiddenDirections_iff.mp hx⟩

end Admissibility

/-! ### Pointwise graded models and Birkhoff–Guenther perturbations -/

section PointwiseModels

variable {m : Type*}

/-- The pointwise graded model matrix `z^(-μ i) * C i j` on `ℂ`. -/
def scaleRowsBySlopeFun (μ : m → ℤ) (C : Matrix m m ℂ) (z : ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j ↦ z ^ (-μ i) * C i j

/-- Entrywise formula for `scaleRowsBySlopeFun`. -/
@[simp]
theorem scaleRowsBySlopeFun_apply (μ : m → ℤ) (C : Matrix m m ℂ) (z : ℂ) (i j : m) :
    scaleRowsBySlopeFun μ C z i j = z ^ (-μ i) * C i j := (rfl)

/-- If `C` is block upper triangular for `μ`, then so is `scaleRowsBySlopeFun μ C z`. -/
theorem blockTriangular_scaleRowsBySlopeFun (μ : m → ℤ) {C : Matrix m m ℂ}
    (hC : C.BlockTriangular μ) (z : ℂ) : (scaleRowsBySlopeFun μ C z).BlockTriangular μ :=
  fun i j hij ↦ by simp [hC hij]

/-- Each diagonal block of `scaleRowsBySlopeFun μ C z` is `z^(-s)` times the block of `C`. -/
theorem toSquareBlock_scaleRowsBySlopeFun (μ : m → ℤ) (C : Matrix m m ℂ) (z : ℂ) (s : ℤ) :
    (scaleRowsBySlopeFun μ C z).toSquareBlock μ s = z ^ (-s) • C.toSquareBlock μ s := by
  ext i j; simp [Matrix.toSquareBlock_def, i.property]

/-- Every entry of `scaleRowsBySlopeFun μ C` is holomorphic on `ℂˣ`. -/
theorem differentiableOn_scaleRowsBySlopeFun (μ : m → ℤ) (C : Matrix m m ℂ) (i j : m) :
    DifferentiableOn ℂ (fun z ↦ scaleRowsBySlopeFun μ C z i j) {0}ᶜ :=
  (differentiableOn_zpow (-μ i) {0}ᶜ (Or.inl (by simp))).mul_const (C i j)

/-- The strictly upper-triangular polynomial perturbation attached to Birkhoff–Guenther
parameters `u`. -/
def birkhoffGuentherUpperFun (μ : m → ℤ) (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ)
    (z : ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j ↦
    if μ i < μ j then ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j) else 0

@[simp]
theorem birkhoffGuentherUpperFun_apply_of_lt (μ : m → ℤ)
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) (z : ℂ) {i j : m} (hij : μ i < μ j) :
    birkhoffGuentherUpperFun μ u z i j =
      ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j) := by
  simp [birkhoffGuentherUpperFun, hij]

@[simp]
theorem birkhoffGuentherUpperFun_apply_of_le (μ : m → ℤ)
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) (z : ℂ) {i j : m} (hij : μ j ≤ μ i) :
    birkhoffGuentherUpperFun μ u z i j = 0 := by
  simp [birkhoffGuentherUpperFun, hij.not_gt]

@[simp]
theorem birkhoffGuentherUpperFun_zero (μ : m → ℤ) (z : ℂ) :
    birkhoffGuentherUpperFun μ 0 z = 0 := by
  ext i j
  by_cases hij : μ i < μ j
  · simp [birkhoffGuentherUpperFun_apply_of_lt _ _ _ hij]
  · simp [birkhoffGuentherUpperFun_apply_of_le _ _ _ (le_of_not_gt hij)]

/-- `birkhoffGuentherUpperFun` is strictly block upper triangular for `μ`. -/
theorem strictBlockTriangular_birkhoffGuentherUpperFun (μ : m → ℤ)
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) (z : ℂ) :
    (birkhoffGuentherUpperFun μ u z).StrictBlockTriangular μ :=
  fun _ _ hij ↦ birkhoffGuentherUpperFun_apply_of_le μ u z hij

/-- Every entry of `birkhoffGuentherUpperFun` is holomorphic on `ℂˣ`. -/
theorem differentiableOn_birkhoffGuentherUpperFun (μ : m → ℤ)
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) (i j : m) :
    DifferentiableOn ℂ (fun z ↦ birkhoffGuentherUpperFun μ u z i j) {0}ᶜ := by
  by_cases hij : μ i < μ j
  · simp only [birkhoffGuentherUpperFun_apply_of_lt _ _ _ hij]
    have hsum : (fun z : ℂ ↦ ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j)) =
        ∑ r : Fin (μ j - μ i).toNat, fun z : ℂ ↦ u i j r * z ^ ((r : ℤ) - μ j) := by
      funext z; simp
    rw [hsum]
    exact DifferentiableOn.sum fun r _ ↦
      (differentiableOn_zpow ((r : ℤ) - μ j) {0}ᶜ (Or.inl (by simp))).const_mul (u i j r)
  · simp only [birkhoffGuentherUpperFun_apply_of_le _ _ _ (le_of_not_gt hij)]
    exact differentiableOn_const 0

private theorem meromorphicGerms_coe_sum_mk {α : Type*} (s : Finset α) (f : α → ℂ → ℂ)
    (hf : ∀ r, MeromorphicAt (f r) 0) :
    ((∑ r ∈ s, meromorphicGerms.mk (f r) (hf r) : meromorphicGerms ℂ 0) :
        Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = (fun z : ℂ ↦ ∑ r ∈ s, f r z) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact Filter.Germ.coe_zero.symm
  | cons a s ha ih =>
    rw [Finset.sum_cons, Subring.coe_add, ih, meromorphicGerms.coe_mk, ← Filter.Germ.coe_add]
    exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, Finset.sum_cons])

/-- The meromorphic germ at `0` of `scaleRowsBySlopeFun μ C + birkhoffGuentherUpperFun μ u`
agrees entrywise with `meromorphicGerms.birkhoffGuentherMatrix μ C u` when `C` is
block-diagonal. -/
theorem meromorphicGerms_mk_scaleRowsBySlopeFun_add_birkhoffGuentherUpperFun
    (μ : m → ℤ) {C : Matrix m m ℂ} (hC : ∀ i j, μ i ≠ μ j → C i j = 0)
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) (i j : m)
    (hm : MeromorphicAt
      (fun z ↦ (scaleRowsBySlopeFun μ C z + birkhoffGuentherUpperFun μ u z) i j) 0) :
    meromorphicGerms.mk
      (fun z ↦ (scaleRowsBySlopeFun μ C z + birkhoffGuentherUpperFun μ u z) i j) hm =
      meromorphicGerms.birkhoffGuentherMatrix μ C u i j := by
  have hmk_zpow (k : ℤ) :
      meromorphicGerms.mk (fun z : ℂ ↦ z ^ k) ((MeromorphicAt.id 0).zpow k) =
        meromorphicGerms.coordinate (0 : ℂ) ^ k := by
    rw [meromorphicGerms.coordinate_eq_mk,
      ← meromorphicGerms.mk_zpow (f := fun z : ℂ ↦ z - 0)
        ((MeromorphicAt.id (0 : ℂ)).sub (MeromorphicAt.const 0 0)) k,
      meromorphicGerms.mk_eq_mk_iff]
    exact Eventually.of_forall fun z ↦ by simp
  rcases lt_trichotomy (μ i) (μ j) with hlt | heq | hgt
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_lt μ C u hlt]
    have hterm (r : Fin (μ j - μ i).toNat) :
        u i j r • meromorphicGerms.coordinate (0 : ℂ) ^ ((r : ℤ) - μ j) =
          meromorphicGerms.mk (fun z : ℂ ↦ u i j r * z ^ ((r : ℤ) - μ j))
            ((MeromorphicAt.const (u i j r) 0).mul ((MeromorphicAt.id 0).zpow _)) := by
      rw [Algebra.smul_def, ← hmk_zpow, ← meromorphicGerms.mk_const (u i j r),
        ← meromorphicGerms.mk_mul]; rfl
    simp_rw [hterm]
    refine Subtype.ext ?_
    rw [meromorphicGerms.coe_mk]
    exact (Filter.Germ.coe_eq.mpr (Eventually.of_forall fun z ↦ by
      simp [Matrix.add_apply, hC i j hlt.ne, hlt])).trans
      (meromorphicGerms_coe_sum_mk Finset.univ _ _).symm
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_eq μ C u heq,
      meromorphicGerms.scaleRowsBySlope_apply, Algebra.smul_def, ← hmk_zpow (-μ i),
      ← meromorphicGerms.mk_const (C i j), ← meromorphicGerms.mk_mul,
      meromorphicGerms.mk_eq_mk_iff]
    exact Eventually.of_forall fun z ↦ by simp [Matrix.add_apply, heq, mul_comm]
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_gt μ C u hgt,
      ← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff]
    exact Eventually.of_forall fun z ↦ by simp [Matrix.add_apply, hC i j hgt.ne', hgt.le]

end PointwiseModels

/-! ### Holomorphic theta-scaled equations and meromorphic summation gauges -/

section Summation

variable {m : Type*} [Fintype m] [DecidableEq m]

private def summationRHS (q c : ℂˣ) (μ : m → ℤ) (U H : ℂ → Matrix m m ℂ) (s n : ℤ) (z : ℂ) :
    Matrix {a // μ a = s} {b // μ b = n} ℂ :=
  Matrix.of fun i j ↦
    (c : ℂ) ^ (n - s) * z ^ s *
      ∑ k : m, if s < μ k ∧ μ k ≤ n then
        multTheta (q : ℂ) (z / c) ^ (μ k - s).toNat * U z i.val k * H z k j.val
      else 0

omit [DecidableEq m] in
private theorem differentiableOn_summationRHS {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) (μ : m → ℤ)
    {U H : ℂ → Matrix m m ℂ}
    (hU : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ)
    (hH : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) (s n : ℤ) (i j) :
    DifferentiableOn ℂ (fun z ↦ summationRHS q c μ U H s n z i j) {0}ᶜ := by
  have hθ : DifferentiableOn ℂ (fun z ↦ multTheta (q : ℂ) (z / c)) {0}ᶜ := fun z hz ↦
    (analyticAt_multTheta_div hq c.ne_zero hz).differentiableAt.differentiableWithinAt
  have hzpow : DifferentiableOn ℂ (fun z : ℂ ↦ (c : ℂ) ^ (n - s) * z ^ s) {0}ᶜ :=
    (differentiableOn_zpow s {0}ᶜ (Or.inl (by simp))).const_mul _
  refine hzpow.mul (DifferentiableOn.fun_sum fun k _ ↦ ?_)
  split_ifs
  · exact ((hθ.pow _).mul (hU i.val k)).mul (hH k j.val)
  · exact differentiableOn_const 0

private theorem theta_rescale_pow_eq (q c : ℂˣ) {z : ℂ} (hz : z ≠ 0) {s n : ℤ} (hsn : s < n) :
    (c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat * z ^ (-n) =
      multTheta (q : ℂ) ((q : ℂ) * z / c) ^ (n - s).toNat := by
  have hdn : ((n - s).toNat : ℤ) = n - s := Int.toNat_of_nonneg (by omega)
  have hzc : z / (c : ℂ) ≠ 0 := div_ne_zero hz c.ne_zero
  have hzpow : z ^ s * z ^ (-n) = (z ^ (n - s))⁻¹ := by
    rw [← zpow_add₀ hz, show s + -n = -(n - s) by omega, _root_.zpow_neg]
  rw [mul_div_assoc, multTheta_mul_left q.ne_zero hzc, mul_pow,
    ← zpow_natCast ((z / c)⁻¹), hdn, inv_div, div_zpow]
  calc
    (c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat * z ^ (-n)
      = (c : ℂ) ^ (n - s) * (z ^ s * z ^ (-n)) *
          multTheta (q : ℂ) (z / c) ^ (n - s).toNat := by ring
    _ = (c : ℂ) ^ (n - s) / z ^ (n - s) *
          multTheta (q : ℂ) (z / c) ^ (n - s).toNat := by rw [hzpow, ← div_eq_mul_inv]

omit [DecidableEq m] in
private theorem theta_mul_lhs_entry (q c : ℂˣ) {μ : m → ℤ} {C : Matrix m m ℂ}
    (hC : ∀ i j, μ i ≠ μ j → C i j = 0) {F H : ℂ → Matrix m m ℂ}
    (hHF : ∀ i j, μ i ≤ μ j → Set.EqOn
      (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
      (fun z ↦ H z i j) (admissibleDomain (q : ℂ) (c : ℂ)))
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    {s n : ℤ} (hsn : s < n) (i : {a // μ a = s}) (j : {b // μ b = n}) :
    ((c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat) *
        (F (q * z) * scaleRowsBySlopeFun μ C z) i.val j.val =
      ((H (q * z)).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) * C.toSquareBlock μ n) i j := by
  have hqz := (mul_mem_admissibleDomain_iff q.ne_zero c.ne_zero).mpr hz
  have hz0 : z ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).1
  simp only [Matrix.mul_apply, scaleRowsBySlopeFun_apply, Matrix.toBlock_apply,
    Matrix.toSquareBlock_def, Finset.mul_sum]
  have hsub : ∑ k : {a // μ a = n},
      ((c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat *
        (F (q * z) i.val k.val * (z ^ (-μ k.val) * C k.val j.val))) =
      ∑ k : m, (c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat *
        (F (q * z) i.val k * (z ^ (-μ k) * C k j.val)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : m ↦ μ k = n))]
    · exact (Finset.sum_subtype (Finset.univ.filter fun k : m ↦ μ k = n) (p := fun k ↦ μ k = n)
        (by simp) (fun k : m ↦ (c : ℂ) ^ (n - s) * z ^ s *
          multTheta (q : ℂ) (z / c) ^ (n - s).toNat *
          (F (q * z) i.val k * (z ^ (-μ k) * C k j.val)))).symm
    · intro k _ hk
      simp [hC k j.val (by rw [j.property]; simpa using hk)]
  refine hsub.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk_eq := hHF i.val k.val (by omega) hqz
  dsimp only at hk_eq
  rw [i.property, k.property] at hk_eq
  rw [k.property, ← hk_eq, ← theta_rescale_pow_eq q c hz0 hsn]; ring

private theorem theta_mul_rhs_entry (q c : ℂˣ) {μ : m → ℤ} {C : Matrix m m ℂ}
    (hC : ∀ i j, μ i ≠ μ j → C i j = 0) {U F H : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hF_bu : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ)
    (hHF : ∀ i j, μ i ≤ μ j → Set.EqOn
      (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
      (fun z ↦ H z i j) (admissibleDomain (q : ℂ) (c : ℂ)))
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    {s n : ℤ} (hsn : s < n) (i : {a // μ a = s}) (j : {b // μ b = n}) :
    ((c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat) *
        ((scaleRowsBySlopeFun μ C z + U z) * F z) i.val j.val =
      (((c : ℂ) ^ (n - s) • C.toSquareBlock μ s) *
        (H z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n)) i j +
      summationRHS q c μ U H s n z i j := by
  have hz0 : z ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).1
  rw [Matrix.add_mul, Matrix.add_apply, mul_add]; congr 1
  · simp only [Matrix.mul_apply, scaleRowsBySlopeFun_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.toBlock_apply, Matrix.toSquareBlock_def, Finset.mul_sum]
    have hsub : ∑ k : {a // μ a = s},
        ((c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat *
          (z ^ (-μ i.val) * C i.val k.val * F z k.val j.val)) =
        ∑ k : m, (c : ℂ) ^ (n - s) * z ^ s * multTheta (q : ℂ) (z / c) ^ (n - s).toNat *
          (z ^ (-μ i.val) * C i.val k * F z k j.val) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : m ↦ μ k = s))]
      · exact (Finset.sum_subtype (Finset.univ.filter fun k : m ↦ μ k = s) (p := fun k ↦ μ k = s)
          (by simp) (fun k : m ↦ (c : ℂ) ^ (n - s) * z ^ s *
            multTheta (q : ℂ) (z / c) ^ (n - s).toNat *
            (z ^ (-μ i.val) * C i.val k * F z k j.val))).symm
      · intro k _ hk
        simp [hC i.val k (by rw [i.property]; exact Ne.symm (by simpa using hk))]
    refine hsub.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hk_eq := hHF k.val j.val (by omega) hz
    dsimp only at hk_eq; rw [k.property, j.property] at hk_eq
    have hzc : z ^ s * z ^ (-s) = 1 := by rw [← zpow_add₀ hz0, add_neg_cancel, zpow_zero]
    rw [i.property, ← hk_eq]
    linear_combination (c : ℂ) ^ (n - s) * C i.val k.val *
      (multTheta (q : ℂ) (z / c) ^ (n - s).toNat * F z k.val j.val) * hzc
  · simp only [summationRHS, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : s < μ k ∧ μ k ≤ n
    · simp only [hk, and_self, ↓reduceIte]
      have hk_eq := hHF k j.val (by omega) hz
      dsimp only at hk_eq; rw [j.property] at hk_eq
      have hpow : multTheta (q : ℂ) (z / c) ^ (n - s).toNat =
          multTheta (q : ℂ) (z / c) ^ (μ k - s).toNat *
            multTheta (q : ℂ) (z / c) ^ (n - μ k).toNat := by
        rw [← pow_add]; congr 1; omega
      rw [← hk_eq, hpow]; ring
    · simp only [hk, ↓reduceIte, mul_zero]
      by_cases h1 : s < μ k
      · have h2 : μ j.val < μ k := by omega
        rw [blockUnitriangular_iff_forall_le.mp (hF_bu z hz) k j.val h2.le,
          Matrix.one_apply_ne (fun h ↦ h2.ne (congrArg μ h).symm), mul_zero, mul_zero]
      · rw [hU_tri z hz0 (by omega : μ k ≤ μ i.val), zero_mul, mul_zero]

private theorem theta_block_eq_of_gauge_eq (q c : ℂˣ) {μ : m → ℤ} {C : Matrix m m ℂ}
    (hC : ∀ i j, μ i ≠ μ j → C i j = 0) {U F H : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hF_bu : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ)
    (hHF : ∀ i j, μ i ≤ μ j → Set.EqOn
      (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
      (fun z ↦ H z i j) (admissibleDomain (q : ℂ) (c : ℂ)))
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (heq : F (q * z) * scaleRowsBySlopeFun μ C z = (scaleRowsBySlopeFun μ C z + U z) * F z)
    {s n : ℤ} (hsn : s < n) :
    (H (q * z)).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) * C.toSquareBlock μ n -
      ((c : ℂ) ^ (n - s) • C.toSquareBlock μ s) *
        (H z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) =
      summationRHS q c μ U H s n z := by
  ext i j
  have hmul := congrArg (fun w ↦ (c : ℂ) ^ (n - s) * z ^ s *
    multTheta (q : ℂ) (z / c) ^ (n - s).toNat * w)
    (congrArg (fun M : Matrix m m ℂ ↦ M i.val j.val) heq)
  rw [theta_mul_lhs_entry q c hC hHF hz hsn i j,
    theta_mul_rhs_entry q c hC hU_tri hF_bu hHF hz hsn i j] at hmul
  rw [Matrix.sub_apply]; linear_combination hmul

private theorem gauge_eq_entry_of_le (q c : ℂˣ) {μ : m → ℤ} {C : Matrix m m ℂ}
    (hC : ∀ i j, μ i ≠ μ j → C i j = 0) {U F : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hF_bu : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ)
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) {i j : m} (hge : μ j ≤ μ i) :
    (F (q * z) * scaleRowsBySlopeFun μ C z) i j =
      ((scaleRowsBySlopeFun μ C z + U z) * F z) i j := by
  have hqz := (mul_mem_admissibleDomain_iff q.ne_zero c.ne_zero).mpr hz
  have hz0 : z ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).1
  have hL : (F (q * z) * scaleRowsBySlopeFun μ C z) i j = scaleRowsBySlopeFun μ C z i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [blockUnitriangular_iff_forall_le.mp (hF_bu (q * z) hqz) i i le_rfl]; simp
    · intro k _ hki
      by_cases hk : μ k = μ j
      · rw [blockUnitriangular_iff_forall_le.mp (hF_bu (q * z) hqz) i k (by omega),
          Matrix.one_apply_ne hki.symm, zero_mul]
      · simp [hC k j hk]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  have hR : ((scaleRowsBySlopeFun μ C z + U z) * F z) i j = scaleRowsBySlopeFun μ C z i j := by
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hUF : ∑ k : m, U z i k * F z k j = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : μ k ≤ μ i
      · rw [hU_tri z hz0 hk, zero_mul]
      · have hkj : μ j < μ k := by omega
        rw [blockUnitriangular_iff_forall_le.mp (hF_bu z hz) k j hkj.le,
          Matrix.one_apply_ne (fun h ↦ hkj.ne (congrArg μ h).symm), mul_zero]
    rw [hUF, add_zero, Finset.sum_eq_single j]
    · rw [blockUnitriangular_iff_forall_le.mp (hF_bu z hz) j j le_rfl]; simp
    · intro k _ hkj
      by_cases hk : μ i = μ k
      · rw [blockUnitriangular_iff_forall_le.mp (hF_bu z hz) k j (by omega),
          Matrix.one_apply_ne hkj, mul_zero]
      · simp [hC i k hk]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  rw [hL, hR]

private theorem gauge_eq_of_theta_block_eq (q c : ℂˣ) {μ : m → ℤ} {C : Matrix m m ℂ}
    (hC : ∀ i j, μ i ≠ μ j → C i j = 0) {U F H : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hF_bu : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (F z).BlockUnitriangular μ)
    (hHF : ∀ i j, μ i ≤ μ j → Set.EqOn
      (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
      (fun z ↦ H z i j) (admissibleDomain (q : ℂ) (c : ℂ)))
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (hblk : ∀ s n : ℤ, s < n →
      (H (q * z)).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) * C.toSquareBlock μ n -
        ((c : ℂ) ^ (n - s) • C.toSquareBlock μ s) *
          (H z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) =
        summationRHS q c μ U H s n z) :
    F (q * z) * scaleRowsBySlopeFun μ C z = (scaleRowsBySlopeFun μ C z + U z) * F z := by
  have hz0 : z ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hz).1
  have hθ0 : multTheta (q : ℂ) (z / c) ≠ 0 := multTheta_div_ne_zero_of_mem_admissibleDomain hz
  ext i j
  rcases lt_or_ge (μ i) (μ j) with hsn | hge
  · apply mul_left_cancel₀ (mul_ne_zero
      (mul_ne_zero (zpow_ne_zero (μ j - μ i) c.ne_zero) (zpow_ne_zero (μ i) hz0))
      (pow_ne_zero (μ j - μ i).toNat hθ0))
    have hent := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, rfl⟩) (hblk (μ i) (μ j) hsn)
    rw [Matrix.sub_apply] at hent
    rw [theta_mul_lhs_entry q c hC hHF hz hsn ⟨i, rfl⟩ ⟨j, rfl⟩,
      theta_mul_rhs_entry q c hC hU_tri hF_bu hHF hz hsn ⟨i, rfl⟩ ⟨j, rfl⟩]
    linear_combination hent
  · exact gauge_eq_entry_of_le q c hC hU_tri hF_bu hz hge

private theorem eqOn_compl_zero_of_eqOn_admissibleDomain {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) (hg : DifferentiableOn ℂ g {0}ᶜ)
    (hfg : Set.EqOn f g (admissibleDomain (q : ℂ) (c : ℂ))) :
    Set.EqOn f g {0}ᶜ := fun z₀ hz₀ ↦ by
  have hev : f =ᶠ[𝓝[≠] z₀] g :=
    Filter.mem_of_superset (admissibleDomain_mem_nhdsNE hq c.ne_zero hz₀) hfg
  exact tendsto_nhds_unique
    (((hf.analyticOnNhd isOpen_compl_singleton z₀ hz₀).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds)
    ((((hg.analyticOnNhd isOpen_compl_singleton z₀ hz₀).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds).congr' hev.symm)

private theorem isUnit_smul_toSquareBlock {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    {a : ℂ} (ha : a ≠ 0) (s : ℤ) : IsUnit (a • C.val.toSquareBlock μ s) := by
  rw [← coe_leviDiagBlock hC s]
  exact ((Units.mk0 a ha) • leviDiagBlock hC s).isUnit

omit [Fintype m] in
private theorem exists_holomorphic_of_hasSlopePoleBound {q c : ℂˣ} {μ : m → ℤ}
    {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F) :
    ∃ H : ℂ → Matrix m m ℂ,
      (∀ z, (H z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) ∧
      ∀ i j, μ i ≤ μ j →
        Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
          (fun z ↦ H z i j) (admissibleDomain (q : ℂ) (c : ℂ)) := by
  classical
  choose X hXd hXe using fun i j (hij : μ i < μ j) ↦
    ((hasSlopePoleBound_iff q μ c F).mp hF).2 i j hij
  refine ⟨fun z ↦ Matrix.of fun i j ↦
      if hij : μ i < μ j then X i j hij z else (1 : Matrix m m ℂ) i j,
    fun _ ↦ blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ by simp [hij],
    fun i j ↦ by
      by_cases hij : μ i < μ j
      · simpa [hij] using hXd i j hij
      · simp [hij],
    fun i j hij z hz ↦ by
      dsimp only [Matrix.of_apply]
      rcases hij.lt_or_eq with hlt | heq
      · simpa [hlt] using hXe i j hlt hz
      · simp [heq, blockUnitriangular_iff_forall_le.mp (hF.blockUnitriangular hz) i j heq.ge]⟩

private theorem eqOn_holomorphic_block_step {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ}
    {C : Matrix m m ℂ} (hC : ∀ i j, μ i ≠ μ j → C i j = 0)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.toSquareBlock μ s) c)
    {U F₁ F₂ H₁ H₂ : ℂ → Matrix m m ℂ} (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hF₁ : HasSlopePoleBound q μ c F₁) (hF₂ : HasSlopePoleBound q μ c F₂)
    (hH₁d : ∀ i j, DifferentiableOn ℂ (fun z ↦ H₁ z i j) {0}ᶜ)
    (hH₂d : ∀ i j, DifferentiableOn ℂ (fun z ↦ H₂ z i j) {0}ᶜ)
    (hH₁e : ∀ i j, μ i ≤ μ j → Set.EqOn
      (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F₁ z i j)
      (fun z ↦ H₁ z i j) (admissibleDomain (q : ℂ) (c : ℂ)))
    (hH₂e : ∀ i j, μ i ≤ μ j → Set.EqOn
      (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F₂ z i j)
      (fun z ↦ H₂ z i j) (admissibleDomain (q : ℂ) (c : ℂ)))
    (heq₁ : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₁ (q * z) * scaleRowsBySlopeFun μ C z = (scaleRowsBySlopeFun μ C z + U z) * F₁ z)
    (heq₂ : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₂ (q * z) * scaleRowsBySlopeFun μ C z = (scaleRowsBySlopeFun μ C z + U z) * F₂ z)
    {s n : ℤ} (hsn : s < n)
    (hprev : ∀ i j, μ j - μ i < n - s → Set.EqOn (fun z ↦ H₁ z i j) (fun z ↦ H₂ z i j) {0}ᶜ) :
    Set.EqOn (fun z ↦ (H₁ z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n))
      (fun z ↦ (H₂ z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n)) {0}ᶜ := by
  let L (H : ℂ → Matrix m m ℂ) (w : ℂ) :=
    (H (q * w)).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) * C.toSquareBlock μ n -
      ((c : ℂ) ^ (n - s) • C.toSquareBlock μ s) *
        (H w).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n)
  have hL_diff (H : ℂ → Matrix m m ℂ)
      (hHd : ∀ u v, DifferentiableOn ℂ (fun x ↦ H x u v) {0}ᶜ) (a b) :
      DifferentiableOn ℂ (fun w ↦ L H w a b) {0}ᶜ := by
    have hqcomp (u v : m) : DifferentiableOn ℂ (fun w ↦ H (q * w) u v) {0}ᶜ :=
      (hHd u v).comp (differentiableOn_id.const_mul (q : ℂ)) fun w hw ↦ mul_ne_zero q.ne_zero hw
    simp only [L, Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlock_apply,
      Matrix.toSquareBlock_def, Matrix.smul_apply, smul_eq_mul]
    exact (DifferentiableOn.fun_sum fun k _ ↦ (hqcomp a.val k.val).mul_const _).sub
      (DifferentiableOn.fun_sum fun k _ ↦ (hHd k.val b.val).const_mul _)
  have hL_eq : ∀ w ≠ 0, L H₂ w = L H₁ w := fun w hw ↦ Matrix.ext fun a b ↦
    eqOn_compl_zero_of_eqOn_admissibleDomain (q := q) (c := c) hq
      (hL_diff H₂ hH₂d a b) (hL_diff H₁ hH₁d a b)
      (fun x hx ↦ by
        have hx0 : x ≠ 0 := ((mem_admissibleDomain_iff _ _ _).mp hx).1
        have hrhs : summationRHS q c μ U H₂ s n x = summationRHS q c μ U H₁ s n x := by
          ext u v; simp only [summationRHS, Matrix.of_apply]; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk
          · exact congrArg _ (hprev k v.val (by omega) hx0).symm
          · rfl
        have h1 := theta_block_eq_of_gauge_eq q c hC hU_tri
          (fun _ h ↦ hF₁.blockUnitriangular h) hH₁e hx (heq₁ x hx) hsn
        have h2 := theta_block_eq_of_gauge_eq q c hC hU_tri
          (fun _ h ↦ hF₂.blockUnitriangular h) hH₂e hx (heq₂ x hx) hsn
        exact congrArg (fun M ↦ M a b) (h2.trans (hrhs.trans h1.symm))) hw
  exact eqOn_of_differentiableOn_rescale_mul_sub_mul_eq q
    ((c : ℂ) ^ (n - s) • C.toSquareBlock μ s) (C.toSquareBlock μ n)
    (hc.nonresonant (i := s) (j := n) hsn)
    (fun a b ↦ hH₁d a.val b.val) (fun a b ↦ hH₂d a.val b.val)
    (fun _ _ ↦ rfl) hL_eq

/-- **Uniqueness of the meromorphic summation gauge.** For contracting `q`, an admissible direction
`c`, a block-diagonal `C`, and a strictly block upper triangular holomorphic perturbation `U` on
`ℂˣ`, any two `HasSlopePoleBound q μ c` gauges from `A₀` to `A₀ + U` agree on
`admissibleDomain q c`. -/
theorem eqOn_of_hasSlopePoleBound_gauge {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ}
    {C : Matrix m m ℂ} (hC : ∀ i j, μ i ≠ μ j → C i j = 0)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.toSquareBlock μ s) c)
    {U F₁ F₂ : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hF₁ : HasSlopePoleBound q μ c F₁) (hF₂ : HasSlopePoleBound q μ c F₂)
    (heq₁ : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₁ (q * z) * scaleRowsBySlopeFun μ C z = (scaleRowsBySlopeFun μ C z + U z) * F₁ z)
    (heq₂ : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₂ (q * z) * scaleRowsBySlopeFun μ C z = (scaleRowsBySlopeFun μ C z + U z) * F₂ z) :
    Set.EqOn F₁ F₂ (admissibleDomain (q : ℂ) (c : ℂ)) := by
  obtain ⟨H₁, hH₁_bu, hH₁d, hH₁e⟩ := exists_holomorphic_of_hasSlopePoleBound hF₁
  obtain ⟨H₂, hH₂_bu, hH₂d, hH₂e⟩ := exists_holomorphic_of_hasSlopePoleBound hF₂
  have hH_eq : ∀ N : ℕ, ∀ i j, μ j - μ i ≤ N →
      Set.EqOn (fun z ↦ H₁ z i j) (fun z ↦ H₂ z i j) {0}ᶜ := by
    intro N; induction N with
    | zero =>
      intro i j hij _ _; dsimp only
      rw [blockUnitriangular_iff_forall_le.mp (hH₁_bu _) i j (by omega),
        blockUnitriangular_iff_forall_le.mp (hH₂_bu _) i j (by omega)]
    | succ N ih =>
      intro i j hij
      by_cases hle : μ j - μ i ≤ N
      · exact ih i j hle
      · have hsame := eqOn_holomorphic_block_step hq hC hc hU_tri hF₁ hF₂ hH₁d hH₂d hH₁e hH₂e
          heq₁ heq₂ (by omega : μ i < μ j) (fun a b h ↦ ih a b (by omega))
        exact fun z hz ↦ congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, rfl⟩) (hsame hz)
  intro z hz
  obtain ⟨N, hN⟩ := Finite.exists_le fun p : m × m ↦ (μ p.2 - μ p.1).toNat
  ext i j
  rcases lt_or_ge (μ i) (μ j) with hlt | hge
  · apply mul_left_cancel₀ (pow_ne_zero (μ j - μ i).toNat
      (multTheta_div_ne_zero_of_mem_admissibleDomain hz))
    have h1 := hH₁e i j hlt.le hz; have h2 := hH₂e i j hlt.le hz
    dsimp only at h1 h2; rw [h1, h2]
    exact hH_eq N i j ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr (hN (i, j))))
      ((mem_admissibleDomain_iff _ _ _).mp hz).1
  · rw [blockUnitriangular_iff_forall_le.mp (hF₁.blockUnitriangular hz) i j hge,
      blockUnitriangular_iff_forall_le.mp (hF₂.blockUnitriangular hz) i j hge]

private theorem step_holomorphic_summation_upto {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ}
    {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U H : ℂ → Matrix m m ℂ} (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ) (N : ℕ)
    (hH_bu : ∀ z, (H z).BlockUnitriangular μ)
    (hH_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ)
    (hH_zero : ∀ i j, (N : ℤ) < μ j - μ i → ∀ z, H z i j = 0)
    (hH_eq : ∀ s n : ℤ, s < n → n - s ≤ N → ∀ z ≠ 0,
      (H (q * z)).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) * C.val.toSquareBlock μ n -
        ((c : ℂ) ^ (n - s) • C.val.toSquareBlock μ s) *
          (H z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) =
        summationRHS q c μ U H s n z) :
    ∃ H' : ℂ → Matrix m m ℂ,
      (∀ z, (H' z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H' z i j) {0}ᶜ) ∧
      (∀ i j, ((N + 1 : ℕ) : ℤ) < μ j - μ i → ∀ z, H' z i j = 0) ∧
      ∀ s n : ℤ, s < n → n - s ≤ (N + 1 : ℕ) → ∀ z ≠ 0,
        (H' (q * z)).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) * C.val.toSquareBlock μ n -
          ((c : ℂ) ^ (n - s) • C.val.toSquareBlock μ s) *
            (H' z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) =
          summationRHS q c μ U H' s n z := by
  have hex (s : ℤ) := exists_differentiableOn_rescale_mul_sub_mul_eq hq
    (A := (c : ℂ) ^ (s + (N + 1 : ℤ) - s) • C.val.toSquareBlock μ s)
    (B := C.val.toSquareBlock μ (s + (N + 1 : ℤ)))
    (isUnit_smul_toSquareBlock hC (zpow_ne_zero _ c.ne_zero) s)
    (by rw [← coe_leviDiagBlock hC (s + (N + 1 : ℤ))]; exact (leviDiagBlock hC _).isUnit)
    (by
      simpa only [id_eq] using
        hc.nonresonant (i := s) (j := s + (N + 1 : ℤ))
          (show id s < id (s + (N + 1 : ℤ)) by dsimp; omega))
    (Y := summationRHS q c μ U H s (s + (N + 1 : ℤ)))
    (differentiableOn_summationRHS hq c μ hU_diff hH_diff s (s + (N + 1 : ℤ)))
  choose X hXd hXe using hex
  let H' (z : ℂ) : Matrix m m ℂ := H z + ofGradeBlocks μ μ (N + 1) (fun s ↦ X s z)
  have hRHS_eq (s n : ℤ) (hle : n - s ≤ (N + 1 : ℕ)) (z : ℂ) :
      summationRHS q c μ U H' s n z = summationRHS q c μ U H s n z := by
    ext i j; simp only [summationRHS, Matrix.of_apply]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · simp [H', ofGradeBlocks_apply_of_ne μ μ (N + 1) _ (by omega : μ j.val - μ k ≠ (N + 1 : ℤ))]
    · rfl
  refine ⟨H', fun z ↦ blockUnitriangular_iff_forall_le.mpr fun i j hij ↦ by
      simp [H', ofGradeBlocks_apply_of_ne μ μ (N + 1) _ (show μ j - μ i ≠ (N + 1 : ℤ) by omega),
        blockUnitriangular_iff_forall_le.mp (hH_bu z) i j hij],
    fun i j ↦ ?_, fun i j hgt z ↦ by
      simp [H', hH_zero i j (by omega),
        ofGradeBlocks_apply_of_ne μ μ (N + 1) _ (by omega : μ j - μ i ≠ (N + 1 : ℤ))],
    fun s n hsn hle z hz ↦ ?_⟩
  · by_cases hgap : μ j - μ i = (N + 1 : ℤ)
    · have hfn : (fun z ↦ H' z i j) = fun z ↦ H z i j + X (μ i) z ⟨i, rfl⟩ ⟨j, by omega⟩ := by
        funext z; simp [H', ofGradeBlocks_apply_of_eq μ μ (N + 1) _ hgap]
      rw [hfn]; exact (hH_diff i j).add (hXd (μ i) ⟨i, rfl⟩ ⟨j, by omega⟩)
    · have hfn : (fun z ↦ H' z i j) = fun z ↦ H z i j := by
        funext z; simp [H', ofGradeBlocks_apply_of_ne μ μ (N + 1) _ hgap]
      rw [hfn]; exact hH_diff i j
  · rw [hRHS_eq s n hle z]
    by_cases hle' : n - s ≤ N
    · have hblk (w : ℂ) : (H' w).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) =
          (H w).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) := Matrix.ext fun a b ↦ by
        simp [H', ofGradeBlocks_apply_of_ne μ μ (N + 1) _
          (by omega : μ b.val - μ a.val ≠ (N + 1 : ℤ))]
      rw [hblk (q * z), hblk z]; exact hH_eq s n hsn hle' z hz
    · have hn : n = s + (N + 1 : ℤ) := by omega
      subst hn
      have hblk (w : ℂ) : (H' w).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = s + (N + 1 : ℤ)) =
          X s w := Matrix.ext fun a b ↦ by
        simpa only [H', Matrix.toBlock_apply, Matrix.add_apply, hH_zero a.val b.val (by omega) w,
          zero_add] using congrArg (fun M ↦ M a b)
            (ofGradeBlocks_toBlock μ μ (N + 1) (fun t ↦ X t w) s)
      rw [hblk (q * z), hblk z]; exact hXe s z hz

private theorem exists_holomorphic_summation_upto {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ}
    {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U : ℂ → Matrix m m ℂ} (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ) (N : ℕ) :
    ∃ H : ℂ → Matrix m m ℂ,
      (∀ z, (H z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) ∧
      (∀ i j, (N : ℤ) < μ j - μ i → ∀ z, H z i j = 0) ∧
      ∀ s n : ℤ, s < n → n - s ≤ N → ∀ z ≠ 0,
        (H (q * z)).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) * C.val.toSquareBlock μ n -
          ((c : ℂ) ^ (n - s) • C.val.toSquareBlock μ s) *
            (H z).toBlock (fun a ↦ μ a = s) (fun b ↦ μ b = n) =
          summationRHS q c μ U H s n z := by
  induction N with
  | zero =>
    exact ⟨fun _ ↦ 1, fun _ ↦ blockUnitriangular_one, fun _ _ ↦ differentiableOn_const _,
      fun i j h _ ↦ Matrix.one_apply_ne (fun heq ↦ by subst heq; omega),
      fun _ _ hsn hle ↦ (by omega)⟩
  | succ N ih =>
    obtain ⟨H, hH_bu, hH_diff, hH_zero, hH_eq⟩ := ih
    exact step_holomorphic_summation_upto hq hC hc hU_diff N hH_bu hH_diff hH_zero hH_eq

/-- **Existence of the meromorphic summation gauge.** For contracting `q : ℂˣ`, an admissible
direction `c : ℂˣ`, a Levi matrix `C ∈ leviSubgroup μ ℂ`, and a strictly block upper triangular
perturbation `U` holomorphic on `ℂˣ`, there exists a gauge `F : ℂ → Matrix m m ℂ` satisfying
`HasSlopePoleBound q μ c F` and `F (q * z) * A₀ z = (A₀ z + U z) * F z` on
`admissibleDomain q c`. -/
theorem exists_hasSlopePoleBound_gauge {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ}
    {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U : ℂ → Matrix m m ℂ} (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ) :
    ∃ F : ℂ → Matrix m m ℂ,
      HasSlopePoleBound q μ c F ∧
      ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
        F (q * z) * scaleRowsBySlopeFun μ C.val z =
          (scaleRowsBySlopeFun μ C.val z + U z) * F z := by
  obtain ⟨N, hN⟩ := Finite.exists_le fun p : m × m ↦ (μ p.2 - μ p.1).toNat
  obtain ⟨H, hH_bu, hH_diff, _, hH_eq⟩ := exists_holomorphic_summation_upto hq hC hc hU_diff N
  let F (z : ℂ) : Matrix m m ℂ :=
    Matrix.of fun i j ↦ H z i j / multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat
  have hF_bu (z : ℂ) (_ : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) : (F z).BlockUnitriangular μ :=
    blockUnitriangular_iff_forall_le.mpr fun i j hij ↦ by
      simp [F, show (μ j - μ i).toNat = 0 by omega,
        blockUnitriangular_iff_forall_le.mp (hH_bu z) i j hij]
  have hHF (i j : m) (_ : μ i ≤ μ j) :
      Set.EqOn (fun z ↦ multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j)
        (fun z ↦ H z i j) (admissibleDomain (q : ℂ) (c : ℂ)) := fun z hz ↦ by
    dsimp only [F, Matrix.of_apply]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (multTheta_div_ne_zero_of_mem_admissibleDomain hz))
  refine ⟨F, (hasSlopePoleBound_iff q μ c F).mpr
      ⟨hF_bu, fun i j hij ↦ ⟨fun z ↦ H z i j, hH_diff i j, hHF i j hij.le⟩⟩,
    fun z hz ↦ gauge_eq_of_theta_block_eq q c (mem_leviSubgroup μ |>.mp hC) hU_tri hF_bu hHF hz
      fun s n hsn ↦ ?_⟩
  by_cases hne : (∃ i : m, μ i = s) ∧ (∃ j : m, μ j = n)
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hne
    exact hH_eq (μ i) (μ j) hsn ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr (hN (i, j)))) z
      ((mem_admissibleDomain_iff _ _ _).mp hz).1
  · ext a b
    rcases not_and_or.mp hne with h | h
    · exact (h ⟨a.val, a.property⟩).elim
    · exact (h ⟨b.val, b.property⟩).elim

/-- The canonical meromorphic summation gauge from `scaleRowsBySlopeFun μ C.val` to
`scaleRowsBySlopeFun μ C.val + U` along an admissible direction `c`. -/
def summationGauge {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U : ℂ → Matrix m m ℂ} (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ) :
    ℂ → Matrix m m ℂ :=
  (exists_hasSlopePoleBound_gauge hq hC hc hU_tri hU_diff).choose

/-- `summationGauge` satisfies `HasSlopePoleBound q μ c`. -/
theorem hasSlopePoleBound_summationGauge {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U : ℂ → Matrix m m ℂ} (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ) :
    HasSlopePoleBound q μ c (summationGauge hq hC hc hU_tri hU_diff) :=
  (exists_hasSlopePoleBound_gauge hq hC hc hU_tri hU_diff).choose_spec.1

/-- `summationGauge` solves the gauge equation on `admissibleDomain q c`. -/
theorem summationGauge_mul_eq {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U : ℂ → Matrix m m ℂ} (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ)
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    summationGauge hq hC hc hU_tri hU_diff (q * z) * scaleRowsBySlopeFun μ C.val z =
      (scaleRowsBySlopeFun μ C.val z + U z) * summationGauge hq hC hc hU_tri hU_diff z :=
  (exists_hasSlopePoleBound_gauge hq hC hc hU_tri hU_diff).choose_spec.2 z hz

/-- Any pole-bounded gauge from `A₀` to `A₀ + U` agrees with `summationGauge` on
`admissibleDomain q c`. -/
theorem eqOn_summationGauge {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U F : ℂ → Matrix m m ℂ} (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ)
    (hF : HasSlopePoleBound q μ c F)
    (heq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F (q * z) * scaleRowsBySlopeFun μ C.val z = (scaleRowsBySlopeFun μ C.val z + U z) * F z) :
    Set.EqOn F (summationGauge hq hC hc hU_tri hU_diff) (admissibleDomain (q : ℂ) (c : ℂ)) :=
  eqOn_of_hasSlopePoleBound_gauge hq ((mem_leviSubgroup μ).mp hC) hc hU_tri hF
    (hasSlopePoleBound_summationGauge hq hC hc hU_tri hU_diff) heq
    (fun _ hz ↦ summationGauge_mul_eq hq hC hc hU_tri hU_diff hz)

/-- For zero perturbation, `summationGauge` equals the identity on `admissibleDomain q c`. -/
theorem summationGauge_zero {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c) :
    Set.EqOn (summationGauge hq hC hc (U := 0) (fun _ _ _ _ _ ↦ rfl)
        (fun _ _ ↦ differentiableOn_const 0))
      (fun _ ↦ 1) (admissibleDomain (q : ℂ) (c : ℂ)) :=
  (eqOn_summationGauge hq hC hc _ _ (hasSlopePoleBound_one q μ c) fun _ _ ↦ by simp).symm

/-- `summationGauge` depends only on the class of `c` in `ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem summationGauge_eqOn_of_quotientGroup_mk_eq {q c₁ c₂ : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂)
    (hc₁ : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c₁)
    (hc₂ : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c₂)
    {U : ℂ → Matrix m m ℂ} (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ) :
    Set.EqOn (summationGauge hq hC hc₁ hU_tri hU_diff)
      (summationGauge hq hC hc₂ hU_tri hU_diff) (admissibleDomain (q : ℂ) (c₁ : ℂ)) := by
  have hadm := admissibleDomain_eq_of_quotientGroup_mk_eq hmk
  rw [hadm]
  exact eqOn_summationGauge hq hC hc₂ hU_tri hU_diff
    ((hasSlopePoleBound_iff_of_quotientGroup_mk_eq μ hmk _).mp
      (hasSlopePoleBound_summationGauge hq hC hc₁ hU_tri hU_diff))
    fun _ hz ↦ summationGauge_mul_eq hq hC hc₁ hU_tri hU_diff (hadm.symm ▸ hz)

/-- The relative gauge `F_{V,c} * F_{U,c}⁻¹` satisfies `HasSlopePoleBound q μ c`. -/
theorem hasSlopePoleBound_summationGauge_mul_inv {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U V : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ)
    (hV_tri : ∀ z ≠ 0, (V z).StrictBlockTriangular μ)
    (hV_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ V z i j) {0}ᶜ) :
    HasSlopePoleBound q μ c (fun z ↦
      summationGauge hq hC hc hV_tri hV_diff z *
        (summationGauge hq hC hc hU_tri hU_diff z)⁻¹) :=
  (hasSlopePoleBound_summationGauge hq hC hc hV_tri hV_diff).mul
    (hasSlopePoleBound_summationGauge hq hC hc hU_tri hU_diff).inv

/-- The relative gauge `F_{V,c} * F_{U,c}⁻¹` intertwines `A₀ + U` and `A₀ + V` on
`admissibleDomain q c`. -/
theorem summationGauge_mul_inv_gauge_eq {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U V : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ)
    (hV_tri : ∀ z ≠ 0, (V z).StrictBlockTriangular μ)
    (hV_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ V z i j) {0}ᶜ)
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    let FU := summationGauge hq hC hc hU_tri hU_diff
    let FV := summationGauge hq hC hc hV_tri hV_diff
    (FV (q * z) * (FU (q * z))⁻¹) * (scaleRowsBySlopeFun μ C.val z + U z) =
      (scaleRowsBySlopeFun μ C.val z + V z) * (FV z * (FU z)⁻¹) := by
  intro FU FV
  have hqz := (mul_mem_admissibleDomain_iff q.ne_zero c.ne_zero).mpr hz
  have hFU := hasSlopePoleBound_summationGauge hq hC hc hU_tri hU_diff
  have heqU := summationGauge_mul_eq hq hC hc hU_tri hU_diff hz
  have heqV := summationGauge_mul_eq hq hC hc hV_tri hV_diff hz
  have hstep : (FU (q * z))⁻¹ * (scaleRowsBySlopeFun μ C.val z + U z) =
      scaleRowsBySlopeFun μ C.val z * (FU z)⁻¹ := by
    calc (FU (q * z))⁻¹ * (scaleRowsBySlopeFun μ C.val z + U z)
        = (FU (q * z))⁻¹ * ((scaleRowsBySlopeFun μ C.val z + U z) * FU z) * (FU z)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ (hFU.blockUnitriangular hz).isUnit_det, Matrix.mul_one]
      _ = (FU (q * z))⁻¹ * (FU (q * z) * scaleRowsBySlopeFun μ C.val z) * (FU z)⁻¹ := by
            rw [← heqU]
      _ = scaleRowsBySlopeFun μ C.val z * (FU z)⁻¹ := by
            rw [← Matrix.mul_assoc (FU (q * z))⁻¹,
              Matrix.nonsing_inv_mul _ (hFU.blockUnitriangular hqz).isUnit_det, Matrix.one_mul]
  rw [Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, heqV, Matrix.mul_assoc]

/-- Any pole-bounded gauge from `A₀ + U` to `A₀ + V` agrees with `F_{V,c} * F_{U,c}⁻¹` on
`admissibleDomain q c`. -/
theorem eqOn_summationGauge_mul_inv {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q id (fun s : ℤ ↦ C.val.toSquareBlock μ s) c)
    {U V G : ℂ → Matrix m m ℂ}
    (hU_tri : ∀ z ≠ 0, (U z).StrictBlockTriangular μ)
    (hU_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ U z i j) {0}ᶜ)
    (hV_tri : ∀ z ≠ 0, (V z).StrictBlockTriangular μ)
    (hV_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ V z i j) {0}ᶜ)
    (hG : HasSlopePoleBound q μ c G)
    (heq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      G (q * z) * (scaleRowsBySlopeFun μ C.val z + U z) =
        (scaleRowsBySlopeFun μ C.val z + V z) * G z) :
    Set.EqOn G (fun z ↦
      summationGauge hq hC hc hV_tri hV_diff z *
        (summationGauge hq hC hc hU_tri hU_diff z)⁻¹) (admissibleDomain (q : ℂ) (c : ℂ)) := by
  let FU := summationGauge hq hC hc hU_tri hU_diff
  have hFU := hasSlopePoleBound_summationGauge hq hC hc hU_tri hU_diff
  have hGF := eqOn_summationGauge hq hC hc hV_tri hV_diff (hG.mul hFU) fun z hz ↦ by
    rw [Matrix.mul_assoc, summationGauge_mul_eq hq hC hc hU_tri hU_diff hz,
      ← Matrix.mul_assoc, heq z hz, Matrix.mul_assoc]
  intro z hz
  have := congrArg (· * (FU z)⁻¹) (hGF hz)
  dsimp only at this ⊢
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hFU.blockUnitriangular hz).isUnit_det,
    Matrix.mul_one] at this

end Summation

end TauCeti
