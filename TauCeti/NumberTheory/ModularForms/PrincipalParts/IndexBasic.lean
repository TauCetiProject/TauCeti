/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Raising one entry of the exponent: the exact gauge sequence

Let `η` be an exponent for a representation `ρ` of `SL₂(ℤ)` and let `P_η` be the inclusive
principal-part map on weak forms of weight `k` for `ρ`, with values in
`PP = ι → ℕ →₀ ℂ`; in row `j` the degree-`n` entry of `P_η F` is the coefficient `a_F(-n)` in
the gauge `η`. For a fixed index `j` put `η' = η + e_j`. On `PP` let `C_j = raisePoleOrder j`
multiply row `j` by `q⁻¹`, and let `R_j = lowerPoleOrder j` multiply row `j` by `q` and discard
the resulting term of positive degree. Then `R_j C_j = 1`, `R_j e_j = 0` and
`p = C_j R_j p + p_j(0) e_j`, where `e_j ∈ PP` is the constant vector in row `j`. The two gauges
are related by

`P_η' F = C_j (P_η F) + a_F(1) e_j` and `R_j (P_η' F) = P_η F`,

where `a_F(1)` is the coefficient of row `j` at index `1` in the gauge `η`
(`gaugePrincipalMap_add_single_apply`, `lowerPoleOrder_gaugePrincipalMap_add_single`).

These identities give the exact sequence

`0 → ker P_η' → ker P_η → ℂ → PP ⧸ range P_η' → PP ⧸ range P_η → 0`,

whose maps are the inclusion, `F ↦ a_F(1)`, `t ↦ [t e_j]` and the map induced by `R_j`. It holds
without any finiteness assumption. Consequently:

* `ker P_η' = ker P_η ⊓ ker a(1)` (`ker_gaugePrincipalMap_add_single`);
* the kernels of `P_η` and `P_η'` are finite-dimensional together, and so are their cokernels;
* when they are, the index `dim ker - dim coker` drops by exactly one
  (`index_gaugePrincipalMap_add_single`);
* `P_η'` is surjective exactly when `P_η` is surjective and some `H ∈ ker P_η` has
  `a_H(1) ≠ 0`; such an `H` also makes `dim ker P_η' = dim ker P_η - 1`.

Raising an arbitrary entry need not preserve surjectivity: the nonzero coefficient of a kernel
element is what does. These steps are the inductive step of the construction of an exponent with
bijective principal-part map; no index formula or analytic existence result is used here.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, Contrib. Math. Comput. Sci. 8,
  Springer, 2014, 247–286 (arXiv:1310.4458), §3.2 and Theorem 3.2.
-/

public noncomputable section

open Function Module
open scoped MatrixGroups

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [DecidableEq ι]

/-! ### Shifting one row of a principal part -/

/-- Multiplication of row `j` of a principal part by `q⁻¹`: in row `j` the entry of degree `n`
moves to degree `n + 1` and the constant term becomes zero; the other rows are unchanged. -/
def raisePoleOrder (j : ι) : (ι → ℕ →₀ ℂ) →ₗ[ℂ] ι → ℕ →₀ ℂ :=
  LinearMap.piMap (update (fun _ ↦ LinearMap.id) j (Finsupp.lmapDomain ℂ ℂ Nat.succ))

/-- Multiplication of row `j` of a principal part by `q`, discarding the term of positive degree:
in row `j` the entry of degree `n + 1` moves to degree `n`; the other rows are unchanged. -/
def lowerPoleOrder (j : ι) : (ι → ℕ →₀ ℂ) →ₗ[ℂ] ι → ℕ →₀ ℂ :=
  LinearMap.piMap
    (update (fun _ ↦ LinearMap.id) j (Finsupp.lcomapDomain Nat.succ Nat.succ_injective))

@[simp]
theorem raisePoleOrder_apply_self_zero (j : ι) (p : ι → ℕ →₀ ℂ) :
    raisePoleOrder j p j 0 = 0 := by
  simpa [raisePoleOrder] using Finsupp.mapDomain_of_notMem_range (p j) 0 (by simp)

@[simp]
theorem raisePoleOrder_apply_self_succ (j : ι) (p : ι → ℕ →₀ ℂ) (n : ℕ) :
    raisePoleOrder j p j (n + 1) = p j n := by
  simpa [raisePoleOrder] using Finsupp.mapDomain_apply_of_injective Nat.succ_injective (p j) n

@[simp]
theorem raisePoleOrder_apply_of_ne {i j : ι} (h : i ≠ j) (p : ι → ℕ →₀ ℂ) :
    raisePoleOrder j p i = p i := by
  simp [raisePoleOrder, h]

@[simp]
theorem lowerPoleOrder_apply_self (j : ι) (p : ι → ℕ →₀ ℂ) (n : ℕ) :
    lowerPoleOrder j p j n = p j (n + 1) := by
  simp [lowerPoleOrder]

@[simp]
theorem lowerPoleOrder_apply_of_ne {i j : ι} (h : i ≠ j) (p : ι → ℕ →₀ ℂ) :
    lowerPoleOrder j p i = p i := by
  simp [lowerPoleOrder, h]

/-- `R_j C_j = 1`. -/
@[simp]
theorem lowerPoleOrder_raisePoleOrder (j : ι) (p : ι → ℕ →₀ ℂ) :
    lowerPoleOrder j (raisePoleOrder j p) = p := by
  funext i
  ext n
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- `R_j e_j = 0`: lowering row `j` discards its constant term. -/
@[simp]
theorem lowerPoleOrder_single_zero (j : ι) (t : ℂ) :
    lowerPoleOrder j (Pi.single j (Finsupp.single 0 t)) = 0 := by
  funext i
  ext n
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- `p = C_j R_j p + p_j(0) e_j`. -/
theorem raisePoleOrder_lowerPoleOrder_add_single (j : ι) (p : ι → ℕ →₀ ℂ) :
    raisePoleOrder j (lowerPoleOrder j p) + Pi.single j (Finsupp.single 0 (p j 0)) = p := by
  funext i
  ext n
  rcases eq_or_ne i j with rfl | h
  · rcases n with _ | n <;> simp
  · simp [h]

/-- `R_j` is surjective, with right inverse `C_j`. -/
theorem lowerPoleOrder_surjective (j : ι) : Surjective (lowerPoleOrder j) :=
  fun p ↦ ⟨raisePoleOrder j p, lowerPoleOrder_raisePoleOrder j p⟩

/-- `ker R_j` is the line spanned by `e_j`. -/
theorem ker_lowerPoleOrder (j : ι) :
    LinearMap.ker (lowerPoleOrder j) = ℂ ∙ Pi.single j (Finsupp.single 0 1) := by
  ext p
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨p j 0, ?_⟩
    have hp := raisePoleOrder_lowerPoleOrder_add_single j p
    rw [h, map_zero, zero_add] at hp
    rw [← Pi.single_smul, Finsupp.smul_single_one, hp]
  · rintro ⟨t, rfl⟩
    rw [← Pi.single_smul, Finsupp.smul_single_one, lowerPoleOrder_single_zero]

/-! ### The principal parts in the gauges `η` and `η + e_j` -/

variable [Fintype ι] {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ} (hη : IsExponent ρ η) (j : ι)

local notation "P₀" => gaugePrincipalMap k ρ η hη
local notation "P₁" => gaugePrincipalMap k ρ (η + Pi.single j 1) (hη.add_single j)
local notation "PP" => ι → ℕ →₀ ℂ

/-- **Raising one entry of the exponent.** In the gauge `η + e_j`, row `j` of the principal part
is row `j` in the gauge `η` multiplied by `q⁻¹`, plus the old coefficient `a_F(1)` as its constant
term; the other rows are unchanged. -/
theorem gaugePrincipalMap_add_single_apply (F : vectorWeakForms k ρ) :
    P₁ F = raisePoleOrder j (P₀ F) + Pi.single j (Finsupp.single 0 (gaugeCoeff η F j 1)) := by
  funext i
  ext n
  have hm := (mem_vectorWeakForms_iff.mp F.property).meromorphicAt_cuspFunction_gaugeComponent hη i
  rw [gaugePrincipalMap_apply, gaugeCoeff_add_single hm]
  rcases eq_or_ne i j with rfl | h
  · rcases n with _ | n <;> simp
  · simp [h]

/-- `R_j (P_(η + e_j) F) = P_η F`. -/
theorem lowerPoleOrder_gaugePrincipalMap_add_single (F : vectorWeakForms k ρ) :
    lowerPoleOrder j (P₁ F) = P₀ F := by
  rw [gaugePrincipalMap_add_single_apply, map_add, lowerPoleOrder_raisePoleOrder,
    lowerPoleOrder_single_zero, add_zero]

/-- `R_j ∘ P_(η + e_j) = P_η` as linear maps. -/
theorem lowerPoleOrder_comp_gaugePrincipalMap_add_single :
    lowerPoleOrder j ∘ₗ P₁ = P₀ :=
  LinearMap.ext (lowerPoleOrder_gaugePrincipalMap_add_single hη j)

/-- The constant term of row `j` in the gauge `η + e_j` is the coefficient `a_F(1)` of row `j`
in the gauge `η`. -/
theorem gaugePrincipalMap_add_single_apply_self_zero (F : vectorWeakForms k ρ) :
    P₁ F j 0 = gaugeCoeff η F j 1 := by
  simp [gaugePrincipalMap_add_single_apply hη j]

/-- `ker P_(η + e_j) = ker P_η ⊓ ker a(1)`: a weak form has zero principal part in the gauge
`η + e_j` exactly when it has zero principal part in the gauge `η` and its coefficient of row
`j` at index `1` vanishes. -/
theorem ker_gaugePrincipalMap_add_single :
    LinearMap.ker P₁ = LinearMap.ker P₀ ⊓ LinearMap.ker (gaugeCoeffLinearMap k ρ η hη j 1) := by
  ext F
  simp only [LinearMap.mem_ker, Submodule.mem_inf, gaugeCoeffLinearMap_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  · rw [← lowerPoleOrder_gaugePrincipalMap_add_single hη j, h, map_zero]
  · rw [← gaugePrincipalMap_add_single_apply_self_zero hη j, h]
    simp
  · rw [gaugePrincipalMap_add_single_apply hη j, h₀, h₁]
    simp

/-- `ker P_(η + e_j) ≤ ker P_η`. -/
theorem ker_gaugePrincipalMap_add_single_le : LinearMap.ker P₁ ≤ LinearMap.ker P₀ := by
  rw [ker_gaugePrincipalMap_add_single]
  exact inf_le_left

/-- `R_j` maps `range P_(η + e_j)` into `range P_η`. -/
theorem range_gaugePrincipalMap_add_single_le_comap :
    LinearMap.range P₁ ≤ (LinearMap.range P₀).comap (lowerPoleOrder j) := by
  rintro _ ⟨F, rfl⟩
  exact ⟨F, (lowerPoleOrder_gaugePrincipalMap_add_single hη j F).symm⟩

/-- The map `PP ⧸ range P_(η + e_j) → PP ⧸ range P_η` induced by `R_j`. -/
def gaugeCokernelLower : (PP ⧸ LinearMap.range P₁) →ₗ[ℂ] PP ⧸ LinearMap.range P₀ :=
  (LinearMap.range P₁).mapQ (LinearMap.range P₀) (lowerPoleOrder j)
    (range_gaugePrincipalMap_add_single_le_comap hη j)

@[simp]
theorem gaugeCokernelLower_mk (p : PP) :
    gaugeCokernelLower (k := k) hη j (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (lowerPoleOrder j p) := by
  rw [gaugeCokernelLower, Submodule.mapQ_apply]

local notation "f₁" => LinearMap.domRestrict (gaugeCoeffLinearMap k ρ η hη j 1) (LinearMap.ker P₀)
local notation "f₂" => Submodule.mkQ (LinearMap.range P₁) ∘ₗ
  LinearMap.toSpanSingleton ℂ PP (Pi.single j (Finsupp.single 0 1))

omit [Fintype ι] in
private theorem toSpanSingleton_single_apply (t : ℂ) :
    LinearMap.toSpanSingleton ℂ PP (Pi.single j (Finsupp.single 0 1)) t =
      Pi.single j (Finsupp.single 0 t) := by
  rw [LinearMap.toSpanSingleton_apply, ← Pi.single_smul, Finsupp.smul_single_one]

/-- Exactness at `ker P_η`: the inclusion of `ker P_(η + e_j)` and the coefficient `a(1)` of
row `j`. -/
theorem exact_inclusion_gaugeCoeff :
    Exact (Submodule.inclusion (ker_gaugePrincipalMap_add_single_le hη j)) f₁ := by
  rw [LinearMap.exact_iff, LinearMap.ker_domRestrict, Submodule.range_inclusion,
    ker_gaugePrincipalMap_add_single hη j]
  simp

/-- Exactness at `ℂ`: a multiple `t e_j` is a principal part in the gauge `η + e_j` exactly
when `t = a_H(1)` for some `H ∈ ker P_η`. -/
theorem exact_gaugeCoeff_mkQ : Exact f₁ f₂ := by
  intro t
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    toSpanSingleton_single_apply]
  constructor
  · rintro ⟨F, hF⟩
    have hF₀ : F ∈ LinearMap.ker P₀ := by
      rw [LinearMap.mem_ker, ← lowerPoleOrder_gaugePrincipalMap_add_single hη j, hF,
        lowerPoleOrder_single_zero]
    refine ⟨⟨F, hF₀⟩, ?_⟩
    rw [LinearMap.domRestrict_apply, gaugeCoeffLinearMap_apply,
      ← gaugePrincipalMap_add_single_apply_self_zero hη j, hF]
    simp
  · rintro ⟨⟨H, hH⟩, rfl⟩
    refine ⟨H, ?_⟩
    rw [gaugePrincipalMap_add_single_apply hη j, LinearMap.mem_ker.mp hH]
    simp

/-- Exactness at `PP ⧸ range P_(η + e_j)`: a class is killed by `R_j` exactly when it is the
class of a multiple of `e_j`. -/
theorem exact_mkQ_gaugeCokernelLower : Exact f₂ (gaugeCokernelLower hη j) := by
  intro x
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, gaugeCokernelLower_mk, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨p j 0 - gaugeCoeff η F j 1, ?_⟩
    rw [LinearMap.comp_apply, toSpanSingleton_single_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    refine ⟨-F, ?_⟩
    have h := raisePoleOrder_lowerPoleOrder_add_single j p
    rw [map_neg, gaugePrincipalMap_add_single_apply hη j, hF, Finsupp.single_sub, Pi.single_sub]
    generalize raisePoleOrder j (lowerPoleOrder j p) = X at h ⊢
    generalize p j 0 = ε at h ⊢
    subst h
    abel
  · rintro ⟨t, ht⟩
    rw [LinearMap.comp_apply, toSpanSingleton_single_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at ht
    obtain ⟨F, hF⟩ := ht
    refine ⟨-F, ?_⟩
    rw [map_neg, ← lowerPoleOrder_gaugePrincipalMap_add_single hη j, hF]
    simp

/-- Exactness at `PP ⧸ range P_η`: the map induced by `R_j` is surjective. -/
theorem gaugeCokernelLower_surjective : Surjective (gaugeCokernelLower (k := k) hη j) := by
  intro x
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨Submodule.Quotient.mk (raisePoleOrder j p), by simp⟩

/-! ### Consequences: finiteness, index and surjectivity -/

/-- The kernels of `P_η` and `P_(η + e_j)` are finite-dimensional together. -/
theorem finiteDimensional_ker_gaugePrincipalMap_add_single_iff :
    FiniteDimensional ℂ (LinearMap.ker P₁) ↔ FiniteDimensional ℂ (LinearMap.ker P₀) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ Submodule.finiteDimensional_of_le
    (ker_gaugePrincipalMap_add_single_le hη j)⟩
  refine Module.Finite.of_exact (M := LinearMap.ker P₁) (N := LinearMap.ker P₀)
    (P := LinearMap.range f₁)
    (f := Submodule.inclusion (ker_gaugePrincipalMap_add_single_le hη j))
    (g := LinearMap.rangeRestrict f₁) ?_ (LinearMap.surjective_rangeRestrict _)
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict,
    (exact_inclusion_gaugeCoeff hη j).linearMap_ker_eq]

/-- The cokernels of `P_η` and `P_(η + e_j)` are finite-dimensional together. -/
theorem finiteDimensional_quotient_range_gaugePrincipalMap_add_single_iff :
    FiniteDimensional ℂ (PP ⧸ LinearMap.range P₁) ↔
      FiniteDimensional ℂ (PP ⧸ LinearMap.range P₀) :=
  ⟨fun _ ↦ Module.Finite.of_surjective _ (gaugeCokernelLower_surjective hη j),
    fun _ ↦ Module.Finite.of_exact (exact_mkQ_gaugeCokernelLower hη j)
      (gaugeCokernelLower_surjective hη j)⟩

/-- **The index drops by one.** If the kernel and cokernel of `P_η` are finite-dimensional, then
`index P_(η + e_j) = index P_η - 1`, where the index is `dim ker - dim coker`. -/
theorem index_gaugePrincipalMap_add_single [FiniteDimensional ℂ (LinearMap.ker P₀)]
    [FiniteDimensional ℂ (PP ⧸ LinearMap.range P₀)] :
    LinearMap.index P₁ = LinearMap.index P₀ - 1 := by
  have := (finiteDimensional_ker_gaugePrincipalMap_add_single_iff hη j).2 ‹_›
  have := (finiteDimensional_quotient_range_gaugePrincipalMap_add_single_iff hη j).2 ‹_›
  have : FiniteDimensional ℂ (LinearMap.ker (lowerPoleOrder j)) := by
    rw [ker_lowerPoleOrder]
    infer_instance
  have : FiniteDimensional ℂ (PP ⧸ LinearMap.range (lowerPoleOrder j)) := by
    rw [LinearMap.range_eq_top.2 (lowerPoleOrder_surjective j)]
    infer_instance
  rw [← lowerPoleOrder_comp_gaugePrincipalMap_add_single hη j, LinearMap.index_comp,
    LinearMap.index_of_surjective (lowerPoleOrder_surjective j), ker_lowerPoleOrder,
    finrank_span_singleton (by simp)]
  ring

/-- A kernel element `H` of `P_η` with `a_H(1) ≠ 0` makes the coefficient map onto `ℂ`
surjective. -/
private theorem gaugeCoeff_domRestrict_surjective {H : vectorWeakForms k ρ}
    (hH : H ∈ LinearMap.ker P₀) (h₁ : gaugeCoeff η H j 1 ≠ 0) : Surjective f₁ := by
  intro t
  refine ⟨(t / gaugeCoeff η H j 1) • ⟨H, hH⟩, ?_⟩
  rw [map_smul, LinearMap.domRestrict_apply, gaugeCoeffLinearMap_apply, smul_eq_mul,
    div_mul_cancel₀ _ h₁]

/-- **Surjectivity after raising one entry.** `P_(η + e_j)` is surjective exactly when `P_η` is
surjective and some `H ∈ ker P_η` has a nonzero coefficient `a_H(1)` in row `j`. -/
theorem gaugePrincipalMap_add_single_surjective_iff :
    Surjective P₁ ↔ Surjective P₀ ∧ ∃ H ∈ LinearMap.ker P₀, gaugeCoeff η H j 1 ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun p ↦ ?_, ?_⟩
    · obtain ⟨F, hF⟩ := h (raisePoleOrder j p)
      exact ⟨F, by rw [← lowerPoleOrder_gaugePrincipalMap_add_single hη j, hF,
        lowerPoleOrder_raisePoleOrder]⟩
    · obtain ⟨H, hH⟩ := h (Pi.single j (Finsupp.single 0 1))
      refine ⟨H, ?_, ?_⟩
      · rw [LinearMap.mem_ker, ← lowerPoleOrder_gaugePrincipalMap_add_single hη j, hH,
          lowerPoleOrder_single_zero]
      · rw [← gaugePrincipalMap_add_single_apply_self_zero hη j, hH]
        simp
  · rintro ⟨h, H, hH, h₁⟩ p
    have hf₂ (t : ℂ) : f₂ t = 0 :=
      (exact_gaugeCoeff_mkQ hη j t).2 (gaugeCoeff_domRestrict_surjective hη j hH h₁ t)
    obtain ⟨t, ht⟩ := (exact_mkQ_gaugeCokernelLower hη j (Submodule.Quotient.mk p)).1 (by
      obtain ⟨F, hF⟩ := h (lowerPoleOrder j p)
      rw [gaugeCokernelLower_mk, Submodule.Quotient.mk_eq_zero]
      exact ⟨F, hF⟩)
    rw [hf₂, eq_comm, Submodule.Quotient.mk_eq_zero] at ht
    exact ht

/-- A kernel element `H` of `P_η` with `a_H(1) ≠ 0` lowers the kernel dimension by one:
`dim ker P_(η + e_j) + 1 = dim ker P_η`. -/
theorem finrank_ker_gaugePrincipalMap_add_single_add_one
    [FiniteDimensional ℂ (LinearMap.ker P₀)] {H : vectorWeakForms k ρ}
    (hH : H ∈ LinearMap.ker P₀) (h₁ : gaugeCoeff η H j 1 ≠ 0) :
    finrank ℂ (LinearMap.ker P₁) + 1 = finrank ℂ (LinearMap.ker P₀) := by
  have h := LinearMap.finrank_range_add_finrank_ker (V := LinearMap.ker P₀) f₁
  rw [LinearMap.range_eq_top.2 (gaugeCoeff_domRestrict_surjective hη j hH h₁), finrank_top,
    Module.finrank_self, (exact_inclusion_gaugeCoeff hη j).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)] at h
  omega

end TauCeti.PrincipalPartsOfVectorValuedModularForms
