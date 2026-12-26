/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond.Trace
public import TauCeti.NumberTheory.ModularForms.Degeneracy.Gamma0
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Wohlfahrt

/-!
# Parabolic congruence characters

In the character formulation of Ihara's lemma, the compact curve imposes vanishing on
cusp stabilizers. A congruence character killing all matrices of trace two vanishes on
the principal subgroup at the original level by the strict form of Wohlfahrt's theorem.
For `Γ₁(N)` this already forces the character to vanish, even with coefficients of
characteristic dividing `N`. For `Γ₀(N)` the remaining characters factor through the
diamond group `(ℤ/N)ˣ`. At cyclic level we also give the exact conditions on a diamond
character to kill all matrices of absolute trace at most two.

For a pair of characters killing trace-two elements and agreeing along the two
degeneracy maps, it suffices to prove that the second character restricts to a
congruence character on the principal subgroup.
Under this condition both characters vanish at `Γ₁` level and they agree at `Γ₀` level.
We use the difference of pullbacks convention here.

## References

* K. A. Ribet, *Congruence relations between modular forms*, §4, Theorems 4.1 and 4.3.
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, §§4.5–4.6.
-/

public section

open Matrix
open scoped MatrixGroups

namespace CongruenceSubgroup

variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
  {Γ : Subgroup SL(2, ℤ)} {N : ℕ}

/-- A congruence character on a group containing `Γ(N)` vanishes on `Γ(N)` if it kills
the trace-two elements. In particular there is no need to pass to a multiple of `N`. -/
theorem mem_congruenceClassesOfLevel_of_trace_eq_two (hΓ : Gamma N ≤ Γ)
    {ψ : Additive Γ →+ A} (hψ : ψ ∈ congruenceClasses Γ R A)
    (htr : ∀ g : Γ, g.val.val.trace = 2 → ψ (Additive.ofMul g) = 0) :
    ψ ∈ congruenceClassesOfLevel Γ R A N := by
  by_cases hN : N = 0
  · simp only [hN, congruenceClassesOfLevel_zero, Submodule.mem_top]
  let K := (AddMonoidHom.toMultiplicativeRight ψ).ker
  have hK : IsCongruenceSubgroup (K.map Γ.subtype) := by
    obtain ⟨m, hm, hNm, hψm⟩ := (mem_congruenceClasses_iff_exists_dvd hN).mp hψ
    refine ⟨m, hm.ne', ?_⟩
    exact (Subgroup.map_subgroupOf_eq_of_le
      ((Gamma_le_Gamma_of_dvd hNm).trans hΓ)).symm.le.trans
      (Subgroup.map_mono (mem_congruenceClassesOfLevel_iff_le_ker.mp hψm))
  rw [mem_congruenceClassesOfLevel_iff_le_ker, ← Subgroup.map_subtype_le_map_subtype,
    Subgroup.map_subgroupOf_eq_of_le hΓ]
  refine hK.Gamma_le_iff_strictLevel_dvd.mpr (Subgroup.strictLevel_dvd_iff.mpr fun σ ↦ ?_)
  have hg := Subgroup.strictLevel_dvd_iff.mp (strictLevel_dvd_of_Gamma_le hΓ) σ
  refine ⟨⟨_, hg⟩, ?_, rfl⟩
  have ht := htr ⟨_, hg⟩ (by
    rw [SpecialLinearGroup.trace_mul_mul_inv, ← zpow_natCast, ModularGroup.coe_T_zpow]
    norm_num [trace_fin_two])
  simpa [K, MonoidHom.mem_ker] using ht

/-- A congruence character of `Γ₁(N)` killing the trace-two elements is zero. -/
theorem eq_zero_of_mem_congruenceClasses_Gamma1_of_trace_eq_two {ψ : Additive (Gamma1 N) →+ A}
    (hψ : ψ ∈ congruenceClasses (Gamma1 N) R A)
    (htr : ∀ g : Gamma1 N, g.val.val.trace = 2 → ψ (Additive.ofMul g) = 0) :
    ψ = 0 := by
  have hlevel := mem_congruenceClassesOfLevel_of_trace_eq_two (Gamma_le_Gamma1 N) hψ htr
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [← ofMul_toMul x, zero_apply]
  let g := x.toMul
  -- Clear the upper-right entry modulo N by a translation.
  let t : Gamma1 N := ⟨_, T_zpow_mem_Gamma1 N (-g.val 0 1)⟩
  have ht : ψ (Additive.ofMul t) = 0 := htr t (by
    norm_num [t, ModularGroup.coe_T_zpow, trace_fin_two])
  have hg : (t * g : Gamma1 N).val ∈ Gamma N := by
    obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N _).mp g.property
    rw [Gamma_mem]
    simp [t, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow, ha, hd, hc]
  simpa only [ofMul_mul, map_add, ht, zero_add] using
    mem_congruenceClassesOfLevel.mp hlevel (t * g) hg

/-- A character of `Γ₀(N)` killing trace-two elements is congruence exactly when it
comes from a unique character of the diamond group, via the lower-right entry. -/
theorem mem_congruenceClasses_Gamma0_iff_existsUnique_comp [NeZero N]
    {ψ : Additive (Gamma0 N) →+ A}
    (htr : ∀ g : Gamma0 N, g.val.val.trace = 2 → ψ (Additive.ofMul g) = 0) :
    ψ ∈ congruenceClasses (Gamma0 N) R A ↔
      ∃! χ : Additive (ZMod N)ˣ →+ A, χ.comp (Gamma0Map N).toHomUnits.toAdditive = ψ := by
  rw [AddMonoidHom.existsUnique_comp_eq_iff_ker_le _ _ Gamma0Map_toHomUnits_surjective]
  constructor
  · intro hψ g hg
    rw [← ofMul_toMul g] at hg ⊢
    have hg₁ := (mem_Gamma1_iff_toHomUnits_eq_one g.toMul).mpr (by
      simpa [AddMonoidHom.mem_ker, Units.ext_iff] using hg)
    have hzero := eq_zero_of_mem_congruenceClasses_Gamma1_of_trace_eq_two
      (comp_inclusion_mem_congruenceClasses (Gamma1_le_Gamma0 N) hψ)
      (fun x hx ↦ htr (Subgroup.inclusion (Gamma1_le_Gamma0 N) x) hx)
    exact DFunLike.congr_fun hzero (Additive.ofMul ⟨_, hg₁⟩)
  · intro h
    refine mem_congruenceClasses.mpr ⟨N, NeZero.pos N, mem_congruenceClassesOfLevel.mpr
      fun g hg ↦ h (x := Additive.ofMul g) ?_⟩
    simpa [AddMonoidHom.mem_ker, Units.ext_iff] using
      (mem_Gamma1_iff_toHomUnits_eq_one g).mp (Gamma_le_Gamma1 N hg)

/-- The congruence characters of `Γ₀(N)` vanishing on all elements of absolute trace at
most two are precisely the diamond characters killing the roots of the five corresponding
quadratics modulo `N`. This keeps the conditions at elliptic points and at `-I`. -/
theorem mem_congruenceClasses_Gamma0_and_forall_abs_trace_le_two_iff [NeZero N]
    {ψ : Additive (Gamma0 N) →+ A} :
    (ψ ∈ congruenceClasses (Gamma0 N) R A ∧
      ∀ g : Gamma0 N, |g.val.val.trace| ≤ 2 → ψ (Additive.ofMul g) = 0) ↔
    ∃! χ : Additive (ZMod N)ˣ →+ A, χ.comp (Gamma0Map N).toHomUnits.toAdditive = ψ ∧
      ∀ t : ℤ, |t| ≤ 2 → ∀ u : (ZMod N)ˣ, (u : ZMod N) ^ 2 - t * u + 1 = 0 →
        χ (Additive.ofMul u) = 0 := by
  constructor
  · rintro ⟨hψ, ht⟩
    obtain ⟨χ, hχ, hu⟩ := (mem_congruenceClasses_Gamma0_iff_existsUnique_comp
      (fun g hg ↦ ht g (by norm_num [hg]))).mp hψ
    refine ⟨χ, ⟨hχ, fun t h ↦ ?_⟩, fun χ' h' ↦ hu χ' h'.1⟩
    rw [← forall_trace_eq_apply_Gamma0Map_eq_zero_iff]
    intro g hg
    rw [← hχ] at ht
    exact ht g (hg.symm ▸ h)
  · rintro ⟨χ, ⟨hχ, h⟩, -⟩
    have ht (g : Gamma0 N) (hg : |g.val.val.trace| ≤ 2) : ψ (Additive.ofMul g) = 0 := by
      rw [← hχ]
      exact (forall_trace_eq_apply_Gamma0Map_eq_zero_iff χ _).mpr (h _ hg) g rfl
    exact ⟨(mem_congruenceClasses_Gamma0_iff_existsUnique_comp
      (fun g hg ↦ ht g (by norm_num [hg]))).mpr ⟨χ, hχ, fun _ he ↦
        (AddMonoidHom.cancel_right Gamma0Map_toHomUnits_surjective).mp (he.trans hχ.symm)⟩, ht⟩

/-! ## Agreement under the two degeneracy maps -/

/-- For characters of `Γ₁(N)` that kill trace-two elements and agree on the mixed level,
it suffices to detect congruence of the second character on the principal subgroup.
For `p` coprime to `N`, this applies to conjugation by `diag(p, 1)` at every
coefficient prime. -/
theorem eq_zero_and_eq_zero_iff_comp_inclusion_mem_congruenceClasses_Gamma1
    [NeZero N] {p : ℕ} [NeZero p]
    (c : ↥(Gamma1 N ⊓ Gamma0 p) →* Gamma1 N)
    {ψ φ : Additive (Gamma1 N) →+ A}
    (hψ : ∀ g : Gamma1 N, g.val.val.trace = 2 → ψ (Additive.ofMul g) = 0)
    (hφ : ∀ g : Gamma1 N, g.val.val.trace = 2 → φ (Additive.ofMul g) = 0)
    (hagree : ψ.comp (Subgroup.inclusion inf_le_left).toAdditive = φ.comp c.toAdditive) :
    ψ = 0 ∧ φ = 0 ↔ φ.comp (Subgroup.inclusion (Gamma_le_Gamma1 N)).toAdditive ∈
      congruenceClasses (Gamma N) R A := by
  rw [comp_inclusion_mem_congruenceClasses_iff _ (Gamma_is_cong_sub N)]
  refine ⟨fun h ↦ h.2.symm ▸ zero_mem _, fun h ↦ ?_⟩
  have hzero := eq_zero_of_mem_congruenceClasses_Gamma1_of_trace_eq_two h hφ
  refine ⟨eq_zero_of_mem_congruenceClasses_Gamma1_of_trace_eq_two (R := R) ?_ hψ, hzero⟩
  rw [← comp_inclusion_mem_congruenceClasses_iff inf_le_left
    ((Gamma1_is_congruence N).inf (Gamma0_is_congruence p)), hagree, hzero]
  exact zero_mem _

open TauCeti in
/-- For characters of `Γ₀(M)` killing trace-two elements, assume the second character
restricts to a congruence character on `Γ(M)`. Then agreement along the two degeneracy
maps from `Γ₀(N)` means that the characters coincide. For abelian group coefficients,
negating the second character gives the anti-diagonal kernel for the sum of pullbacks
on these congruence characters. -/
theorem comp_inclusion_eq_comp_gamma0Degeneracy_iff {M d : ℕ} [NeZero N]
    (h : d * M ∣ N) {ψ φ : Additive (Gamma0 M) →+ A}
    (hψ : ∀ g : Gamma0 M, g.val.val.trace = 2 → ψ (Additive.ofMul g) = 0)
    (hφ : ∀ g : Gamma0 M, g.val.val.trace = 2 → φ (Additive.ofMul g) = 0)
    (hcong : φ.comp (Subgroup.inclusion (Gamma_le_Gamma0 M)).toAdditive ∈
      congruenceClasses (Gamma M) R A) :
    ψ.comp (Subgroup.inclusion (Gamma0_le_Gamma0_of_dvd ((dvd_mul_left M d).trans h))).toAdditive =
      φ.comp (gamma0Degeneracy h).toAdditive ↔ ψ = φ := by
  have hMN := (dvd_mul_left M d).trans h
  have : NeZero M := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hMN⟩
  have hφ' := (comp_inclusion_mem_congruenceClasses_iff _ (Gamma_is_cong_sub M)).mp hcong
  obtain ⟨χ, hχ, -⟩ := (mem_congruenceClasses_Gamma0_iff_existsUnique_comp hφ).mp hφ'
  let i := Subgroup.inclusion (Gamma0_le_Gamma0_of_dvd hMN)
  have he (g : Gamma0 N) : (Gamma0Map M).toHomUnits (i g) =
      ZMod.unitsMap hMN ((Gamma0Map N).toHomUnits g) :=
    Gamma0Map_toHomUnits_of_dvd hMN g _
  have hcomp : φ.comp (gamma0Degeneracy h).toAdditive = φ.comp i.toAdditive := by
    rw [← hχ]
    ext x
    exact congrArg (fun u ↦ χ (Additive.ofMul u))
      ((Gamma0Map_toHomUnits_gamma0Degeneracy h x).trans (he x).symm)
  rw [hcomp]
  refine ⟨fun hagree ↦ ?_, fun e ↦ by rw [e]⟩
  have hψ' : ψ ∈ congruenceClasses (Gamma0 M) R A := by
    rw [← comp_inclusion_mem_congruenceClasses_iff (Gamma0_le_Gamma0_of_dvd hMN)
      (Gamma0_is_congruence N), hagree]
    exact comp_inclusion_mem_congruenceClasses _ hφ'
  obtain ⟨χ', hχ', -⟩ := (mem_congruenceClasses_Gamma0_iff_existsUnique_comp hψ).mp hψ'
  have heq : χ' = χ := by
    ext x
    obtain ⟨g, hg⟩ := ((ZMod.unitsMap_surjective hMN).comp
      Gamma0Map_toHomUnits_surjective) x
    rw [Function.comp_apply, ← he] at hg
    rw [← hg]
    rw [← hχ', ← hχ] at hagree
    exact DFunLike.congr_fun hagree (Additive.ofMul g)
  rw [← hχ', heq, hχ]

end CongruenceSubgroup
