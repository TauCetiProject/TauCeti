/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.Complex.TateTwist
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
import TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Unramified

/-!
# Tate's theorem over the maximal unramified extension of `ℚ_p`

Let `ℚ_p^{ur}` be the maximal unramified extension of `ℚ_p` inside `PadicAlgCl p` and `M` a finite
extension of `ℚ_p^{ur}`. For `i ≠ 0`, the Tate twist `ℂ_p(i)` has no nonzero invariants under
`G_M = Gal(PadicAlgCl p / M)`. For `M = ℚ_p^{ur}` this group is the inertia group of `ℚ_p`. It is
not open in `G_{ℚ_p}`, so this does not follow from Tate's theorem for finite extensions of `ℚ_p`;
it contains it, since every `G_K` with `K` finite over `ℚ_p` contains such a group `G_M`.

By `PadicComplex.eq_zero_of_forall_twist_mul_smul_eq_of_one_le_mul_norm`, for `M = ℚ_p^{ur}` it
suffices to know that the cyclotomic character is surjective on inertia, and that
`1 ≤ p ‖1 - (σ w - w)‖` for `σ` in inertia and `w ∈ ℚ_p^{ur}(μ_{p^∞})`. For the second, `w` lies in
`K(μ_{p^∞})` for an unramified extension `K` of `ℚ_p` of some degree `f`. Choose `a ∈ K` integral
with trace a unit. As `σ` fixes `a`, the element `a (1 - (σ w - w)) = a - (σ (a w) - a w)` has the
same normalized trace `T a` as `a`, and `‖f T x‖ ≤ p ‖x‖` on `K(μ_{p^∞})`.

## Main results

* `PadicComplex.eq_zero_of_forall_twist_mul_smul_eq_maximalUnramifiedExtension`: for `M` finite
  over `ℚ_p^{ur}` and `i ≠ 0`, the twist `ℂ_p(i)` has no nonzero `G_M`-invariants.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.3, Theorem 2.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.3.
-/

public section

open IntermediateField TauCeti

namespace PadicComplex

variable {p : ℕ} [hp : Fact p.Prime]

local notation "U" => maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)
local notation "𝔽" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)

/-- Every element of `ℚ_p^{ur}(μ_{p^∞})` lies in `K(μ_{p^∞})` for the unramified extension `K` of
`ℚ_p` of some degree `f ≠ 0`. -/
private theorem exists_mem_unramifiedExtension_sup {w : PadicAlgCl p} (hw : w ∈ U ⊔ 𝔽) :
    ∃ f ≠ 0, w ∈ unramifiedExtension ℚ_[p] (PadicAlgCl p) f ⊔ 𝔽 := by
  let K (n : ℕ) := unramifiedExtension ℚ_[p] (PadicAlgCl p) n.factorial ⊔ 𝔽
  have hK : Monotone K := fun m n h ↦ sup_le_sup_right
    (unramifiedExtension_le_of_dvd n.factorial_ne_zero (Nat.factorial_dvd_factorial h)) _
  have hle : U ⊔ 𝔽 ≤ ⨆ n, K n := by
    refine sup_le (maximalUnramifiedExtension_le_iff.mpr fun f ↦ ?_)
      (le_sup_right.trans (le_iSup K 0))
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · exact ((unramifiedExtension_le_of_dvd f.factorial_ne_zero
        (Nat.dvd_factorial (Nat.pos_of_ne_zero hf) le_rfl)).trans le_sup_left).trans (le_iSup K f)
  have h := hle hw
  rw [← SetLike.mem_coe, coe_iSup_of_directed hK.directed_le, Set.mem_iUnion] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n.factorial, n.factorial_ne_zero, hn⟩

/-- **The trace estimate over `ℚ_p^{ur}`.** For `σ` fixing `ℚ_p^{ur}` and `w ∈ ℚ_p^{ur}(μ_{p^∞})`,
`1 ≤ p ‖1 - (σ w - w)‖`. -/
private theorem one_le_mul_norm_one_sub_of_mem_fixingSubgroup
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : σ ∈ fixingSubgroup U) {w : PadicAlgCl p}
    (hw : w ∈ U ⊔ 𝔽) : 1 ≤ p * ‖1 - (σ w - w)‖ := by
  obtain ⟨f, hf, hw⟩ := exists_mem_unramifiedExtension_sup hw
  set K := unramifiedExtension ℚ_[p] (PadicAlgCl p) f
  obtain ⟨a, haK, ha, hTa⟩ := PadicAlgCl.exists_norm_mul_normalizedTrace_mul_eq hf (one_mem K)
  rw [one_mul, norm_one] at hTa
  set T := Algebra.normalizedTrace ℚ_[p] (PadicAlgCl p)
  have hσK : ∀ x ∈ K, σ x = x := fun x hx ↦ (mem_fixingSubgroup_iff _ σ).mp hσ x
    (unramifiedExtension_le_maximalUnramifiedExtension _ _ f hx)
  have hσw : σ w ∈ K ⊔ 𝔽 := by
    have h : K ⊔ 𝔽 ≤ (K ⊔ 𝔽).comap (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) :=
      sup_le (fun x hx ↦ mem_comap.mpr <| by
        simpa [hσK x hx] using le_sup_left (a := K) (b := 𝔽) hx) fun x hx ↦
          mem_comap.mpr (le_sup_right (a := K) (apply_mem_cyclotomicTower σ hx))
    exact mem_comap.mp (h hw)
  have hmem : a * (1 - (σ w - w)) ∈ K ⊔ 𝔽 :=
    mul_mem (le_sup_left (a := K) haK) (sub_mem (one_mem _) (sub_mem hσw hw))
  have hT : T (a * (1 - (σ w - w))) = T a := by
    have h : T (σ (a * w)) = T (a * w) := by
      simpa only [T, AlgEquiv.coe_toAlgHom] using
        Algebra.normalizedTrace_map ℚ_[p] (PadicAlgCl p) σ.toAlgHom (a * w)
    rw [show a * (1 - (σ w - w)) = a - (σ (a * w) - a * w) by rw [map_mul, hσK a haK]; ring,
      map_sub, map_sub, h, sub_self, sub_zero]
  have h := PadicAlgCl.norm_finrank_mul_normalizedTrace_le hmem
  rw [finrank_unramifiedExtension hf, hT, hTa, norm_mul] at h
  exact h.trans (by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) ha)

/-- **Tate's theorem over finite extensions of `ℚ_p^{ur}`.** Let `M` be a finite extension of the
maximal unramified extension of `ℚ_p` inside `PadicAlgCl p`. For `i ≠ 0`, the only element
`y ∈ ℂ_p` with `χ(σ) ^ i σ(y) = y` for every `σ ∈ Gal(PadicAlgCl p / M)` is `0`: the Tate twist
`ℂ_p(i)` has no nonzero `G_M`-invariants. -/
theorem eq_zero_of_forall_twist_mul_smul_eq_maximalUnramifiedExtension
    {M : IntermediateField U (PadicAlgCl p)} [FiniteDimensional U M] {i : ℤ} (hi : i ≠ 0)
    {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, twist i σ.toRingEquiv * σ • y = y) : y = 0 := by
  refine eq_zero_of_forall_twist_mul_smul_eq_of_finiteDimensional (fun y hy ↦ ?_) hy
  refine eq_zero_of_forall_twist_mul_smul_eq_of_one_le_mul_norm (E := U)
    (fun σ hσ w hw ↦ one_le_mul_norm_one_sub_of_mem_fixingSubgroup hσ hw) (fun u ↦ ?_) hi
    fun σ hσ ↦ twist_mul_smul_eq_of_forall_apply_eq hy
      fun a ↦ (mem_fixingSubgroup_iff _ σ).mp hσ a a.property
  obtain ⟨σ, hσ, hu⟩ :=
    ClassFieldTheory.exists_mem_inertiaSubgroup_localCyclotomicCharacter_eq_padic p u
  rw [inertiaSubgroup_def] at hσ
  rw [localCyclotomicCharacter_apply] at hu
  exact ⟨σ, hσ, hu⟩

end PadicComplex
