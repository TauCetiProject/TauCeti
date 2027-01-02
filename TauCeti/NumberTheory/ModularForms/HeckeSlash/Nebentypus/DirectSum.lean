/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CharacterDecomp
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.LinearAlgebra.End.DiagonalAction

/-!
# The Hecke ring of `Γ₀(N)` acting on forms of level `Γ₁(N)`

The Hecke ring of `Γ₀(N)` acts on each character space `M_k(N, χ)` and `S_k(N, χ)` through its
twisted slash action. Since `M_k(Γ₁(N))` is the direct sum of the `M_k(N, χ)`, and similarly for
cusp forms, these actions assemble into ring homomorphisms from the Hecke ring to the endomorphisms
of `M_k(Γ₁(N))` and `S_k(Γ₁(N))`.

In particular the composite Hecke-ring element `T_n` (`HeckeRing.GL2.heckeTCompositeGamma0 N n`)
acts on all forms of level `Γ₁(N)`, for every nonzero `n`, with the classical expansion

`a_m(T_n f) = ∑ d ∣ gcd(m,n), d^{k−1} a_{mn/d²}(⟨d⟩ f)`,

where `⟨d⟩` is zero if `d` is not prime to `N`. At a prime `p` it is the operator
`HeckeRing.GL2.heckeTNat k p` of the double coset of `diag(1, p)`. For composite `n` the two differ
in general: `heckeTNat k n` is the operator of one double coset, and `T_n` is a sum over several.

## Main definitions

* `HeckeRing.GL2.heckeRingHomModularForm`, `HeckeRing.GL2.heckeRingHomCuspForm`: the actions of the
  Hecke ring of `Γ₀(N)` on `M_k(Γ₁(N))` and `S_k(Γ₁(N))`.

## Main results

* `HeckeRing.GL2.heckeRingHomModularForm_apply_of_mem`,
  `HeckeRing.GL2.heckeRingHomCuspForm_apply_of_mem`: on a character space the action is the twisted
  one.
* `HeckeRing.GL2.heckeRingHomModularForm_coe_cuspForm`: the two actions agree on cusp forms.
* `HeckeRing.GL2.heckeRingHomModularForm_heckeTScalarGamma0`,
  `HeckeRing.GL2.heckeRingHomModularForm_heckeTGeneratorGamma0`,
  `HeckeRing.GL2.heckeRingHomModularForm_heckeTCompositeGamma0_prime`: the scalar double coset of
  `c` acts as `c^{k−2} ⟨c⟩`, and `T_p` as `heckeTNat k p`. Similarly on cusp forms.
* `HeckeRing.GL2.qExpansion_coeff_heckeRingHomModularForm_heckeTCompositeGamma0`,
  `HeckeRing.GL2.qExpansion_coeff_heckeRingHomCuspForm_heckeTCompositeGamma0`: the coefficients of
  `T_n f`.
* `HeckeRing.GL2.heckeRingHomModularForm_heckeTCompositeGamma0_mul_eq_sum_divisors_gcd`,
  `HeckeRing.GL2.heckeRingHomCuspForm_heckeTCompositeGamma0_mul_eq_sum_divisors_gcd`: the
  product `T_m T_n`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.2 and §5.3.
* [T. Miyake, *Modular forms*][miyake1989], §4.5.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups HeckeCosetModule

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] (k : ℤ)

/-! ### The action on modular forms -/

/-- **The Hecke ring of `Γ₀(N)` acting on `M_k(Γ₁(N))`**: on the character space `M_k(N, χ)` it acts
through `heckeRingHomCharSpace k χ`. -/
noncomputable def heckeRingHomModularForm : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ →+*
    Module.End ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  open scoped Classical in
  (isInternal_modFormCharSpace k).blockDiagonalAlgHom.toRingHom.comp
    (RingHom.pi fun χ ↦ heckeRingHomCharSpace k χ)

variable {k} in
/-- On a character space the Hecke ring acts through the twisted slash action. -/
theorem heckeRingHomModularForm_apply_of_mem {χ : (ZMod N)ˣ →* ℂˣ}
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    heckeRingHomModularForm k T f = heckeRingHomCharSpace k χ T ⟨f, hf⟩ := by
  classical
  exact (isInternal_modFormCharSpace k).blockDiagonalAlgHom_apply_of_mem _ hf

variable {k} in
/-- The Hecke ring preserves the character spaces. -/
theorem heckeRingHomModularForm_apply_mem_modFormCharSpace {χ : (ZMod N)ˣ →* ℂˣ}
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    heckeRingHomModularForm k T f ∈ modFormCharSpace k χ := by
  classical
  exact Submodule.mem_familyInvariant.mp
    ((isInternal_modFormCharSpace k).blockDiagonalAlgHom_mem_familyInvariant _) χ f hf

/-- The Hecke ring commutes with the diamond operators. -/
theorem commute_heckeRingHomModularForm_diamondOp
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) (d : (ZMod N)ˣ) :
    Commute (heckeRingHomModularForm k T) (diamondOp k d) :=
  linearMap_ext_of_mem_modFormCharSpace fun χ f hf ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diamondOp_apply_of_mem_modFormCharSpace k χ d hf,
      map_smul, diamondOp_apply_of_mem_modFormCharSpace k χ d
        (heckeRingHomModularForm_apply_mem_modFormCharSpace T hf)]

/-- The operators of the Hecke ring commute with each other. -/
theorem commute_heckeRingHomModularForm (S T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) :
    Commute (heckeRingHomModularForm k S) (heckeRingHomModularForm k T) :=
  Commute.map (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution N)
    (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N) S T) _

/-- The scalar double coset of `c` acts as `c^{k−2} ⟨c⟩`. If `c = 0` or `c` is not prime to the
level, both sides vanish. -/
@[simp]
theorem heckeRingHomModularForm_heckeTScalarGamma0 (c : ℕ) :
    heckeRingHomModularForm k (heckeTScalarGamma0 N c) =
      (c : ℂ) ^ (k - 2) • diamondOpNat k c := by
  by_cases hcN : c.Coprime N
  · obtain rfl | hc := c.eq_zero_or_pos
    · obtain rfl : N = 1 := by simpa using hcN
      rw [heckeTScalarGamma0_zero, map_zero, Nat.cast_zero]
      obtain rfl | hk := eq_or_ne k 2
      · -- there are no nonzero forms of level one and weight two
        have h (Γ : Subgroup (GL (Fin 2) ℝ)) (hΓ : Γ = 𝒮ℒ) (f : ModularForm Γ 2) : f = 0 := by
          subst hΓ
          exact rank_zero_iff_forall_zero.mp _root_.ModularForm.levelOne_weight_two_rank_zero f
        exact LinearMap.ext fun f ↦ (h _ Gamma1_one_map_eq_SL _).trans
          (h _ Gamma1_one_map_eq_SL _).symm
      · rw [zero_zpow _ (sub_ne_zero.mpr hk), zero_smul]
    refine linearMap_ext_of_mem_modFormCharSpace fun χ f hf ↦ ?_
    rw [heckeRingHomModularForm_apply_of_mem _ hf,
      heckeRingHomCharSpace_heckeTScalarGamma0 k χ c hc hcN, LinearMap.smul_apply,
      LinearMap.smul_apply, diamondOpNat_apply_of_mem_modFormCharSpace k χ c hf, dite_eq_left hcN,
      one_apply_eq_self, Submodule.coe_smul, smul_smul, mul_comm]
  · rw [heckeTScalarGamma0_of_not_coprime N hcN, map_zero, diamondOpNat_of_not_coprime k hcN,
      smul_zero]

/-- The generator of the Hecke ring at a prime `p` acts as the operator of the double coset of
`diag(1, p)`. -/
@[simp]
theorem heckeRingHomModularForm_heckeTGeneratorGamma0 {p : ℕ} (hp : p.Prime) :
    heckeRingHomModularForm k (heckeTGeneratorGamma0 N p) = heckeTNat k p (_hn := ⟨hp.ne_zero⟩) :=
  linearMap_ext_of_mem_modFormCharSpace fun χ f hf ↦ by
    rw [heckeRingHomModularForm_apply_of_mem _ hf,
      coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp]

/-- At a prime `p`, the element `T_p` of the Hecke ring acts as the operator of the double coset of
`diag(1, p)`. -/
theorem heckeRingHomModularForm_heckeTCompositeGamma0_prime {p : ℕ} (hp : p.Prime) :
    heckeRingHomModularForm k (heckeTCompositeGamma0 N p) =
      heckeTNat k p (_hn := ⟨hp.ne_zero⟩) := by
  rw [heckeTCompositeGamma0_prime N hp, heckeRingHomModularForm_heckeTGeneratorGamma0 k hp]

/-- **The product of `T_m` and `T_n` on `M_k(Γ₁(N))`**:
`T_m T_n = ∑ d ∣ gcd(m,n), d^{k−1} ⟨d⟩ T_{mn/d²}`. -/
theorem heckeRingHomModularForm_heckeTCompositeGamma0_mul_eq_sum_divisors_gcd {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    heckeRingHomModularForm k (heckeTCompositeGamma0 N m) *
        heckeRingHomModularForm k (heckeTCompositeGamma0 N n) =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) •
        (diamondOpNat k d *
          heckeRingHomModularForm k (heckeTCompositeGamma0 N (m * n / d ^ 2))) := by
  rw [← map_mul, heckeTCompositeGamma0_mul_eq_sum_divisors_gcd N hm hn, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd := Nat.pos_of_mem_divisors hd
  rw [map_zsmul, map_mul, heckeRingHomModularForm_heckeTScalarGamma0, smul_mul_assoc,
    natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← zpow_one_add₀ (mod_cast hd.ne')]
  congr 2
  ring

variable {k} in
/-- **The coefficients of `T_n f`** for `f` in `M_k(Γ₁(N))` and `n ≠ 0`:
`a_m(T_n f) = ∑ d ∣ gcd(m,n), d^{k−1} a_{mn/d²}(⟨d⟩ f)`. The terms with `d` not prime to `N`
vanish. -/
theorem qExpansion_coeff_heckeRingHomModularForm_heckeTCompositeGamma0 {n : ℕ} (hn : n ≠ 0)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (heckeRingHomModularForm k (heckeTCompositeGamma0 N n) f)).coeff m =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) *
        (qExpansion 1 (diamondOpNat k d f)).coeff (m * n / d ^ 2) := by
  let a (j : ℕ) : ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ℂ := PowerSeries.coeff j ∘ₗ
    TauCeti.ModularForm.qExpansionLinearMap one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) k
  have ha (j : ℕ) (g) : a j g = (qExpansion 1 g).coeff j := by
    simp [a, TauCeti.ModularForm.qExpansionLinearMap_apply]
  suffices h : a m ∘ₗ heckeRingHomModularForm k (heckeTCompositeGamma0 N n) =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) • a (m * n / d ^ 2) ∘ₗ diamondOpNat k d by
    simpa [ha] using LinearMap.congr_fun h f
  refine linearMap_ext_of_mem_modFormCharSpace fun χ f hf ↦ ?_
  rw [LinearMap.comp_apply, heckeRingHomModularForm_apply_of_mem _ hf, ha,
    qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0 hn, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply,
    diamondOpNat_apply_of_mem_modFormCharSpace k χ d hf, ← ha]
  split_ifs with hd
  · rw [map_smul, ← ZMod.coe_unitOfCoprime d hd, MulChar.ofUnitHom_coe, smul_eq_mul, smul_eq_mul]
    ring
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime d N).mp hd), map_zero, zero_mul,
      zero_mul, smul_zero]

/-! ### The action on cusp forms -/

/-- **The Hecke ring of `Γ₀(N)` acting on `S_k(Γ₁(N))`**: on the character space `S_k(N, χ)` it acts
through `heckeRingHomCuspCharSpace k χ`. -/
noncomputable def heckeRingHomCuspForm : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ →+*
    Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  open scoped Classical in
  (isInternal_cuspFormCharSpace k).blockDiagonalAlgHom.toRingHom.comp
    (RingHom.pi fun χ ↦ heckeRingHomCuspCharSpace k χ)

variable {k} in
/-- On a character space the Hecke ring acts through the twisted slash action. -/
theorem heckeRingHomCuspForm_apply_of_mem {χ : (ZMod N)ˣ →* ℂˣ}
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    heckeRingHomCuspForm k T f = heckeRingHomCuspCharSpace k χ T ⟨f, hf⟩ := by
  classical
  exact (isInternal_cuspFormCharSpace k).blockDiagonalAlgHom_apply_of_mem _ hf

variable {k} in
/-- The Hecke ring preserves the character spaces. -/
theorem heckeRingHomCuspForm_apply_mem_cuspFormCharSpace {χ : (ZMod N)ˣ →* ℂˣ}
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    heckeRingHomCuspForm k T f ∈ cuspFormCharSpace k χ := by
  classical
  exact Submodule.mem_familyInvariant.mp
    ((isInternal_cuspFormCharSpace k).blockDiagonalAlgHom_mem_familyInvariant _) χ f hf

variable {k} in
/-- On cusp forms, the two actions of the Hecke ring agree. -/
@[simp]
theorem heckeRingHomModularForm_coe_cuspForm (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    heckeRingHomModularForm k T (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (heckeRingHomCuspForm k T f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  suffices h : heckeRingHomModularForm k T ∘ₗ CuspForm.toModularFormₗ =
      CuspForm.toModularFormₗ ∘ₗ heckeRingHomCuspForm k T from LinearMap.congr_fun h f
  refine linearMap_ext_of_mem_cuspFormCharSpace fun χ f hf ↦ ?_
  have hf' : (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ modFormCharSpace k χ :=
    (coe_mem_modFormCharSpace_iff k χ f).mpr hf
  have hι : cuspToModFormCharSpace k χ ⟨f, hf⟩ = ⟨f, hf'⟩ :=
    Subtype.ext (coe_cuspToModFormCharSpace k χ ⟨f, hf⟩)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, heckeRingHomCuspForm_apply_of_mem T hf,
    CuspForm.toModularFormₗ_eq_coe, CuspForm.toModularFormₗ_eq_coe,
    heckeRingHomModularForm_apply_of_mem T hf', ← hι, ← coe_cuspToModFormCharSpace,
    heckeRingHomCharSpace_apply, heckeRingHomCuspCharSpace_apply,
    cuspToModFormCharSpace_twistedHeckeSlashCuspFormCharLinearMap]

/-- The Hecke ring commutes with the diamond operators on cusp forms. -/
theorem commute_heckeRingHomCuspForm_diamondOpCusp
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) (d : (ZMod N)ˣ) :
    Commute (heckeRingHomCuspForm k T) (diamondOpCusp k d) :=
  linearMap_ext_of_mem_cuspFormCharSpace fun χ f hf ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hf,
      map_smul, diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d
        (heckeRingHomCuspForm_apply_mem_cuspFormCharSpace T hf)]

/-- The operators of the Hecke ring on cusp forms commute with each other. -/
theorem commute_heckeRingHomCuspForm (S T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) :
    Commute (heckeRingHomCuspForm k S) (heckeRingHomCuspForm k T) :=
  Commute.map (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution N)
    (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N) S T) _

/-- The scalar double coset of `c` acts on cusp forms as `c^{k−2} ⟨c⟩`. If `c = 0` or `c` is
not prime to the level, both sides vanish. -/
@[simp]
theorem heckeRingHomCuspForm_heckeTScalarGamma0 (c : ℕ) :
    heckeRingHomCuspForm k (heckeTScalarGamma0 N c) =
      (c : ℂ) ^ (k - 2) • diamondOpCuspNat k c :=
  LinearMap.ext fun f ↦ CuspForm.toModularFormₗ_injective <| by
    simp only [LinearMap.smul_apply, map_smul, CuspForm.toModularFormₗ_eq_coe,
      ← heckeRingHomModularForm_coe_cuspForm, ← diamondOpNat_coe_cuspForm,
      heckeRingHomModularForm_heckeTScalarGamma0]

/-- The generator of the Hecke ring at a prime `p` acts on cusp forms as the operator of the double
coset of `diag(1, p)`. -/
@[simp]
theorem heckeRingHomCuspForm_heckeTGeneratorGamma0 {p : ℕ} (hp : p.Prime) :
    heckeRingHomCuspForm k (heckeTGeneratorGamma0 N p) = heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) :=
  linearMap_ext_of_mem_cuspFormCharSpace fun χ f hf ↦ by
    rw [heckeRingHomCuspForm_apply_of_mem _ hf,
      coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hp]

/-- At a prime `p`, the element `T_p` of the Hecke ring acts on cusp forms as the operator of the
double coset of `diag(1, p)`. -/
theorem heckeRingHomCuspForm_heckeTCompositeGamma0_prime {p : ℕ} (hp : p.Prime) :
    heckeRingHomCuspForm k (heckeTCompositeGamma0 N p) =
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) := by
  rw [heckeTCompositeGamma0_prime N hp, heckeRingHomCuspForm_heckeTGeneratorGamma0 k hp]

/-- **The product of `T_m` and `T_n` on `S_k(Γ₁(N))`**:
`T_m T_n = ∑ d ∣ gcd(m,n), d^{k−1} ⟨d⟩ T_{mn/d²}`. -/
theorem heckeRingHomCuspForm_heckeTCompositeGamma0_mul_eq_sum_divisors_gcd {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    heckeRingHomCuspForm k (heckeTCompositeGamma0 N m) *
        heckeRingHomCuspForm k (heckeTCompositeGamma0 N n) =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) •
        (diamondOpCuspNat k d *
          heckeRingHomCuspForm k (heckeTCompositeGamma0 N (m * n / d ^ 2))) :=
  LinearMap.ext fun f ↦ CuspForm.toModularFormₗ_injective <| by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, mul_apply_eq_comp,
      CuspForm.toModularFormₗ_eq_coe, heckeRingHomModularForm_coe_cuspForm,
      diamondOpNat_coe_cuspForm] using LinearMap.congr_fun
        (heckeRingHomModularForm_heckeTCompositeGamma0_mul_eq_sum_divisors_gcd k hm hn)
          (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)

variable {k} in
/-- **The coefficients of `T_n f`** for a cusp form `f` in `S_k(Γ₁(N))` and `n ≠ 0`:
`a_m(T_n f) = ∑ d ∣ gcd(m,n), d^{k−1} a_{mn/d²}(⟨d⟩ f)`. The terms with `d` not prime to `N`
vanish. -/
theorem qExpansion_coeff_heckeRingHomCuspForm_heckeTCompositeGamma0 {n : ℕ} (hn : n ≠ 0)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (heckeRingHomCuspForm k (heckeTCompositeGamma0 N n) f)).coeff m =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) *
        (qExpansion 1 (diamondOpCuspNat k d f)).coeff (m * n / d ^ 2) := by
  have h := qExpansion_coeff_heckeRingHomModularForm_heckeTCompositeGamma0 hn
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) m
  simpa only [heckeRingHomModularForm_coe_cuspForm, diamondOpNat_coe_cuspForm,
    ModularFormClass.coe_modularForm] using h

end HeckeRing.GL2
