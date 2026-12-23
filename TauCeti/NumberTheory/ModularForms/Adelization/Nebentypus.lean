/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Adelization.CentralCharacter
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Units
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Scalar
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Adelization at the levels `K₀(N)` and `K₁(N)`

Let `N ≥ 1`. For a character `χ` of `(ℤ/N)^×` the **level character** of `K₀(N)` is
`η(u) = χ(d_u)⁻¹`, where `d_u ∈ (ℤ/N)^×` is the lower-right entry of `u` modulo `N`. The rational
intersection of `K₀(N)` is `Γ₀(N)`, and the functions of level `K₀(N)` and character `η` in weight
`k` are the functions `f : ℍ → ℂ` with `f ∣[k] γ = χ(d_γ) f` for `γ ∈ Γ₀(N)`, that is, Tau Ceti's
`TauCeti.functionCharSpace k χ`. So the modular forms of weight `k`, level `N` and nebentypus `χ`
have adelic lifts at level `K₀(N)`. Likewise, functions invariant under `Γ₁(N)`, without a
condition on the diamond operators, have adelic lifts at level `K₁(N)` with trivial character.

The central character of the lift with nebentypus `χ` is `v ↦ χ(v mod N)⁻¹` on `Ô^×`, and it is
trivial on `ℝ_{>0}`.

## Main definitions

* `TauCeti.AdelicGL2.lowerRight N`: the character `u ↦ d_u mod N` of `K₀(N)`.
* `TauCeti.AdelicGL2.levelCharacter N χ`: the character `u ↦ χ(d_u)⁻¹` of `K₀(N)`.

## Main results

* `TauCeti.AdelicGL2.levelFunctions_level0`: the functions of level `K₀(N)` and character
  `levelCharacter N χ` are `functionCharSpace k χ`.
* `TauCeti.AdelicGL2.mem_levelFunctions_level1_iff`: the functions of level `K₁(N)` and trivial
  character are those invariant under `Γ₁(N)`.
* `TauCeti.AdelicGL2.isAdelicLift_of_mem_functionCharSpace`,
  `TauCeti.AdelicGL2.isAdelicLift_modularForm_Gamma1`: the resulting adelic lifts.
* `TauCeti.AdelicGL2.centralCharacter_levelCharacter`: the central character on `Ô^×`.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

variable (N : ℕ)

private theorem span_ne_bot [NeZero N] : Ideal.span {(N : ℤ)} ≠ ⊥ := by
  simp [NeZero.ne N]

/-! ### The level character -/

/-- `K₀(N)` as the group of integral matrices with lower-left entry in `NÔ`. -/
private def level0Equiv : GL2K0 (completedIdeal ℚ (Ideal.span {(N : ℤ)})) ≃*
    level0 ℚ (Ideal.span {(N : ℤ)}) :=
  ((GL2K0 _).equivMapOfInjective _ (integralGL_injective ℚ (Fin 2))).trans
    (MulEquiv.subgroupCongr (level0_def ℚ _).symm)

private theorem coe_level0Equiv (g : GL2K0 (completedIdeal ℚ (Ideal.span {(N : ℤ)}))) :
    (level0Equiv N g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = integralGL ℚ (Fin 2) g :=
  rfl

variable [NeZero N]

/-- The **lower-right character** `u ↦ d_u mod N` of `K₀(N)`. -/
def lowerRight : level0 ℚ (Ideal.span {(N : ℤ)}) →* (ZMod N)ˣ :=
  (Units.map (Ideal.Quotient.lift (completedIdeal ℚ (Ideal.span {(N : ℤ)}))
    (integralAdelesToZMod N) fun a ha ↦ by
      rwa [← RingHom.mem_ker, ker_integralAdelesToZMod] : _ →+* ZMod N).toMonoidHom).comp
    ((GL2K0.lowerRight _).comp (level0Equiv N).symm.toMonoidHom)

/-- The value of `lowerRight N` at an element of `K₀(N)` given by an integral matrix `g` is the
reduction modulo `N` of the lower-right entry of `g`. -/
theorem val_lowerRight {u : level0 ℚ (Ideal.span {(N : ℤ)})} {g : GL (Fin 2) (integralAdeles ℤ ℚ)}
    (h : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = integralGL ℚ (Fin 2) g) :
    (lowerRight N u : ZMod N) = integralAdelesToZMod N (g 1 1) := by
  obtain ⟨g', rfl⟩ := (level0Equiv N).surjective u
  obtain rfl : (g' : GL (Fin 2) (integralAdeles ℤ ℚ)) = g :=
    integralGL_injective ℚ (Fin 2) ((coe_level0Equiv N g').symm.trans h)
  simp [lowerRight]

/-- At the diagonal image of an integral matrix, `lowerRight N` is its lower-right entry
modulo `N`. -/
theorem val_lowerRight_of_eq_map {u : level0 ℚ (Ideal.span {(N : ℤ)})} {γ : GL (Fin 2) ℤ}
    (h : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) =
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ) :
    (lowerRight N u : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) := by
  rw [val_lowerRight N (g := GeneralLinearGroup.map (algebraMap ℤ (integralAdeles ℤ ℚ)) γ)
    (h.trans (by ext; simp)), GeneralLinearGroup.map_apply]
  simp

/-- The **level character** of `K₀(N)` attached to a character `χ` of `(ℤ/N)^×`:
`u ↦ χ(d_u)⁻¹`. -/
def levelCharacter (χ : (ZMod N)ˣ →* ℂˣ) : level0 ℚ (Ideal.span {(N : ℤ)}) →* ℂˣ :=
  (χ.comp (lowerRight N))⁻¹

/-- The level character is `u ↦ χ(d_u)⁻¹`. -/
@[simp]
theorem levelCharacter_apply (χ : (ZMod N)ˣ →* ℂˣ) (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    levelCharacter N χ u = (χ (lowerRight N u))⁻¹ :=
  (rfl)

/-! ### Functions of level `K₀(N)` and `K₁(N)` -/

/-- The diagonal image in `GL₂(𝔸_f)` of a matrix of `SL₂(ℤ)`, computed through `GL₂(ℚ)`. -/
private theorem map_mapGL_rat (δ : SL(2, ℤ)) :
    GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ) =
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) δ.toGL := by
  ext
  simp [mapGL_coe_matrix]

/-- The rational intersection of `K₀(N)` is `Γ₀(N)`. -/
private theorem exists_Gamma0_eq {γ : GL (Fin 2) ℚ} (hγ : 0 < γ.det.val)
    (h : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈
      level0 ℚ (Ideal.span {(N : ℤ)})) : ∃ δ : Gamma0 N, mapGL ℚ (δ : SL(2, ℤ)) = γ := by
  have hdet := AdelicExamples.GL2.det_eq_one_of_mem_componentGroup (g := 1)
    (isCompact_level0 ℚ (Ideal.span {(N : ℤ)}))
    (AdelicExamples.GL2.mem_componentGroup_iff.mpr ⟨hγ, by simpa using h⟩)
  obtain ⟨δ, rfl⟩ := mem_range_mapGL_of_det_eq_one (R := ℤ) hdet fun i j ↦
    (mem_level0_iff.mp h).1 i j
  rw [map_mapGL_rat, map_algebraMap_mem_level0_iff (span_ne_bot N),
    Ideal.mem_span_singleton] at h
  exact ⟨⟨δ, mem_Gamma0_iff_dvd.mpr h⟩, rfl⟩

/-- For `δ ∈ SL₂(ℤ)` the unitary slash is Mathlib's slash. -/
private theorem unitarySlash_map_mapGL (k : ℤ) (δ : SL(2, ℤ)) (f : ℍ → ℂ) :
    unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ δ)) f =
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) := by
  rw [map_mapGL, unitarySlash_eq_slash (by simp)]

/-- **Level `K₀(N)` with nebentypus**: the functions of level `K₀(N)` and character
`u ↦ χ(d_u)⁻¹` in weight `k` are the functions `f` with `f ∣[k] γ = χ(d_γ) f` for `γ ∈ Γ₀(N)`. -/
theorem levelFunctions_level0 (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    levelFunctions (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k =
      functionCharSpace k χ := by
  -- The two characters agree on `Γ₀(N)`.
  have hχ (δ : Gamma0 N) (h : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
      (mapGL ℚ (δ : SL(2, ℤ))) ∈ level0 ℚ (Ideal.span {(N : ℤ)})) :
      ((levelCharacter N χ ⟨_, h⟩ : ℂˣ) : ℂ)⁻¹ = χ ((Gamma0Map N).toHomUnits δ) := by
    have hd : lowerRight N ⟨_, h⟩ = (Gamma0Map N).toHomUnits δ := by
      refine Units.ext ?_
      rw [val_lowerRight_of_eq_map N (map_mapGL_rat _), MonoidHom.coe_toHomUnits, Gamma0Map_apply]
      simp
    rw [levelCharacter_apply, hd, Units.val_inv_eq_inv_val, inv_inv]
  ext f
  rw [mem_levelFunctions_iff, mem_functionCharSpace_iff]
  constructor
  · intro hf δ
    have h : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
        (mapGL ℚ (δ : SL(2, ℤ))) ∈ level0 ℚ (Ideal.span {(N : ℤ)}) := by
      rw [map_mapGL_rat, map_algebraMap_mem_level0_iff (span_ne_bot N), Ideal.mem_span_singleton]
      exact mem_Gamma0_iff_dvd.mp δ.property
    rw [← unitarySlash_map_mapGL, hf _ (by simp) h, hχ]
  · intro hf γ hγ h
    obtain ⟨δ, rfl⟩ := exists_Gamma0_eq N hγ h
    rw [unitarySlash_map_mapGL, hf, hχ]

variable {N} in
/-- **Level `K₁(N)`**: the functions of level `K₁(N)` and trivial character in weight `k` are those
invariant under the slash action of `Γ₁(N)`. -/
theorem mem_levelFunctions_level1_iff {k : ℤ} {f : ℍ → ℂ} :
    f ∈ levelFunctions (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k ↔
      ∀ δ ∈ Gamma1 N, f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = f := by
  have hmem (δ : SL(2, ℤ)) : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
      (mapGL ℚ δ) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) ↔ δ ∈ Gamma1 N := by
    rw [map_mapGL_rat, map_algebraMap_mem_level1_iff (span_ne_bot N), Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, mem_Gamma1_iff_dvd_lowerRow]
    rfl
  rw [mem_levelFunctions_iff]
  simp only [_root_.one_apply, Units.val_one, inv_one, one_smul]
  constructor
  · intro hf δ hδ
    rw [← unitarySlash_map_mapGL, hf _ (by simp) ((hmem δ).mpr hδ)]
  · intro hf γ hγ h
    obtain ⟨δ, rfl⟩ := exists_Gamma0_eq N hγ (level1_le_level0 ℚ _ h)
    rw [unitarySlash_map_mapGL, hf _ ((hmem _).mp h)]

/-! ### Adelic lifts of modular forms -/

section Lift

variable {N} {k : ℤ}

/-- **The adelization with nebentypus.** If `f ∣[k] γ = χ(d_γ) f` for all `γ ∈ Γ₀(N)`, then the
adelization of `f` at level `K₀(N)` with character `u ↦ χ(d_u)⁻¹` is an adelic lift of `f`. By
`TauCeti.coe_mem_functionCharSpace_iff` this applies to the modular forms of weight `k`, level
`Γ₁(N)` and nebentypus `χ`, in particular to newforms. -/
theorem isAdelicLift_of_mem_functionCharSpace {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) :
    IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f
      (adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f) :=
  adelize_isAdelicLift (levelFunctions_level0 N k χ ▸ hf)

/-- **The adelization at level `Γ₁(N)`.** Every modular form for `Γ₁(N)`, with no condition on the
diamond operators, has its adelization at level `K₁(N)` with trivial character as an adelic
lift. -/
theorem isAdelicLift_modularForm_Gamma1 (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f
      (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) :=
  adelize_isAdelicLift (mem_levelFunctions_level1_iff.mpr fun _ hδ ↦
    f.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hδ))

end Lift

/-! ### The central character -/

/-- **The central character with nebentypus `χ`** is `v ↦ χ(v mod N)⁻¹` on `Ô^×`. -/
theorem centralCharacter_levelCharacter (χ : (ZMod N)ˣ →* ℂˣ) (ε : (integralAdeles ℤ ℚ)ˣ) :
    centralCharacter (levelCharacter N χ) (map_scalar_integralUnits_le_level0 ℚ _)
        (ideleEquiv.symm (1, Units.map ((integralAdeles ℤ ℚ).val.toRingHom : _ →* _) ε)) =
      (χ (Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N) ε))⁻¹ := by
  have hε : Units.map ((integralAdeles ℤ ℚ).val.toRingHom : _ →* _) ε ∈ integralUnits ℤ ℚ :=
    range_units_map_val_eq_integralUnits ℤ ℚ ▸ ⟨ε, rfl⟩
  have h := centralCharacter_integralUnits (η := levelCharacter N χ)
    (map_scalar_integralUnits_le_level0 ℚ _) ⟨_, hε⟩
  rw [h, levelCharacter_apply]
  congr 2
  refine Units.ext ?_
  rw [val_lowerRight N (g := GeneralLinearGroup.scalar (Fin 2) ε)
    (by rw [integralGL_def, GeneralLinearGroup.map_scalar])]
  simp

end AdelicGL2

end TauCeti
