/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
public import TauCeti.NumberTheory.ModularForms.Adelization.CentralCharacter
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.LowerRight
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Scalar
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.CongruenceLevel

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

* `TauCeti.AdelicGL2.levelCharacter N χ`: the character `u ↦ χ(d_u)⁻¹` of `K₀(N)`, where
  `u ↦ d_u` is `IsDedekindDomain.FiniteAdeleRing.lowerRight N`.

## Main results

* `TauCeti.AdelicGL2.mem_levelFunctions_iff_of_componentGroup_eq_map`: the functions of level `J`
  when the rational intersection of `J` is the image of a subgroup `Γ` of `SL₂(ℤ)`.
* `TauCeti.AdelicGL2.levelFunctions_level0`: the functions of level `K₀(N)` and character
  `levelCharacter N χ` are `functionCharSpace k χ`.
* `TauCeti.AdelicGL2.mem_levelFunctions_level1_iff`: the functions of level `K₁(N)` and trivial
  character are those invariant under `Γ₁(N)`.
* `TauCeti.AdelicGL2.isAdelicLift_of_mem_functionCharSpace`,
  `TauCeti.AdelicGL2.isAdelicLift_slashInvariantForm_Gamma1`: the resulting adelic lifts.
* `TauCeti.AdelicGL2.IsAdelicLift.level1_of_level0`: a lift at level `K₀(N)` with nebentypus `χ` is
  the lift at level `K₁(N)` with trivial character.
* `TauCeti.AdelicGL2.centralCharacter_levelCharacter`: the central character on `Ô^×`.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

variable (N : ℕ) [NeZero N]

/-! ### The level character -/

/-- The **level character** of `K₀(N)` attached to a character `χ` of `(ℤ/N)^×`:
`u ↦ χ(d_u)⁻¹`. -/
def levelCharacter (χ : (ZMod N)ˣ →* ℂˣ) : level0 ℚ (Ideal.span {(N : ℤ)}) →* ℂˣ :=
  (χ.comp (lowerRight N))⁻¹

/-- The level character is `u ↦ χ(d_u)⁻¹`. -/
@[simp]
theorem levelCharacter_apply (χ : (ZMod N)ˣ →* ℂˣ) (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    levelCharacter N χ u = (χ (lowerRight N u))⁻¹ :=
  (rfl)

/-- The level character is trivial on `K₁(N)`. -/
theorem levelCharacter_eq_one_of_mem_level1 (χ : (ZMod N)ˣ →* ℂˣ)
    {u : level0 ℚ (Ideal.span {(N : ℤ)})}
    (hu : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)})) :
    levelCharacter N χ u = 1 := by
  rw [levelCharacter_apply, lowerRight_eq_one_of_mem_level1 N hu, map_one, inv_one]

/-! ### Functions of level `K₀(N)` and `K₁(N)` -/

/-- For `δ ∈ SL₂(ℤ)` the unitary slash is Mathlib's slash. -/
private theorem unitarySlash_map_mapGL (k : ℤ) (δ : SL(2, ℤ)) (f : ℍ → ℂ) :
    unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ δ)) f =
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) := by
  rw [map_mapGL, unitarySlash_eq_slash (by simp)]

section ComponentGroup

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {Γ : Subgroup SL(2, ℤ)}

/-- If the rational intersection of `J` is the image of `Γ ⊆ SL₂(ℤ)`, then the diagonal image of
`Γ` lies in `J`. -/
theorem map_mapGL_mem_of_componentGroup_eq_map
    (hJ : AdelicExamples.GL2.componentGroup J 1 = Γ.map (mapGL ℚ)) {δ : SL(2, ℤ)} (hδ : δ ∈ Γ) :
    GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ) ∈ J := by
  have h : mapGL ℚ δ ∈ AdelicExamples.GL2.componentGroup J 1 :=
    hJ ▸ Subgroup.mem_map_of_mem _ hδ
  simpa using (AdelicExamples.GL2.mem_componentGroup_iff.mp h).2

/-- If the rational intersection of `J` is the image of `Γ ⊆ SL₂(ℤ)`, then the functions of level
`J` and character `η` in weight `k` are the functions `f` with `f ∣[k] δ = η(δ_f)⁻¹ f` for
`δ ∈ Γ`. -/
theorem mem_levelFunctions_iff_of_componentGroup_eq_map
    (hJ : AdelicExamples.GL2.componentGroup J 1 = Γ.map (mapGL ℚ)) {η : J →* ℂˣ} {k : ℤ}
    {f : ℍ → ℂ} :
    f ∈ levelFunctions J η k ↔ ∀ (δ : SL(2, ℤ)) (hδ : δ ∈ Γ),
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) =
        (η ⟨_, map_mapGL_mem_of_componentGroup_eq_map hJ hδ⟩ : ℂ)⁻¹ • f := by
  rw [mem_levelFunctions_iff]
  constructor
  · intro hf δ hδ
    rw [← unitarySlash_map_mapGL]
    exact hf _ (by simp) _
  · intro hf γ hγ h
    obtain ⟨δ, hδ, rfl⟩ : γ ∈ Γ.map (mapGL ℚ) :=
      hJ ▸ AdelicExamples.GL2.mem_componentGroup_iff.mpr ⟨hγ, by simpa using h⟩
    rw [unitarySlash_map_mapGL]
    exact hf δ hδ

end ComponentGroup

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
      rw [val_lowerRight_of_eq_map N (AdelicExamples.GL2.map_mapGL_rat _), MonoidHom.coe_toHomUnits,
        Gamma0Map_apply]
      simp
    rw [levelCharacter_apply, hd, Units.val_inv_eq_inv_val, inv_inv]
  ext f
  rw [mem_levelFunctions_iff_of_componentGroup_eq_map (AdelicExamples.GL2.componentGroup_level0 N),
    mem_functionCharSpace_iff, Subtype.forall]
  exact forall₂_congr fun δ hδ ↦ by rw [hχ ⟨δ, hδ⟩]

variable {N} in
/-- **Level `K₁(N)`**: the functions of level `K₁(N)` and trivial character in weight `k` are those
invariant under the slash action of `Γ₁(N)`. -/
theorem mem_levelFunctions_level1_iff {k : ℤ} {f : ℍ → ℂ} :
    f ∈ levelFunctions (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k ↔
      ∀ δ ∈ Gamma1 N, f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = f := by
  rw [mem_levelFunctions_iff_of_componentGroup_eq_map (AdelicExamples.GL2.componentGroup_level1 N)]
  simp only [_root_.one_apply, Units.val_one, inv_one, one_smul]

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

/-- **The adelization at level `Γ₁(N)`.** Every slash-invariant form for `Γ₁(N)`, in particular
every modular form and every cusp form, with no condition on the diamond operators, has its
adelization at level `K₁(N)` with trivial character as an adelic lift. -/
theorem isAdelicLift_slashInvariantForm_Gamma1 {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f
      (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) :=
  adelize_isAdelicLift (mem_levelFunctions_level1_iff.mpr fun _ hδ ↦
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hδ))

/-- **From `K₀(N)` to `K₁(N)`**: an adelic lift at level `K₀(N)` with nebentypus `χ` is an adelic
lift of the same function at level `K₁(N)` with trivial character. -/
theorem IsAdelicLift.level1_of_level0 {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f φ) :
    IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ := by
  have hη : (levelCharacter N χ).comp (Subgroup.inclusion (level1_le_level0 ℚ _)) = 1 :=
    MonoidHom.ext fun u ↦ levelCharacter_eq_one_of_mem_level1 N χ u.property
  exact hη ▸ h.mono (level1_le_level0 ℚ _)

end Lift

/-! ### The central character -/

/-- **The central character with nebentypus `χ`** is `v ↦ χ(v mod N)⁻¹` on `Ô^×`. -/
theorem centralCharacter_levelCharacter (χ : (ZMod N)ˣ →* ℂˣ) (ε : (integralAdeles ℤ ℚ)ˣ) :
    centralCharacter (levelCharacter N χ) (map_scalar_integralUnits_le_level0 ℚ _)
        (IdeleGroup.ofFiniteIdele ℤ ℚ (Units.map ((integralAdeles ℤ ℚ).val.toRingHom : _ →* _) ε)) =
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
