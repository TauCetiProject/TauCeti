/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Arithmetic
public import TauCeti.NumberTheory.ModularForms.Adelization.CentralCharacter
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.LowerRight
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Scalar
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Congruence
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Adelization at the levels `K₀(N)` and `K₁(N)`

Let `N ≥ 1`. For a character `χ` of `(ℤ/N)^×` the **level character** of `K₀(N)` is
`η(u) = χ(d_u)⁻¹`, where `d_u ∈ (ℤ/N)^×` is the lower-right entry of `u` modulo `N`. The rational
intersection of `K₀(N)` is `Γ₀(N)`, and the functions of level `K₀(N)` and character `η` in weight
`k` are the functions `f : ℍ → ℂ` with `f ∣[k] γ = χ(d_γ) f` for `γ ∈ Γ₀(N)`, that is, Tau Ceti's
`TauCeti.functionCharSpace k χ`. So the modular forms of weight `k`, level `N` and nebentypus `χ`
have adelic lifts at level `K₀(N)`. Likewise, functions invariant under `Γ₁(N)`, without a
condition on the diamond operators, have adelic lifts at level `K₁(N)` with trivial character; this
holds for `N = 0` too.

The central character of the lift with nebentypus `χ` is `v ↦ χ(v mod N)⁻¹` on `Ô^×`, and it is
trivial on `ℝ_{>0}`. At a prime `p ∤ N` it takes the value `χ(p)` at `p ∈ ℚ_p^×`.

## Main definitions

* `TauCeti.AdelicGL2.levelCharacter N χ`: the character `u ↦ χ(d_u)⁻¹` of `K₀(N)`, where
  `u ↦ d_u` is `IsDedekindDomain.FiniteAdeleRing.lowerRightZMod N`.

## Main results

* `TauCeti.AdelicGL2.mem_levelFunctions_iff_of_componentGroup_eq_map`: the functions of level `J`
  when the rational intersection of `J` is the image of a subgroup `Γ` of `SL₂(ℤ)`.
* `TauCeti.AdelicGL2.lowerRightZMod_map_mapGL`: the lower-right character of `K₀(N)` at the finite
  part of a matrix in `Γ₀(N)`.
* `TauCeti.AdelicGL2.isOpen_ker_levelCharacter`: the level character has open kernel.
* `TauCeti.AdelicGL2.levelFunctions_level0`: the functions of level `K₀(N)` and character
  `levelCharacter N χ` are `functionCharSpace k χ`.
* `TauCeti.AdelicGL2.mem_levelFunctions_level1_iff`: the functions of level `K₁(N)` and trivial
  character are those invariant under `Γ₁(N)`.
* `TauCeti.AdelicGL2.isAdelicLift_of_mem_functionCharSpace`,
  `TauCeti.AdelicGL2.isAdelicLift_slashInvariantForm_Gamma1`: the resulting adelic lifts.
* `TauCeti.AdelicGL2.IsAdelicLift.level1_of_level0`: a lift at level `K₀(N)` with nebentypus `χ` is
  the lift at level `K₁(N)` with trivial character.
* `TauCeti.AdelicGL2.centralCharacter_levelCharacter`: the central character on `Ô^×`.
* `TauCeti.AdelicGL2.centralCharacter_levelCharacter_unitsOfAdicCompletion`: the central character
  at a prime `p ∤ N`.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField Rat.HeightOneSpectrum
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

variable (N : ℕ) [NeZero N]

/-! ### The level character -/

/-- The **level character** of `K₀(N)` attached to a character `χ` of `(ℤ/N)^×`:
`u ↦ χ(d_u)⁻¹`. -/
def levelCharacter (χ : (ZMod N)ˣ →* ℂˣ) : level0 ℚ (Ideal.span {(N : ℤ)}) →* ℂˣ :=
  (χ.comp (lowerRightZMod N))⁻¹

/-- The level character is `u ↦ χ(d_u)⁻¹`. -/
@[simp]
theorem levelCharacter_apply (χ : (ZMod N)ˣ →* ℂˣ) (u : level0 ℚ (Ideal.span {(N : ℤ)})) :
    levelCharacter N χ u = (χ (lowerRightZMod N u))⁻¹ :=
  (rfl)

/-- The level character is trivial on `K₁(N)`. -/
theorem levelCharacter_eq_one_of_mem_level1 (χ : (ZMod N)ˣ →* ℂˣ)
    {u : level0 ℚ (Ideal.span {(N : ℤ)})}
    (hu : (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)})) :
    levelCharacter N χ u = 1 := by
  rw [levelCharacter_apply, lowerRightZMod_eq_one_iff.mpr hu, map_one, inv_one]

/-- The kernel of the level character of `K₀(N)` is open: it contains `K₁(N)`. -/
theorem isOpen_ker_levelCharacter (χ : (ZMod N)ˣ →* ℂˣ) :
    IsOpen ((levelCharacter N χ).ker : Set (level0 ℚ (Ideal.span {(N : ℤ)}))) := by
  have hle : (level1 ℚ (Ideal.span {(N : ℤ)})).subgroupOf (level0 ℚ (Ideal.span {(N : ℤ)})) ≤
      (levelCharacter N χ).ker := fun u hu ↦
    MonoidHom.mem_ker.2 (levelCharacter_eq_one_of_mem_level1 N χ (Subgroup.mem_subgroupOf.1 hu))
  exact Subgroup.isOpen_mono hle (Subgroup.subgroupOf_isOpen _ _
    (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))))

/-- At the finite part of a matrix `γ ∈ Γ₀(N)` the lower-right character of `K₀(N)` is the
lower-right entry of `γ` modulo `N`. -/
theorem lowerRightZMod_map_mapGL (γ : Gamma0 N)
    (h : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
      (mapGL ℚ (γ : SL(2, ℤ))) ∈ level0 ℚ (Ideal.span {(N : ℤ)})) :
    lowerRightZMod N ⟨_, h⟩ = (Gamma0Map N).toHomUnits γ := by
  refine Units.ext ?_
  rw [val_lowerRightZMod_of_eq_map N (γ := (γ : SL(2, ℤ)).toGL)
    (by ext; simp [mapGL_coe_matrix]), MonoidHom.coe_toHomUnits, Gamma0Map_apply]
  simp

/-! ### Functions of level `K₀(N)` and `K₁(N)` -/

section ComponentGroup

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {Γ : Subgroup SL(2, ℤ)}

/-- If the rational intersection of `J` is the image of `Γ ⊆ SL₂(ℤ)`, then the functions of level
`J` and character `η` in weight `k` are the functions `f` with `f ∣[k] δ = η(δ_f)⁻¹ f` for
`δ ∈ Γ`. -/
theorem mem_levelFunctions_iff_of_componentGroup_eq_map
    (hJ : AdelicExamples.GL2.componentGroup J 1 = Γ.map (mapGL ℚ)) {η : J →* ℂˣ} {k : ℤ}
    {f : ℍ → ℂ} :
    f ∈ levelFunctions J η k ↔ ∀ (δ : SL(2, ℤ)) (hδ : δ ∈ Γ),
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) =
        (η ⟨_, AdelicExamples.GL2.map_mapGL_mem_of_componentGroup_eq_map hJ hδ⟩ : ℂ)⁻¹ • f := by
  rw [mem_levelFunctions_iff]
  constructor
  · intro hf δ hδ
    rw [← unitarySlash_mapGL, ← map_mapGL (S := ℚ)]
    exact hf _ (by simp) _
  · intro hf γ hγ h
    obtain ⟨δ, hδ, rfl⟩ : γ ∈ Γ.map (mapGL ℚ) :=
      hJ ▸ AdelicExamples.GL2.mem_componentGroup_iff.mpr ⟨hγ, by simpa using h⟩
    rw [map_mapGL, unitarySlash_mapGL]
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
    rw [levelCharacter_apply, lowerRightZMod_map_mapGL, Units.val_inv_eq_inv_val, inv_inv]
  ext f
  rw [mem_levelFunctions_iff_of_componentGroup_eq_map (AdelicExamples.GL2.componentGroup_level0 N),
    mem_functionCharSpace_iff, Subtype.forall]
  exact forall₂_congr fun δ hδ ↦ by rw [hχ ⟨δ, hδ⟩]

omit [NeZero N] in
variable {N} in
/-- **Level `K₁(N)`**, for every `N`: the functions of level `K₁(N)` and trivial character in weight
`k` are those invariant under the slash action of `Γ₁(N)`. -/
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

omit [NeZero N] in
/-- **The adelization at level `Γ₁(N)`**, for every `N`. Every slash-invariant form for `Γ₁(N)`, in
particular every modular form and every cusp form, with no condition on the diamond operators, has
its adelization at level `K₁(N)` with trivial character as an adelic lift. -/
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
    IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ :=
  h.mono_of_forall_eq_one (level1_le_level0 ℚ _) fun _ hu ↦
    levelCharacter_eq_one_of_mem_level1 N χ hu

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
  rw [val_lowerRightZMod N (g := GeneralLinearGroup.scalar (Fin 2) ε)
    (by rw [integralGL_def, GeneralLinearGroup.map_scalar])]
  simp

-- `ℚ_p` is a `ℚ`-algebra as an adic completion of `ℚ` and as a field of characteristic zero; the
-- lemmas on finite adeles use the former structure.
attribute [-instance] DivisionRing.toRatAlgebra in
/-- The finite idele `p⁻¹ z` is everywhere integral, where `z` has component `p` at the place `p`
and `1` elsewhere. -/
private theorem unitEmbedding_inv_mul_unitsOfAdicCompletion_mem_integralUnits {p : ℕ}
    (hp : p.Prime) {u : ((primePlace hp).adicCompletion ℚ)ˣ}
    (hu : (u : (primePlace hp).adicCompletion ℚ) = p) :
    (FiniteAdeleRing.unitEmbedding ℤ ℚ (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hp.ne_zero)))⁻¹ *
      unitsOfAdicCompletion ℚ (primePlace hp) u ∈ integralUnits ℤ ℚ := by
  set q : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hp.ne_zero)
  refine mem_integralUnits_iff.2 fun v ↦ ?_
  rw [← coe_unitsProj_apply, map_mul, map_inv, unitsProj_unitEmbedding]
  obtain rfl | hv := eq_or_ne v (primePlace hp)
  · have : Units.map (algebraMap ℚ ((primePlace hp).adicCompletion ℚ)).toMonoidHom q = u :=
      Units.ext (by simp [q, hu])
    rw [this, unitsProj_unitsOfAdicCompletion]
    simp
  · have := valuation_natGenerator_of_ne (R := ℤ) hv
    rw [show natGenerator (primePlace hp) = p from natGenerator_primesEquiv_symm _] at this
    have h' : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) p) = 1 :=
      (v.valuedAdicCompletion_eq_valuation' _).trans this
    rw [unitsProj_unitsOfAdicCompletion_of_ne hv, mul_one]
    simpa [q] using h'

-- As in the previous lemma, use the `ℚ`-algebra structure of an adic completion on `ℚ_p`.
attribute [-instance] DivisionRing.toRatAlgebra in
/-- **The central character with nebentypus `χ` at a prime `p ∤ N`** takes the value `χ(p)` at the
idele with component `p` at the place `p` and `1` elsewhere. -/
theorem centralCharacter_levelCharacter_unitsOfAdicCompletion (χ : (ZMod N)ˣ →* ℂˣ)
    {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) {u : ((primePlace hp).adicCompletion ℚ)ˣ}
    (hu : (u : (primePlace hp).adicCompletion ℚ) = p) :
    centralCharacter (levelCharacter N χ) (map_scalar_integralUnits_le_level0 ℚ _)
        (IdeleGroup.ofFiniteIdele ℤ ℚ (unitsOfAdicCompletion ℚ (primePlace hp) u)) =
      χ (ZMod.unitOfCoprime p hpN) := by
  set q : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hp.ne_zero)
  set z := unitsOfAdicCompletion ℚ (primePlace hp) u
  have hmem : (FiniteAdeleRing.unitEmbedding ℤ ℚ q)⁻¹ * z ∈ integralUnits ℤ ℚ :=
    unitEmbedding_inv_mul_unitsOfAdicCompletion_mem_integralUnits hp hu
  rw [← range_units_map_val_eq_integralUnits] at hmem
  obtain ⟨ε, hε⟩ := hmem
  have hz : IdeleGroup.ofFiniteIdele ℤ ℚ z = IdeleGroup.unitEmbedding ℤ ℚ q *
      IdeleGroup.ratEquiv.symm ((Units.map (algebraMap ℚ ℝ) q)⁻¹, 1) *
        IdeleGroup.ofFiniteIdele ℤ ℚ
          (Units.map ((integralAdeles ℤ ℚ).val.toRingHom : _ →* _) ε) := by
    apply IdeleGroup.ratEquiv.injective
    rw [hε]
    simp
  have hpos : 0 < (((Units.map (algebraMap ℚ ℝ) q)⁻¹ : ℝˣ) : ℝ) := by
    simpa [q] using hp.pos
  rw [hz, map_mul, map_mul, centralCharacter_unitEmbedding, centralCharacter_real _ hpos, one_mul,
    one_mul, centralCharacter_levelCharacter, ← map_inv]
  congr 1
  rw [inv_eq_iff_mul_eq_one, mul_comm]
  refine Units.ext ?_
  have h1 := integralAdelesToZMod_congr N (x := (p : integralAdeles ℤ ℚ) * ε) (y := 1)
      fun v hvN ↦ by
    have hv : v ≠ primePlace hp := fun h ↦ not_span_le_asIdeal_primePlace hp hpN (h ▸ hvN)
    have := congrArg (unitsProj ℚ v) hε
    rw [map_mul, map_inv, unitsProj_unitsOfAdicCompletion_of_ne hv, mul_one,
      unitsProj_unitEmbedding] at this
    have h2 : ((ε : integralAdeles ℤ ℚ) : FiniteAdeleRing ℤ ℚ) v = (p : v.adicCompletion ℚ)⁻¹ := by
      simpa [q] using congrArg Units.val this
    have h3 : (p : FiniteAdeleRing ℤ ℚ) v = (p : v.adicCompletion ℚ) := by
      rw [← map_natCast (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)),
        FiniteAdeleRing.algebraMap_apply]
      exact map_natCast (algebraMap ℚ (v.adicCompletion ℚ)) p
    rw [MulMemClass.coe_mul, FiniteAdeleRing.mul_apply, h2]
    simp [h3, hp.ne_zero]
  simpa using h1

end AdelicGL2

end TauCeti
