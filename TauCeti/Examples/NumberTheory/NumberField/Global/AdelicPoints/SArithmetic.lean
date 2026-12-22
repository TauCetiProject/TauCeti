/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SpecialLinear

/-!
# Examples of arithmetic subgroups

* For the additive group `G_a` over `ℚ` and a nonzero integer `m`, the subgroups `ℤ` and `m⁻¹ℤ` of
  `G_a(ℚ) = ℚ` are commensurable arithmetic subgroups: `ℤ` has index `m` in `m⁻¹ℤ`. They are
  distinct for `m ≠ ±1`.
* A subgroup of finite index in `SL₂(ℤ)` is an arithmetic subgroup of `SL₂(ℚ)`. If it is not a
  congruence subgroup, it is not of the form `SL₂(ℚ) ∩ x U x⁻¹` for an open subgroup `U` of
  `SL₂(𝔸_f)`: the arithmetic subgroups attached to levels are not all the arithmetic subgroups.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §4, p. 42.
-/

public section

open IsDedekindDomain TensorProduct CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.SArithmeticExamples

open AdelicPoints IntegralModel

/-! ### The additive group -/

/-- The coordinate of `G_a` generates its coordinate algebra. -/
theorem adjoin_ι_one (O : Type*) [CommRing O] :
    Algebra.adjoin O {SymmetricAlgebra.ι O O 1} = ⊤ := by
  have h := SymmetricAlgebra.adjoin_range_ι_comp_eq_top_of_span_eq_top (R := O) (M := O)
    (fun _ : Unit ↦ 1) (by simp)
  rwa [Set.range_comp, Set.range_const, Set.image_singleton] at h

/-- The standard integral model of `G_a` over `ℤ`. -/
noncomputable def additiveModel :
    SIntegerModel ℤ ℚ (SymmetricAlgebra ℚ ℚ) (∅ : Set (HeightOneSpectrum ℤ)) where
  coord := .of _ (SymmetricAlgebra ((∅ : Set (HeightOneSpectrum ℤ)).integer ℚ)
    ((∅ : Set (HeightOneSpectrum ℤ)).integer ℚ))
  finitePresentation := Algebra.FinitePresentation.of_finiteType.1 <|
    ⟨⟨{SymmetricAlgebra.ι _ _ 1}, by
      simpa using adjoin_ι_one ((∅ : Set (HeightOneSpectrum ℤ)).integer ℚ)⟩⟩
  genericFiberEquiv := AdditiveGroup.gaScalarTensorBialgEquiv

/-- The subgroup `ℤ a` of `G_a(ℚ) = ℚ`. -/
noncomputable def multiples (a : ℚ) : Subgroup (WithConv (SymmetricAlgebra ℚ ℚ →ₐ[ℚ] ℚ)) :=
  (AddSubgroup.toSubgroup (AddSubgroup.zmultiples a)).comap
    (AdditiveGroup.gaPointsMulEquiv (R := ℚ) (A := ℚ)).toMonoidHom

/-- A point of `G_a(ℚ)` lies in `ℤ a` exactly when its coordinate does. -/
theorem mem_multiples {a : ℚ} {g : WithConv (SymmetricAlgebra ℚ ℚ →ₐ[ℚ] ℚ)} :
    g ∈ multiples a ↔ g.ofConv (SymmetricAlgebra.ι ℚ ℚ 1) ∈ AddSubgroup.zmultiples a := by
  rw [← AdditiveGroup.toAdd_gaPointsMulEquiv]
  rfl

/-- The global integral points of the standard model of `G_a` are `ℤ`. -/
theorem globalPoints_additiveModel :
    additiveModel.globalPoints ∅ subset_rfl = multiples 1 := by
  ext g
  rw [additiveModel.mem_globalPoints_iff_of_adjoin_eq_top subset_rfl (adjoin_ι_one _),
    mem_multiples, AddSubgroup.mem_zmultiples_iff]
  have h : additiveModel.genericFiberEquiv (1 ⊗ₜ SymmetricAlgebra.ι _ _ 1) =
      SymmetricAlgebra.ι ℚ ℚ 1 := by
    refine (AdditiveGroup.gaScalarTensorBialgEquiv_tmul_ι _ _).trans ?_
    rw [map_one, one_smul]
  have key : g.ofConv (additiveModel.genericFiberEquiv (1 ⊗ₜ SymmetricAlgebra.ι _ _ 1)) ∈
      (∅ : Set (HeightOneSpectrum ℤ)).integer ℚ ↔
        ∃ a : ℤ, a • (1 : ℚ) = g.ofConv (SymmetricAlgebra.ι ℚ ℚ 1) := by
    rw [h, Set.mem_integer_empty_iff]
    simp
  exact ⟨fun H ↦ key.1 (H _ rfl), fun H _ hx ↦ hx ▸ key.2 H⟩

/-- `ℤ` is an arithmetic subgroup of `G_a(ℚ)`. -/
theorem isSArithmetic_multiples_one :
    IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) (multiples 1) :=
  globalPoints_additiveModel ▸ additiveModel.isSArithmetic_globalPoints subset_rfl

/-- `ℤ` lies in `m⁻¹ℤ`. -/
theorem multiples_one_le {m : ℕ} (hm : m ≠ 0) : multiples 1 ≤ multiples (m : ℚ)⁻¹ := by
  intro g hg
  rw [mem_multiples] at hg ⊢
  refine AddSubgroup.zmultiples_le_of_mem ?_ hg
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp [hm]⟩

/-- `ℤ` has index `m` in `m⁻¹ℤ`. -/
theorem relIndex_multiples {m : ℕ} (hm : m ≠ 0) :
    (multiples 1).relIndex (multiples (m : ℚ)⁻¹) = m := by
  have h := AddSubgroup.relIndex_zmultiples_zsmul_zsmul (m : ℚ)⁻¹ m 1
  rw [multiples, multiples, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective AdditiveGroup.gaPointsMulEquiv.surjective,
    AddSubgroup.relIndex_toSubgroup]
  have h₀ : addOrderOf (m : ℚ)⁻¹ = 0 :=
    addOrderOf_eq_zero (not_isOfFinAddOrder_of_isAddTorsionFree (by simpa using hm))
  simpa [hm, h₀] using h

/-- `m⁻¹ℤ` is an arithmetic subgroup of `G_a(ℚ)`. -/
theorem isSArithmetic_multiples_inv {m : ℕ} (hm : m ≠ 0) :
    IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) (multiples (m : ℚ)⁻¹) :=
  isSArithmetic_multiples_one.of_commensurable
    ⟨Subgroup.isFiniteRelIndex_of_le_left _ (multiples_one_le hm),
      ⟨by rw [relIndex_multiples hm]; exact hm⟩⟩

/-! ### The special linear group -/

/-- The image in `SL₂(ℚ)`, read as rational points, of a subgroup of `SL₂(ℤ)`. -/
noncomputable def rationalImage (Γ : Subgroup SL(2, ℤ)) :
    Subgroup (WithConv (SpecialLinear.coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] ℚ)) :=
  Γ.map ((SpecialLinear.pointsMulEquiv (A := ℚ) ℚ 2).symm.toMonoidHom.comp
    (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℚ)))

/-- A subgroup of finite index in `SL₂(ℤ)` is an arithmetic subgroup of `SL₂(ℚ)`. -/
theorem isSArithmetic_rationalImage (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) (rationalImage Γ) := by
  have htop : rationalImage ⊤ = (SIntegerModel.specialLinear ℚ 2
      (∅ : Set (HeightOneSpectrum ℤ))).globalPoints ∅ subset_rfl := by
    rw [rationalImage, ← Subgroup.map_map, ← MonoidHom.range_eq_map,
      ← SIntegerModel.map_globalPoints_specialLinear_empty, Subgroup.map_map]
    simp
  have hfin : (rationalImage Γ).IsFiniteRelIndex (rationalImage ⊤) := by
    have : Γ.IsFiniteRelIndex ⊤ := ⟨by
      rw [Subgroup.relIndex_top_right]
      exact Subgroup.FiniteIndex.index_ne_zero⟩
    exact this.map _
  have h := SIntegerModel.isSArithmetic_globalPoints
    (SIntegerModel.specialLinear ℚ 2 (∅ : Set (HeightOneSpectrum ℤ))) subset_rfl
  exact (htop ▸ h).of_le (Subgroup.map_mono le_top)

/-- **Not every arithmetic subgroup is attached to a level.** If `Γ` is a noncongruence subgroup of
`SL₂(ℤ)`, then its image in `SL₂(ℚ)` is not `SL₂(ℚ) ∩ x U x⁻¹` for any open subgroup `U` of
`SL₂(𝔸_f)`. -/
theorem rationalImage_ne_levelArithmetic {Γ : Subgroup SL(2, ℤ)} (hΓ : ¬IsCongruenceSubgroup Γ)
    (x : FiniteAdelicPoints ℤ ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2))
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2)))) :
    rationalImage Γ ≠ levelArithmetic x U := by
  intro h
  obtain ⟨N, hN, hNU⟩ := exists_ne_bot_forall_mem_levelArithmetic_specialLinear x hU
  -- `Γ(m)` lies in `Γ` for every nonzero `m ∈ N`.
  obtain ⟨m, hmN, hm⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  refine hΓ ⟨m.natAbs, Int.natAbs_ne_zero.2 hm, fun γ hγ ↦ ?_⟩
  have hmem := hNU γ fun i j ↦ by
    have hij := congrArg (fun M : SL(2, ZMod m.natAbs) ↦ M i j) (Gamma_mem'.1 hγ)
    refine N.mem_of_dvd (Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)) hmN
    rw [Int.cast_sub, sub_eq_zero]
    refine hij.trans ?_
    by_cases hij' : i = j <;> simp [Matrix.one_apply, hij']
  rw [← h] at hmem
  obtain ⟨δ, hδ, hδγ⟩ := hmem
  have hδγ' := (SpecialLinear.pointsMulEquiv (A := ℚ) ℚ 2).symm.injective hδγ
  have : δ = γ := by
    ext i j
    have := congrArg (fun M : SL(2, ℚ) ↦ M i j) hδγ'
    simpa using this
  exact this ▸ hδ

end TauCeti.SArithmeticExamples
