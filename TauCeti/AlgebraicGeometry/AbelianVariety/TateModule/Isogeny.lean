/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tate modules of isogenies

An isogeny `f : A ⟶ B` of degree `d` has a quasi-inverse `g : B ⟶ A` with `f ≫ g = [d]` and
`g ≫ f = [d]`. On integral Tate modules, `T_ℓ g` therefore inverts `T_ℓ f` up to multiplication
by `d`. Since `T_ℓ A` is torsion-free over `ℤ_ℓ`, this gives:

* `AbelianVariety.IsIsogeny.tateMap_injective`: `T_ℓ f` is injective;
* `AbelianVariety.IsIsogeny.nsmul_mem_range_tateMap`: the image of `T_ℓ f` contains `d • T_ℓ B`;
* `AbelianVariety.IsIsogeny.tateMap_bijective`: if `ℓ` does not divide `d`, then `T_ℓ f` is
  bijective, and `AbelianVariety.IsIsogeny.tateEquiv` is the resulting `ℤ_ℓ`-linear equivalence
  `T_ℓ A ≃ T_ℓ B`;
* `AbelianVariety.IsIsogeny.tateMap_baseChange_bijective_of_isUnit`: `T_ℓ f` becomes bijective
  after extending scalars to any `ℤ_ℓ`-algebra in which `d` is a unit;
* `AbelianVariety.IsIsogeny.tateMap_baseChange_bijective`: in particular, for every isogeny, the
  induced map `V_ℓ A → V_ℓ B` on the rational Tate modules `V_ℓ = ℚ_ℓ ⊗ T_ℓ` is bijective.

These statements make no assumption relating `ℓ` to the characteristic of the base field.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 8.6 and §10.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- For an isogeny `f` of degree `d` there is a homomorphism `g` in the reverse direction whose
Tate map inverts that of `f` up to multiplication by `d`, on both sides. -/
theorem IsIsogeny.exists_tateMap_comp_eq_nsmul {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ g : B ⟶ A, tateMap ℓ g ∘ₗ tateMap ℓ f = deg f • LinearMap.id ∧
      tateMap ℓ f ∘ₗ tateMap ℓ g = deg f • LinearMap.id := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_comp_eq_mulBy_deg
  refine ⟨g, ?_, ?_⟩
  · rw [← tateMap_comp, hfg, tateMap_mulBy, natCast_zsmul]
  · rw [← tateMap_comp, hgf, tateMap_mulBy, natCast_zsmul]

/-- **The Tate map of an isogeny is injective.** -/
theorem IsIsogeny.tateMap_injective {f : A ⟶ B} (hf : IsIsogeny f) :
    Function.Injective (tateMap ℓ f) := by
  obtain ⟨g, hgf, -⟩ := hf.exists_tateMap_comp_eq_nsmul ℓ
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h : (deg f : ℤ_[ℓ]) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← LinearMap.id_apply (R := ℤ_[ℓ]) x, ← LinearMap.smul_apply,
      ← hgf, LinearMap.comp_apply, hx, map_zero]
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (deg_pos hf).ne')

/-- The image of the Tate map of an isogeny `f` contains the multiples by the degree of `f`. -/
theorem IsIsogeny.nsmul_mem_range_tateMap {f : A ⟶ B} (hf : IsIsogeny f)
    (y : B.tateModule ℓ) : deg f • y ∈ LinearMap.range (tateMap ℓ f) := by
  obtain ⟨g, -, hfg⟩ := hf.exists_tateMap_comp_eq_nsmul ℓ
  exact ⟨tateMap ℓ g y, by
    rw [← LinearMap.comp_apply, hfg, LinearMap.smul_apply, LinearMap.id_apply]⟩

/-- **The Tate map of an isogeny of degree prime to `ℓ` is bijective.** -/
theorem IsIsogeny.tateMap_bijective {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    Function.Bijective (tateMap ℓ f) := by
  refine ⟨hf.tateMap_injective ℓ, fun y ↦ ?_⟩
  have hu : IsUnit (deg f : ℤ_[ℓ]) := PadicInt.isUnit_iff.2 <|
    PadicInt.norm_natCast_eq_one_iff.2 <| (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hℓ
  obtain ⟨x, hx⟩ := hf.nsmul_mem_range_tateMap ℓ (hu.unit⁻¹ • y)
  refine ⟨x, ?_⟩
  rw [hx, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Units.smul_def, smul_smul, IsUnit.mul_val_inv, one_smul]

/-- The `ℤ_ℓ`-linear equivalence of integral Tate modules induced by an isogeny of degree prime
to `ℓ`. -/
noncomputable def IsIsogeny.tateEquiv {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    A.tateModule ℓ ≃ₗ[ℤ_[ℓ]] B.tateModule ℓ :=
  LinearEquiv.ofBijective (tateMap ℓ f) (hf.tateMap_bijective ℓ hℓ)

/-- The equivalence induced by an isogeny of degree prime to `ℓ` is its Tate map. -/
@[simp]
theorem IsIsogeny.tateEquiv_apply {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f)
    (x : A.tateModule ℓ) : hf.tateEquiv ℓ hℓ x = tateMap ℓ f x :=
  (rfl)

/-- The underlying linear map of the equivalence induced by an isogeny of degree prime to `ℓ` is
its Tate map. -/
@[simp]
theorem IsIsogeny.toLinearMap_tateEquiv {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    (hf.tateEquiv ℓ hℓ).toLinearMap = tateMap ℓ f :=
  (rfl)

/-- The Tate map of an isogeny becomes bijective after extending scalars to any `ℤ_ℓ`-algebra in
which the degree of the isogeny is a unit. -/
theorem IsIsogeny.tateMap_baseChange_bijective_of_isUnit {f : A ⟶ B} (hf : IsIsogeny f)
    (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R] (hu : IsUnit (deg f : R)) :
    Function.Bijective ((tateMap ℓ f).baseChange R) := by
  obtain ⟨g, hgf, hfg⟩ := hf.exists_tateMap_comp_eq_nsmul ℓ
  -- The base change of `g`, divided by the degree, is a two-sided inverse.
  refine (LinearEquiv.ofLinearMap (re₁₂ := .ids) (re₂₁ := .ids) ((tateMap ℓ f).baseChange R)
    ((hu.unit⁻¹ : Rˣ) • (tateMap ℓ g).baseChange R) ?_ ?_).bijective
  all_goals
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, ← LinearMap.baseChange_comp, hfg, hgf,
      ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], LinearMap.baseChange_smul, LinearMap.baseChange_id]
    rw [Units.smul_def, ← algebraMap_smul R (deg f : ℤ_[ℓ]), smul_smul, map_natCast,
      IsUnit.val_inv_mul, one_smul]

/-- **An isogeny induces an isomorphism of rational Tate modules.** The map
`F ⊗ T_ℓ A → F ⊗ T_ℓ B` induced by an isogeny is bijective for every field `F` of characteristic
zero over `ℤ_ℓ`; for `F = ℚ_ℓ` this is the map `V_ℓ A → V_ℓ B`. -/
theorem IsIsogeny.tateMap_baseChange_bijective {f : A ⟶ B} (hf : IsIsogeny f)
    (F : Type*) [Field F] [CharZero F] [Algebra ℤ_[ℓ] F] :
    Function.Bijective ((tateMap ℓ f).baseChange F) :=
  hf.tateMap_baseChange_bijective_of_isUnit ℓ F <|
    (Nat.cast_ne_zero.2 (deg_pos hf).ne').isUnit

end TauCeti.AlgebraicGeometry.AbelianVariety
