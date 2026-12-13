/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic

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
  after extending scalars to any (not necessarily commutative) `ℤ_ℓ`-algebra in which `d`
  is a unit;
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
  have hu : IsUnit (deg f : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hℓ
  apply (Submodule.smul_mem_iff_of_isUnit (LinearMap.range (tateMap ℓ f)) hu).mp
  simpa only [Nat.cast_smul_eq_nsmul] using hf.nsmul_mem_range_tateMap ℓ y

/-- The `ℤ_ℓ`-linear equivalence of integral Tate modules induced by an isogeny of degree prime
to `ℓ`. -/
noncomputable def IsIsogeny.tateEquiv {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    A.tateModule ℓ ≃ₗ[ℤ_[ℓ]] B.tateModule ℓ :=
  LinearEquiv.ofBijective (tateMap ℓ f) (hf.tateMap_bijective ℓ hℓ)

/-- The equivalence induced by an isogeny of degree prime to `ℓ` is its Tate map. -/
@[simp]
theorem IsIsogeny.tateEquiv_apply {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f)
    (x : A.tateModule ℓ) : hf.tateEquiv ℓ hℓ x = tateMap ℓ f x := by
  rw [tateEquiv, LinearEquiv.ofBijective_apply]

/-- The underlying linear map of the equivalence induced by an isogeny of degree prime to `ℓ` is
its Tate map. -/
@[simp]
theorem IsIsogeny.toLinearMap_tateEquiv {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : ¬ ℓ ∣ deg f) :
    (hf.tateEquiv ℓ hℓ).toLinearMap = tateMap ℓ f :=
  LinearMap.ext (hf.tateEquiv_apply ℓ hℓ)

/-- If `ψ ∘ φ` is multiplication by `n`, then so is the composite of the base changes. -/
private theorem baseChange_comp_apply_of_comp_eq_nsmul {M N : Type*} [AddCommGroup M]
    [Module ℤ_[ℓ] M] [AddCommGroup N] [Module ℤ_[ℓ] N] (R : Type*) [Semiring R]
    [Algebra ℤ_[ℓ] R] {φ : M →ₗ[ℤ_[ℓ]] N} {ψ : N →ₗ[ℤ_[ℓ]] M} {n : ℕ}
    (h : ψ ∘ₗ φ = n • LinearMap.id) (x : R ⊗[ℤ_[ℓ]] M) :
    ψ.baseChange R (φ.baseChange R x) = (n : R) • x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ],
    LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply]
  simp only [Nat.cast_smul_eq_nsmul]

/-- The Tate map of an isogeny becomes bijective after extending scalars to any `ℤ_ℓ`-algebra in
which the degree of the isogeny is a unit. -/
theorem IsIsogeny.tateMap_baseChange_bijective_of_isUnit {f : A ⟶ B} (hf : IsIsogeny f)
    (R : Type*) [Semiring R] [Algebra ℤ_[ℓ] R] (hu : IsUnit (deg f : R)) :
    Function.Bijective ((tateMap ℓ f).baseChange R) := by
  obtain ⟨g, hgf, hfg⟩ := hf.exists_tateMap_comp_eq_nsmul ℓ
  -- Both composites of the base changes of `T_ℓ f` and `T_ℓ g` are multiplication by `deg f`.
  have hgf' := baseChange_comp_apply_of_comp_eq_nsmul ℓ R hgf
  have hfg' := baseChange_comp_apply_of_comp_eq_nsmul ℓ R hfg
  refine ⟨fun x y hxy ↦ hu.smul_left_cancel.1 ?_, fun y ↦ ?_⟩
  · rw [← hgf', ← hgf', hxy]
  · obtain ⟨z, rfl⟩ := hu.smul_bijective.surjective y
    exact ⟨(tateMap ℓ g).baseChange R z, hfg' z⟩

/-- **An isogeny induces an isomorphism of rational Tate modules.** The map
`F ⊗ T_ℓ A → F ⊗ T_ℓ B` induced by an isogeny is bijective for every division ring `F` of
characteristic zero over `ℤ_ℓ`; for `F = ℚ_ℓ` this is the map `V_ℓ A → V_ℓ B`. -/
theorem IsIsogeny.tateMap_baseChange_bijective {f : A ⟶ B} (hf : IsIsogeny f)
    (F : Type*) [DivisionRing F] [CharZero F] [Algebra ℤ_[ℓ] F] :
    Function.Bijective ((tateMap ℓ f).baseChange F) :=
  hf.tateMap_baseChange_bijective_of_isUnit ℓ F <|
    (Nat.cast_ne_zero.2 (deg_pos hf).ne').isUnit

end TauCeti.AlgebraicGeometry.AbelianVariety
