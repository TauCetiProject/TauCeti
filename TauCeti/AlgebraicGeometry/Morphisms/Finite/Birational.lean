/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Finite birational morphisms of integral schemes

Let `f : X ⟶ Y` be a finite dominant morphism of integral schemes whose pullback of rational
functions `f^* : K(Y) ⟶ K(X)` is an isomorphism. Then `f` is an isomorphism over a nonempty open
of `Y`. Over a nonempty affine open `V` of `Y`, the map `Γ(Y, V) → Γ(X, f ⁻¹ V)` is a finite
extension of domains with the same fraction field; clearing the denominators of finitely many
module generators gives a nonzero `s ∈ Γ(Y, V)` with `s · Γ(X, f ⁻¹ V) ⊆ Γ(Y, V)`, and `f` is an
isomorphism over the basic open `D(s)`.

This is the step showing that an alteration of generic degree one between integral schemes is a
modification.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isIso_morphismRestrict_of_isFinite`: a finite dominant
  morphism of integral schemes inducing an isomorphism of function fields is an isomorphism over
  a nonempty open of its target.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- If `f` is finite between integral schemes and `f^*` is an isomorphism of function fields, then
over a nonempty affine open `V` some nonzero `s ∈ Γ(Y, V)` multiplies every section of `𝒪_X` over
`f ⁻¹ V` into the image of `Γ(Y, V)`. -/
private theorem exists_ne_zero_forall_mul_mem_range [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsFinite f] [IsDominant f] [IsIso f.functionFieldMap] {V : Y.Opens} (hV : IsAffineOpen V)
    [Nonempty V] [Nonempty (f ⁻¹ᵁ V)] :
    ∃ s : Γ(Y, V), s ≠ 0 ∧ ∀ b : Γ(X, f ⁻¹ᵁ V), ∃ a : Γ(Y, V), f.app V s * b = f.app V a := by
  let := (f.app V).hom.toAlgebra
  have : Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := f.finite_app V hV
  have := functionField_isFractionRing_of_isAffineOpen Y V hV
  obtain ⟨σ, hσ⟩ := Module.Finite.fg_top (R := Γ(Y, V)) (M := Γ(X, f ⁻¹ᵁ V))
  -- The sections over `f ⁻¹ V`, viewed as rational functions on `Y`.
  let g : Γ(X, f ⁻¹ᵁ V) → Y.functionField :=
    fun b ↦ f.functionFieldEquiv.symm (X.germToFunctionField (f ⁻¹ᵁ V) b)
  obtain ⟨⟨s, hs⟩, hsσ⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Γ(Y, V)) σ g
  refine ⟨s, nonZeroDivisors.ne_zero hs, fun b ↦ ?_⟩
  -- The sections `b` with `s • b` in the image of `Γ(Y, V)` form a submodule containing `σ`.
  let M : Submodule Γ(Y, V) Γ(X, f ⁻¹ᵁ V) :=
    (LinearMap.range (Algebra.linearMap Γ(Y, V) Γ(X, f ⁻¹ᵁ V))).comap
      (LinearMap.mulLeft Γ(Y, V) (algebraMap Γ(Y, V) Γ(X, f ⁻¹ᵁ V) s))
  suffices hM : (⊤ : Submodule Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) ≤ M by
    obtain ⟨a, ha⟩ := hM Submodule.mem_top (x := b)
    exact ⟨a, ha.symm⟩
  rw [← hσ, Submodule.span_le]
  intro c hc
  obtain ⟨a, ha⟩ := hsσ c hc
  refine ⟨a, X.germToFunctionField_injective (f ⁻¹ᵁ V) ?_⟩
  have hgerm (r : Γ(Y, V)) : X.germToFunctionField (f ⁻¹ᵁ V) (f.app V r) =
      f.functionFieldMap (algebraMap Γ(Y, V) Y.functionField r) :=
    (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap V) r).symm
  have hc : X.germToFunctionField (f ⁻¹ᵁ V) c = f.functionFieldMap (g c) := by
    rw [← f.functionFieldEquiv_apply, RingEquiv.apply_symm_apply]
  simp only [Algebra.linearMap_apply, LinearMap.mulLeft_apply, RingHom.algebraMap_toAlgebra]
  rw [map_mul, hgerm, hgerm, hc, ← map_mul, ← Algebra.smul_def, ← ha]

/-- **A finite birational morphism of integral schemes is an isomorphism over a nonempty open.**
If `f : X ⟶ Y` is a finite dominant morphism of integral schemes whose pullback of rational
functions `f^* : K(Y) ⟶ K(X)` is an isomorphism, then `f` is an isomorphism over some nonempty
open of `Y`. -/
theorem exists_isIso_morphismRestrict_of_isFinite [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsFinite f] [IsDominant f] [IsIso f.functionFieldMap] :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ IsIso (f ∣_ U) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint Y)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨_, hηV⟩⟩
  have : Nonempty (f ⁻¹ᵁ V) :=
    ⟨⟨genericPoint X, by simpa [f.genericPoint_eq_of_isDominant] using hηV⟩⟩
  have hV' : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f
  obtain ⟨s, hs0, hs⟩ := f.exists_ne_zero_forall_mul_mem_range hV
  refine ⟨Y.basicOpen s, ?_, ?_⟩
  · rw [← Set.ne_empty_iff_nonempty, Ne, ← TopologicalSpace.Opens.coe_bot, SetLike.coe_set_eq,
      basicOpen_eq_bot_iff]
    exact hs0
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  rw [isIso_morphismRestrict_iff_isIso_app f (hV.basicOpen s), ConcreteCategory.isIso_iff_bijective]
  refine ⟨f.app_injective _, ?_⟩
  -- On localizations, `f.app (D(s))` is `Γ(Y, V)_s → Γ(X, f ⁻¹ V)_{f^* s}`.
  let := hV.isLocalization_basicOpen s
  let := hV'.isLocalization_basicOpen (f.app V s)
  rw [hV.app_basicOpen_eq_away_map f hV' s, ConcreteCategory.coe_comp]
  refine (ConcreteCategory.bijective_of_isIso _).2.comp fun y ↦ ?_
  obtain ⟨⟨b, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (.powers (f.app V s)) y
  obtain ⟨a, ha⟩ := hs b
  refine ⟨IsLocalization.mk' _ a (⟨s ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers s), ?_⟩
  rw [CommRingCat.ofHom_apply, IsLocalization.Away.map, IsLocalization.map_mk',
    IsLocalization.mk'_eq_iff_eq]
  simp only [pow_succ, map_mul, map_pow, ← ha]
  ring

end AlgebraicGeometry.Scheme.Hom
