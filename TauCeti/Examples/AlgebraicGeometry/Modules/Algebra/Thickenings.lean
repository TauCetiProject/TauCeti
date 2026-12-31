/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.Quasicoherent
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import Mathlib.Algebra.Polynomial.Div

/-!
# Direct images from a disjoint union of infinitesimal neighbourhoods

The map from the disjoint union of the spectra of `R/(tⁿ)` to `Spec R` misses `D(t)`.
A power of `t` vanishes on the union exactly when it belongs to every defining ideal.
For the coordinate on the affine line, the required exponents are unbounded as the
neighbourhoods grow. Thus even the direct image of the structure sheaf can fail to be
quasi-coherent without quasi-compactness (compare Stacks Project, Tag 01LC).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Polynomial

universe u v

namespace TauCeti.Examples

noncomputable section

variable {R : Type u} [CommRing R] (t : R) {ι : Type v} [Small.{u} ι] (n : ι → ℕ)

/-- The family of closed subschemes cut out by the powers `t ^ n i`, mapped to the
ambient affine scheme. -/
def powerThickenings :
    (∐ fun i ↦ Spec (.of (R ⧸ Ideal.span {t ^ n i}))) ⟶ Spec (.of R) :=
  Sigma.desc fun i ↦ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t ^ n i})))

/-- On each summand the family map is induced by the quotient homomorphism. -/
@[reassoc (attr := simp)]
theorem ι_powerThickenings (i : ι) :
    Sigma.ι _ i ≫ powerThickenings t n =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t ^ n i}))) :=
  Sigma.ι_comp_desc _ _

/-- Every member of the family is supported outside the basic open of `t`. -/
@[simp]
theorem powerThickenings_preimage_basicOpen_eq_bot :
    powerThickenings t n ⁻¹ᵁ PrimeSpectrum.basicOpen t = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨i, y, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ x
  have h : IsNilpotent (Ideal.Quotient.mk (Ideal.span {t ^ n i}) t) := by
    refine ⟨n i, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hi : (Sigma.ι _ i ≫ powerThickenings t n) ⁻¹ᵁ PrimeSpectrum.basicOpen t = ⊥ := by
    rw [ι_powerThickenings, SpecMap_preimage_basicOpen]
    exact (PrimeSpectrum.basicOpen_eq_bot_iff _).mpr h
  erw [Scheme.Hom.comp_preimage] at hi
  rw [← Scheme.Hom.mem_preimage, hi] at hx
  exact (TopologicalSpace.Opens.mem_bot.mp hx).elim

/-- A global function pulls back to zero precisely when it belongs to every defining
ideal, with no finiteness condition on the family. -/
theorem powerThickenings_appTop_eq_zero_iff (r : R) :
    (powerThickenings t n).appTop ((Scheme.ΓSpecIso (.of R)).inv r) = 0 ↔
      ∀ i, t ^ n i ∣ r := by
  have coord (i : ι) :
      (Sigma.ι (fun j ↦ Spec (.of (R ⧸ Ideal.span {t ^ n j}))) i).appTop
        ((powerThickenings t n).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = 0 ↔
        t ^ n i ∣ r := by
    have naturality {S : CommRingCat.{u}} (φ : CommRingCat.of R ⟶ S) :
        (Spec.map φ).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
          (Scheme.ΓSpecIso S).inv (φ r) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ).symm r
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ι_powerThickenings, naturality]
    rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective]
    rw [CommRingCat.ofHom_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨fun h i ↦ (coord i).mp (by rw [h, map_zero]),
    fun h ↦ Scheme.zero_of_zero_cover _ (sigmaOpenCover _) fun i ↦ (coord i).mpr (h i)⟩

/-- A finite family of power thickenings gives a finite morphism. -/
instance isFinite_powerThickenings {J : Type v} [Finite J] (n : J → ℕ) :
    IsFinite (powerThickenings t n) := by
  apply TauCeti.IsFinite.sigmaDesc
  intro i
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t ^ n i})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  infer_instance

-- Finite families, including the empty family, give quasi-coherent direct images.
example {J : Type v} [Finite J] (n : J → ℕ) :
    (powerThickenings t n).pushforwardStructureAlgebra.X.IsQuasicoherent := by
  infer_instance

/-- A power of the pulled-back section vanishes exactly when every defining power divides it. -/
theorem powerThickenings_appTop_pow_eq_zero_iff (m : ℕ) :
    (powerThickenings t n).appTop ((Scheme.ΓSpecIso (.of R)).inv t) ^ m = 0 ↔
      ∀ i, t ^ n i ∣ t ^ m := by
  rw [← map_pow, ← map_pow, powerThickenings_appTop_eq_zero_iff]

/-- Nilpotence on the union requires a single power divisible by every defining power. -/
theorem isNilpotent_powerThickenings_appTop_iff :
    IsNilpotent ((powerThickenings t n).appTop ((Scheme.ΓSpecIso (.of R)).inv t)) ↔
      ∃ m, ∀ i, t ^ n i ∣ t ^ m :=
  exists_congr (powerThickenings_appTop_pow_eq_zero_iff t n)

/-- A uniform bound on the orders gives a vanishing power on the whole union. -/
theorem powerThickenings_appTop_pow_eq_zero_of_le {N : ℕ} (h : ∀ i, n i ≤ N) :
    (powerThickenings t n).appTop ((Scheme.ΓSpecIso (.of R)).inv t) ^ N = 0 :=
  (powerThickenings_appTop_pow_eq_zero_iff t n N).mpr fun i ↦ pow_dvd_pow t (h i)

/-- The first `N` neighbourhoods are annihilated by `t ^ N`, also for `N = 0`. -/
theorem powerThickenings_appTop_pow_eq_zero (N : ℕ) :
    (powerThickenings t (fun i : Fin N ↦ i.val + 1)).appTop
      ((Scheme.ΓSpecIso (.of R)).inv t) ^ N = 0 := by
  exact powerThickenings_appTop_pow_eq_zero_of_le t _ fun i ↦ i.isLt

/-- The coordinate is nilpotent on the union exactly when the orders are bounded. -/
theorem isNilpotent_powerThickenings_appTop_X_iff (k : Type u) [CommRing k]
    [Nontrivial k] {J : Type v} [Small.{u} J] (d : J → ℕ) :
    IsNilpotent ((powerThickenings (X : k[X]) d).appTop ((Scheme.ΓSpecIso (.of k[X])).inv X)) ↔
      ∃ m, ∀ j, d j ≤ m := by
  rw [isNilpotent_powerThickenings_appTop_iff]
  refine exists_congr fun m ↦ ?_
  refine forall_congr' fun j ↦ ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, pow_dvd_pow X⟩
  simpa using X_pow_dvd_iff.mp h m hlt

/-- For neighbourhoods of the origin in the affine line, localization of the global
section ring at the coordinate is zero exactly when the orders are uniformly bounded.
This includes the empty family. -/
theorem subsingleton_localization_powerThickenings_X_iff (k : Type u) [CommRing k]
    [Nontrivial k] {J : Type v} [Small.{u} J] (d : J → ℕ) :
    Subsingleton (Localization.Away
      ((powerThickenings (X : k[X]) d).appTop ((Scheme.ΓSpecIso (.of k[X])).inv X))) ↔
        ∃ m, ∀ j, d j ≤ m := by
  let x := (powerThickenings (X : k[X]) d).appTop ((Scheme.ΓSpecIso (.of k[X])).inv X)
  rw [IsLocalization.subsingleton_iff (M := .powers x), ← isNilpotent_iff_zero_mem_powers]
  exact isNilpotent_powerThickenings_appTop_X_iff k d

/-- Unbounded orders obstruct quasi-coherence of the direct image of the structure sheaf. -/
theorem not_isQuasicoherent_pushforwardStructureAlgebra_powerThickenings_X_of_unbounded
    (k : Type u) [CommRing k] [Nontrivial k] {J : Type v} [Small.{u} J] (d : J → ℕ)
    (hd : ¬ ∃ m, ∀ j, d j ≤ m) :
    ¬ (powerThickenings (X : k[X]) d).pushforwardStructureAlgebra.X.IsQuasicoherent := by
  intro h
  have hnil := (Scheme.Hom.isNilpotent_app_iff_preimage_basicOpen_eq_bot
    (powerThickenings (X : k[X]) d)
    (isAffineOpen_top _).isCompact ((Scheme.ΓSpecIso (.of k[X])).inv X)).mpr
      (by rw [basicOpen_eq_of_affine, powerThickenings_preimage_basicOpen_eq_bot])
  exact hd ((isNilpotent_powerThickenings_appTop_X_iff k d).mp hnil)

/-- Over any nonzero coefficient ring the disjoint union of all positive order
neighbourhoods of the origin in the affine line has non-quasi-coherent direct image. -/
theorem not_isQuasicoherent_pushforwardStructureAlgebra_powerThickenings_X
    (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ (powerThickenings (X : k[X]) Nat.succ).pushforwardStructureAlgebra.X.IsQuasicoherent := by
  apply not_isQuasicoherent_pushforwardStructureAlgebra_powerThickenings_X_of_unbounded
  rintro ⟨m, hm⟩
  exact Nat.not_succ_le_self m (hm m)

end

end TauCeti.Examples
