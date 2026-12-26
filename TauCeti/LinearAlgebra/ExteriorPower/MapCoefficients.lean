/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Additive coefficient maps on exterior powers

Given two bases indexed by the same ordered type, an additive map on coefficients
acts on each exterior power. Compatibility with multiplication by a given pair of
scalars suffices for compatibility with their actions.
-/

public section

noncomputable section

namespace TauCeti.exteriorPower

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
  [AddCommGroup N] [Module R M] [Module S N] [LinearOrder ι]
  (b : Module.Basis ι R M) (c : Module.Basis ι S N) (f : R →+ S)

/-- Apply an additive map to every coefficient in the two exterior bases. -/
def mapCoefficients (n : ℕ) : ⋀[R]^n M →+ ⋀[S]^n N :=
  (c.exteriorPower n).repr.symm.toLinearMap.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom f).comp (b.exteriorPower n).repr.toLinearMap.toAddMonoidHom)

theorem repr_mapCoefficients (n : ℕ) (x : ⋀[R]^n M) :
    (c.exteriorPower n).repr (mapCoefficients b c f n x) =
      Finsupp.mapRange f f.map_zero ((b.exteriorPower n).repr x) :=
  (c.exteriorPower n).repr.apply_symm_apply _

theorem mapCoefficients_smul_basis {n : ℕ} (s : Set.powersetCard ι n) (r : R) :
    mapCoefficients b c f n (r • b.exteriorPower n s) = f r • c.exteriorPower n s := by
  apply (c.exteriorPower n).repr.injective
  rw [repr_mapCoefficients, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
    Finsupp.mapRange_single]

/-- In degree zero this is the original map on coefficients. -/
@[simp] theorem zeroEquiv_mapCoefficients (x : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv S N (mapCoefficients b c f 0 x) =
      f (exteriorPower.zeroEquiv R M x) := by
  rw [← (b.exteriorPower 0).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mapCoefficients_smul_basis, map_smul, map_smul, exteriorPower.basis_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.zeroEquiv_ιMulti, exteriorPower.zeroEquiv_ιMulti]
  simp

theorem mapCoefficients_smul {r : R} {s : S} (h : ∀ a, f (r * a) = s * f a)
    (n : ℕ) (x : ⋀[R]^n M) :
    mapCoefficients b c f n (r • x) = s • mapCoefficients b c f n x := by
  apply (c.exteriorPower n).repr.injective
  rw [repr_mapCoefficients, map_smul, map_smul, repr_mapCoefficients]
  ext i
  exact h _

theorem mapCoefficients_mapCoefficients_eq_smul (g : S →+ R) {r : R} (h : ∀ a, g (f a) = r * a)
    (n : ℕ) (x : ⋀[R]^n M) :
    mapCoefficients c b g n (mapCoefficients b c f n x) = r • x := by
  apply (b.exteriorPower n).repr.injective
  rw [repr_mapCoefficients, repr_mapCoefficients, map_smul]
  ext i
  exact h _

end TauCeti.exteriorPower
