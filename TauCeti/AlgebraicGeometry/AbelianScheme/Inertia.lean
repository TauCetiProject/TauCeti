/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.AlgebraicGeometry.AbelianScheme.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# Inertia fixes the division points of an abelian scheme

Let `A` be an abelian scheme over a ring `R`, let `O` be a valuation ring over `R` with fraction
field `M`, and let `σ` be an automorphism of `M` over `R` that preserves `O` and acts trivially on
its residue field. Let `n` be an integer that is a unit in `R`. If `x` is an `M`-valued point of
`A` and `σ x / x` is killed by `n`, then `σ x = x`. In particular `σ` fixes the points killed by
`n`, and it fixes every `x` for which it fixes `x ^ n`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.specOverMap_comp_eq_self_of_zpow_eq_one`: the
  statement above, for an endomorphism `σ` of `M`.

## Implementation notes

By the valuative criterion `x` extends to a point `X` of `A` over `O`. The quotient `Y = σ X / X`
is killed by `n`, since it is so over `M`, and it is trivial over the residue field of `O`, where
`σ` acts trivially. Multiplication by `n` is étale on `A` and `Spec O` is connected, so `Y` is
trivial (`TauCeti.AlgebraicGeometry.AbelianScheme.eq_of_zpow_eq_one_of_comp_eq`).

## References

* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968),
  492–517, §1.
* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

/-- **Inertia fixes division points of invertible order.** Let `A` be an abelian scheme over `R`,
`n` an integer that is a unit in `R`, and `O` a valuation ring over `R` with fraction field `M`.
Let `σ` be an endomorphism of `M` over `R` that restricts to an endomorphism `σO` of `O` acting
trivially on the residue field of `O`. An `M`-valued point `x` of `A` for which `σ x / x` is killed
by `n` is fixed by `σ`. -/
theorem specOverMap_comp_eq_self_of_zpow_eq_one {R : Type u} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {n : ℤ} (hn : IsUnit (n : R))
    {O M : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [Field M] [Algebra O M]
    [IsFractionRing O M] [Algebra R O] [Algebra R M] [IsScalarTower R O M]
    (σ : M →ₐ[R] M) (σO : O →ₐ[R] O)
    (hσ : ∀ y, σ (algebraMap O M y) = algebraMap O M (σO y))
    (hres : ∀ y, σO y - y ∈ IsLocalRing.maximalIdeal O)
    {x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R M))) ⟶ A.toOver}
    (hx : ((specOverMap σ ≫ x) / x) ^ n = 1) :
    specOverMap σ ≫ x = x := by
  -- `j : Spec M ⟶ Spec O` over `Spec R`; by the valuative criterion, restriction along `j` is
  -- bijective on points of `A`, so `x` extends to a point `X` over `O`
  let j := specOverMap (IsScalarTower.toAlgHom R O M)
  obtain ⟨hinj, hsurj⟩ := A.toOver.specOverMap_comp_bijective (O := O) (M := M)
  obtain ⟨X, hX⟩ : ∃ X, j ≫ X = x := hsurj x
  -- `σ` and `σO` are compatible with `j`
  have hσj : specOverMap σ ≫ j = j ≫ specOverMap σO := by
    rw [← specOverMap_comp, ← specOverMap_comp]
    refine congrArg specOverMap (AlgHom.ext fun y ↦ ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      IsScalarTower.toAlgHom_apply, hσ]
  obtain ⟨Y, hYX⟩ : ∃ Y, Y = (specOverMap σO ≫ X) / X := ⟨_, rfl⟩
  have hjY : j ≫ Y = (specOverMap σ ≫ x) / x := by
    rw [hYX, GrpObj.comp_div, ← Category.assoc, ← hσj, Category.assoc, hX]
  -- `Y` is killed by `n`
  have hYn : Y ^ n = 1 := hinj <| by
    change j ≫ Y ^ n = j ≫ 1 -- beta reduction
    rw [GrpObj.comp_zpow, hjY, hx, MonObj.comp_one]
  -- `Y` is trivial over the residue field of `O`
  let q := specOverMap (IsScalarTower.toAlgHom R O (IsLocalRing.ResidueField O))
  have hq : q ≫ specOverMap σO = q := by
    rw [← specOverMap_comp]
    refine congrArg specOverMap (AlgHom.ext fun y ↦ ?_)
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply,
      ← sub_eq_zero, ← map_sub, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff]
    exact hres y
  have hqY : q ≫ Y = 1 := by
    rw [hYX, GrpObj.comp_div, ← Category.assoc, hq, div_self']
  -- so `Y` is trivial, since `[n]` is étale and `Spec O` is connected
  have hn' : IsUnit (n : Γ(Spec (.of R), ⊤)) :=
    (CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) n).2 hn
  -- the underlying spaces are prime spectra, by definition
  have : PreconnectedSpace (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O)))).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum O))
  have : Nonempty (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap R (IsLocalRing.ResidueField O))))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (IsLocalRing.ResidueField O)))
  have hY : Y = 1 := A.eq_of_zpow_eq_one_of_comp_eq hn' hYn (one_zpow n) q <| by
    rw [hqY, MonObj.comp_one]
  have hσX : specOverMap σO ≫ X = X := div_eq_one.1 (hYX.symm.trans hY)
  rw [← hX, ← Category.assoc, hσj, Category.assoc, hσX]

end TauCeti.AlgebraicGeometry.AbelianScheme
