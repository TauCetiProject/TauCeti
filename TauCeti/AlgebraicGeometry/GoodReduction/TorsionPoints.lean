/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
import TauCeti.AlgebraicGeometry.AbelianScheme.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.GoodReduction.Points
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Basic
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# Torsion points of abelian varieties with good reduction

Let `A` be an abelian variety with good reduction over a ring `R`, let `O` be a valuation ring over
`R` with finite residue field and fraction field `M`, and let `n` be an integer that is invertible
in `R`. Then only finitely many `M`-valued points of `A` are killed by a power of `n`. Indeed every
`M`-valued point extends to an `O`-valued point of a good model; on points killed by a power of `n`,
restriction to the residue field is injective; and an abelian scheme has only finitely many points
with values in a finite field.

## Main results

* `AbelianVariety.HasGoodModel.finite_setOf_pow_zsmul_eq_zero`: the finiteness statement.

## References

* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968),
  492–517, §1.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A : AbelianVariety K} {R : Type u} [CommRing R] [Algebra R K]

/-- **Finiteness of torsion prime to the residue characteristic at good reduction.** Let `A` be an
abelian variety over `K` with good reduction over `R`, and `n` an integer that is a unit in `R`. Let
`M` be an extension of `K` that is the fraction field of a valuation ring `O` over `R` with finite
residue field. Only finitely many points of `A` over `M` are killed by a power of `n`. -/
theorem HasGoodModel.finite_setOf_pow_zsmul_eq_zero (h : A.HasGoodModel R) {n : ℤ}
    (hn : IsUnit (n : R)) (O : Type u) {M : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field M] [Algebra O M] [IsFractionRing O M] [Algebra R O]
    [Algebra R M] [IsScalarTower R O M] [Algebra K M] [IsScalarTower R K M] :
    {P : A.Points M | ∃ j : ℕ, n ^ j • P = 0}.Finite := by
  obtain ⟨𝒜, Φ, -⟩ := h.exists_mulEquiv_points
  -- restriction along `j : Spec M ⟶ Spec O` is bijective on points of `𝒜`
  let j := specOverMap (IsScalarTower.toAlgHom R O M)
  obtain ⟨hinj, hsurj⟩ := 𝒜.toOver.specOverMap_comp_bijective (O := O) (M := M)
  choose X hX using fun P : A.Points M ↦ hsurj (Φ M P.toMul)
  -- `q` is the inclusion of the closed point of `Spec O`
  let q := specOverMap (IsScalarTower.toAlgHom R O (IsLocalRing.ResidueField O))
  have := Scheme.Hom.finite_over_hom
    (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField O)))) 𝒜.toOver
  refine Set.Finite.of_finite_image (f := fun P ↦ q ≫ X P) (Set.toFinite _) ?_
  rintro P ⟨i, hi⟩ Q ⟨k, hk⟩ hPQ
  have hpow {P : A.Points M} (hP : n ^ (i + k) • P = 0) : X P ^ n ^ (i + k) = 1 := hinj <| by
    change j ≫ X P ^ n ^ (i + k) = j ≫ 1 -- beta reduction
    have h1 := congrArg Additive.toMul hP
    rw [toMul_zsmul, toMul_zero] at h1
    rw [GrpObj.comp_zpow, MonObj.comp_one]
    exact (congrArg (· ^ n ^ (i + k)) (hX P)).trans (by rw [← map_zpow, h1, map_one])
  have hn' : IsUnit ((n ^ (i + k) : ℤ) : Γ(Spec (.of R), ⊤)) := by
    refine (CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) _).2 ?_
    rw [Int.cast_pow]
    exact hn.pow _
  -- the underlying spaces are prime spectra, by definition
  have : PreconnectedSpace (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O)))).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum O))
  have : Nonempty (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap R (IsLocalRing.ResidueField O))))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (IsLocalRing.ResidueField O)))
  have hXPQ : X P = X Q := 𝒜.eq_of_zpow_eq_one_of_comp_eq hn'
    (hpow (by rw [pow_add, mul_comm, mul_smul, hi, smul_zero]))
    (hpow (by rw [pow_add, mul_smul, hk, smul_zero])) q hPQ
  exact Additive.toMul.injective <| (Φ M).injective <|
    (hX P).symm.trans ((congrArg (j ≫ ·) hXPQ).trans (hX Q))

end TauCeti.AlgebraicGeometry.AbelianVariety
