/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Pi.Basic
public import TauCeti.Algebra.Lie.Current.ContinuousCohomology
public import TauCeti.Algebra.Lie.Cohomology.Continuous.Pi
public import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Killing.Basic

/-!
# Independent residue classes for currents in a finite product

Let `L i` be finite-dimensional simple Lie algebras over an algebraically closed field
of characteristic zero. Every class in continuous second cohomology of currents
in their product, with discrete trivial coefficients in any vector space `Z`, is uniquely
a sum of residue classes, with one coefficient in `Z` per factor. In particular, the
dimension for scalar coefficients is the number of factors, even for repeated factors.

`piResidueClassEquiv` allows any choice of nonzero spanning invariant symmetric form
on each Killing Lie algebra. As in `residueClassEquiv`, the convention is
`Res(f dg) Φ(x,y)`, so an affine level form `κ` corresponds to `Φ = -κ`.

The decomposition uses the product formula for continuous second cohomology of perfect
Lie algebras. Thus the only classification input is the single-factor equivalence.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3.5, for the continuous
  cohomology classification of formal currents in a simple Lie algebra.
-/

public section

noncomputable section

namespace TauCeti.CurrentAlgebra

open TauCeti.LieModule.Cohomology _root_.LieModule.Cohomology

variable {ι : Type*}

section Projection

variable [Finite ι] {R : Type*} [CommRing R] {L : ι → Type*} [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra R (L i)] {Z : Type*} [AddCommGroup Z] [Module R Z]

/-- Transporting a class inflated from one factor to currents in the product gives the
residue class of the form pulled back along that factor's projection. -/
theorem continuousSecondCohomologyMap_piEquiv_inflate_residueClassMap (i : ι)
    {Φ : LinearMap.BilinForm R (L i)} (hΦ : Φ.lieInvariant (L i)) (hs : Φ.IsSymm) (z : Z) :
    continuousSecondCohomologyMap
      ((TrivialLieModule.equiv R (∀ i, currentAlgebra R (L i)) Z).trans
        (TrivialLieModule.equiv R (currentAlgebra R (∀ i, L i)) Z).symm).toLinearMap
      (piEquiv R L).toLieHom (continuous_piEquiv R L)
      (continuousSecondCohomologyPiInflate R (fun j ↦ currentAlgebra R (L j)) Z i
        (residueClassMap R (L i) Φ hΦ hs z)) =
      residueClassMap R (∀ j, L j) _ (hΦ.compl₁₂ (LieHom.proj i))
        (hs.compl₁₂ (LieHom.proj (R := R) (L := L) i).toLinearMap) z := by
  rw [residueClassMap_apply, continuousSecondCohomologyPiInflate_mk,
    continuousSecondCohomologyMap_mk, residueClassMap_apply]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  ext f x g y
  simp

variable [DecidableEq ι] in
/-- Restricting a transported residue class to a factor pulls the form back along the
inclusion of that factor. -/
theorem continuousSecondCohomologyPiRestrict_map_piEquiv_symm_residueClassMap (i : ι)
    {Ψ : LinearMap.BilinForm R (∀ i, L i)} (hΨ : Ψ.lieInvariant (∀ i, L i))
    (hs : Ψ.IsSymm) (z : Z) :
    continuousSecondCohomologyPiRestrict R (fun j ↦ currentAlgebra R (L j)) Z i
      (continuousSecondCohomologyMap
        ((TrivialLieModule.equiv R (currentAlgebra R (∀ i, L i)) Z).trans
          (TrivialLieModule.equiv R (∀ i, currentAlgebra R (L i)) Z).symm).toLinearMap
        (piEquiv R L).symm.toLieHom (continuous_piEquiv_symm R L)
        (residueClassMap R (∀ j, L j) Ψ hΨ hs z)) =
      residueClassMap R (L i) _ (hΨ.compl₁₂ (LieHom.single R L i))
        (hs.compl₁₂ (LieHom.single R L i).toLinearMap) z := by
  rw [residueClassMap_apply, continuousSecondCohomologyMap_mk,
    continuousSecondCohomologyPiRestrict_mk, residueClassMap_apply]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  ext f x g y
  simp

end Projection

section Classification

variable [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [CharZero K] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)] [∀ i, _root_.LieAlgebra.IsKilling K (L i)]
  {Z : Type*} [AddCommGroup Z] [Module K Z]

variable {Φ : ∀ i, LinearMap.BilinForm K (L i)}
  (hΦ : ∀ i, (Φ i).lieInvariant (L i)) (hs : ∀ i, (Φ i).IsSymm)
  (hspan : ∀ i, ∀ Ψ : LinearMap.BilinForm K (L i), Ψ.lieInvariant (L i) →
    ∃ t : K, Ψ = t • Φ i) (hne : ∀ i, Φ i ≠ 0)

variable (Z) in
/-- The continuous second cohomology of currents in a product has one independent residue
parameter in `Z` per factor when each factor has a nondegenerate Killing form and a single
nonzero form spanning its invariant bilinear forms. -/
def piResidueClassEquiv :
    (ι → Z) ≃ₗ[K] continuousSecondCohomology K (currentAlgebra K (∀ i, L i))
      (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z) :=
  (LinearEquiv.piCongrRight fun i ↦ residueClassEquiv Z (hΦ i) (hs i) (hspan i) (hne i)).trans
    ((continuousSecondCohomologyPiEquiv Z (fun i ↦ derivedSeries_one_eq_top K (L i)
      (derivedSeries_one_eq_top_of_isKilling K (L i)))).symm.trans
      (continuousSecondCohomologyEquiv
        ((TrivialLieModule.equiv K (∀ i, currentAlgebra K (L i)) Z).trans
          (TrivialLieModule.equiv K (currentAlgebra K (∀ i, L i)) Z).symm)
        (piEquiv K L) (continuous_piEquiv K L) (continuous_piEquiv_symm K L)))

/-- The class with parameters `z` is the sum of the projected residue classes. -/
@[simp]
theorem piResidueClassEquiv_apply (z : ι → Z) :
    piResidueClassEquiv Z hΦ hs hspan hne z =
      ∑ i, residueClassMap K (∀ j, L j) _ ((hΦ i).compl₁₂ (LieHom.proj i))
        ((hs i).compl₁₂ (LieHom.proj (R := K) (L := L) i).toLinearMap) (z i) := by
  simp only [piResidueClassEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    continuousSecondCohomologyPiEquiv_symm_apply, continuousSecondCohomologyEquiv_apply,
    map_sum, residueClassEquiv_apply, continuousSecondCohomologyMap_piEquiv_inflate_residueClassMap]

/-- The inverse reads off the residue parameter of the restriction to the given factor. -/
@[simp]
theorem piResidueClassEquiv_symm_apply
    (a : continuousSecondCohomology K (currentAlgebra K (∀ i, L i))
      (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z)) (i : ι) :
    (piResidueClassEquiv Z hΦ hs hspan hne).symm a i =
      (residueClassEquiv Z (hΦ i) (hs i) (hspan i) (hne i)).symm
        (continuousSecondCohomologyPiRestrict K (fun j ↦ currentAlgebra K (L j)) Z i
          (continuousSecondCohomologyMap
            ((TrivialLieModule.equiv K (currentAlgebra K (∀ i, L i)) Z).trans
              (TrivialLieModule.equiv K (∀ i, currentAlgebra K (L i)) Z).symm).toLinearMap
            (piEquiv K L).symm.toLieHom (continuous_piEquiv_symm K L) a)) := by
  simp [piResidueClassEquiv]

/-- The residue parameters of a given representative are characterized by a continuous
coboundary, with the sign convention of the Chevalley–Eilenberg differential. -/
theorem piResidueClassEquiv_eq_mk_iff (z : ι → Z)
    (c : continuousTwoCocycle K (currentAlgebra K (∀ i, L i))
      (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z)) :
    piResidueClassEquiv Z hΦ hs hspan hne z = continuousSecondCohomologyMk _ _ _ c ↔
      ∃ f ∈ continuousOneCochain K (currentAlgebra K (∀ i, L i))
        (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z),
      c.val = (∑ i, twoCochainOfBilinearSMulRight K (∀ j, L j) _
        ((hs i).compl₁₂ (LieHom.proj (R := K) (L := L) i).toLinearMap) (z i)) +
          d₁₂ K _ _ f := by
  rw [eq_comm, piResidueClassEquiv_apply]
  simp only [residueClassMap_apply, ← map_sum, continuousSecondCohomologyMk_eq_iff,
    AddSubgroupClass.coe_sub, Submodule.coe_sum]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ eq_comm.trans sub_eq_iff_eq_add'

variable [IsAlgClosed K] [∀ i, _root_.LieModule.IsIrreducible K (L i) (L i)]

omit [DecidableEq ι] in
include hne in
/-- For simple Killing factors over an algebraically closed field, every continuous cocycle
is a sum of projected residue cocycles up to the differential of a continuous one-cochain.
For any fixed nonzero invariant forms, the family of coefficients is unique. -/
theorem existsUnique_eq_sum_twoCochainOfBilinearSMulRight_add_d₁₂
    {c : twoCochain K (currentAlgebra K (∀ i, L i))
      (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z)}
    (hc : c ∈ continuousTwoCocycle K (currentAlgebra K (∀ i, L i))
      (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z)) :
    ∃! z : ι → Z, ∃ f ∈ continuousOneCochain K (currentAlgebra K (∀ i, L i))
        (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z),
      c = (∑ i, twoCochainOfBilinearSMulRight K (∀ j, L j) _
        ((TauCeti.LieAlgebra.isSymm_of_lieInvariant (hΦ i)).compl₁₂
          (LieHom.proj (R := K) (L := L) i).toLinearMap) (z i)) + d₁₂ K _ _ f := by
  classical
  have (i : ι) := TauCeti.finite_of_isKilling (R := K) (L := L i)
  have he := (piResidueClassEquiv Z hΦ
    (fun i ↦ TauCeti.LieAlgebra.isSymm_of_lieInvariant (hΦ i))
    (fun i _ h ↦ TauCeti.LieModule.exists_eq_smul_of_lieInvariant h (hΦ i) (hne i))
    hne).bijective.existsUnique (continuousSecondCohomologyMk K (currentAlgebra K (∀ i, L i))
      (TrivialLieModule K (currentAlgebra K (∀ i, L i)) Z) ⟨c, hc⟩)
  exact (existsUnique_congr fun z ↦ piResidueClassEquiv_eq_mk_iff _ _ _ _ z _).mp he

omit [DecidableEq ι] in
variable (K L) in
/-- Over an algebraically closed field of characteristic zero a finite product of simple
Killing Lie algebras contributes one dimension per factor to the continuous second
cohomology of its currents with scalar coefficients. -/
theorem finrank_continuousSecondCohomology_pi_eq_card :
    Module.finrank K (continuousSecondCohomology K (currentAlgebra K (∀ i, L i))
      (TrivialLieModule K (currentAlgebra K (∀ i, L i)) K)) =
      Fintype.card ι := by
  classical
  have (i : ι) := _root_.LieModule.nontrivial_of_isIrreducible K (L i) (L i)
  have (i : ι) := TauCeti.finite_of_isKilling (R := K) (L := L i)
  exact (piResidueClassEquiv K (L := L) (Φ := fun i ↦ killingForm K (L i))
    (fun i ↦ _root_.LieModule.traceForm_lieInvariant K (L i) (L i))
    (fun i ↦ LinearMap.BilinForm.isSymm_iff.mpr (_root_.LieModule.traceForm_isSymm K (L i) (L i)))
    (fun _ _ h ↦ TauCeti.LieAlgebra.exists_eq_smul_killingForm h)
    (fun i ↦ (_root_.LieAlgebra.IsKilling.killingForm_nondegenerate K (L i)).ne_zero))
    |>.finrank_eq.symm.trans (Module.finrank_pi K)

end Classification

end TauCeti.CurrentAlgebra
