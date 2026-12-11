/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.SemifieldLaurent.Specialization
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Tropical
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of cluster algebras along coefficient realizations

When a commutative ring `C` carries a `ℤ[P]`-algebra structure extending a realization
`φ : P →* Cˣ`, this module extends `Seed.clusterAlgebraHomOfRealization` to a `C`-algebra
homomorphism `Seed.baseChangeClusterAlgebraOfRealization` from `C ⊗[ℤ[P]] sP.clusterAlgebra S`
to `sC.clusterAlgebra S`, proves surjectivity when `sP` is generating, proves compatibility with
`Seed.clusterLaurentExpansion`, and records concrete examples.
-/

public section

namespace TauCeti.Seed

open CoefficientSemifield ExchangeMatrix

section BaseChange

open scoped TensorProduct

variable {P I K F C E : Type*} [CoefficientSemifield P]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing C] [Algebra (MonoidAlgebra ℤ P) C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)
  (hφ : ∀ p, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))

include hφ in
/-- When `C` carries a `ℤ[P]`-algebra structure extending `φ`, the specialization ring
homomorphism `clusterAlgebraHomOfRealization` extends to a `C`-algebra homomorphism from the base
change `C ⊗[ℤ[P]] sP.clusterAlgebra S` to `sC.clusterAlgebra S`. -/
noncomputable def baseChangeClusterAlgebraOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    (C ⊗[MonoidAlgebra ℤ P] sP.clusterAlgebra S) →ₐ[C] sC.clusterAlgebra S := by
  letI : Algebra (MonoidAlgebra ℤ P) (sC.clusterAlgebra S) :=
    Algebra.compHom (sC.clusterAlgebra S) (algebraMap (MonoidAlgebra ℤ P) C)
  haveI : IsScalarTower (MonoidAlgebra ℤ P) C (sC.clusterAlgebra S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hψ : algebraMap (MonoidAlgebra ℤ P) C =
      (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom :=
    MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _)
      (MonoidHom.ext fun p ↦ by simpa [MonoidAlgebra.lift_of] using hφ p)
  let g : sP.clusterAlgebra S →ₐ[MonoidAlgebra ℤ P] sC.clusterAlgebra S :=
    { clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP with
      commutes' := fun r ↦ by
        change clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP
            (algebraMap (MonoidAlgebra ℤ P) _ r) =
          algebraMap C (sC.clusterAlgebra S) (algebraMap (MonoidAlgebra ℤ P) C r)
        rw [clusterAlgebraHomOfRealization_algebraMap, hψ]
        rfl }
  exact Algebra.TensorProduct.lift (Algebra.ofId C (sC.clusterAlgebra S)) g
    (fun _ _ ↦ mul_comm _ _)

/-- Evaluating `baseChangeClusterAlgebraOfRealization` on a pure tensor. -/
@[simp]
theorem baseChangeClusterAlgebraOfRealization_tmul
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (c : C) (x : sP.clusterAlgebra S) :
    baseChangeClusterAlgebraOfRealization φ hφ sP sC hstateP hsC haC hstateC S hleP
        (c ⊗ₜ[MonoidAlgebra ℤ P] x) =
      c • clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP x := by
  rw [Algebra.smul_def]
  rfl

/-- On pure tensors `1 ⊗ₜ x`, `baseChangeClusterAlgebraOfRealization` sends each coordinate over
`ℤ[P]` to the corresponding specialized coordinate in `E`. -/
theorem val_baseChangeClusterAlgebraOfRealization_one_tmul_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tC : Seed _ row 1 E}
    (hwP : sP.IsMutationWord w tP) (hwC : sC.IsMutationWord w tC) (j : I) :
    ((baseChangeClusterAlgebraOfRealization φ hφ sP sC hstateP hsC haC hstateC S hleP
        (1 ⊗ₜ[MonoidAlgebra ℤ P] ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩) : sC.clusterAlgebra S) : E) =
      (tC.chart.monomial (Finsupp.single j 1) : E) := by
  rw [baseChangeClusterAlgebraOfRealization_tmul, one_smul]
  exact val_clusterAlgebraHomOfRealization_coordinate φ sP sC hstateP hsC haC hstateC S hleP
    hwP hwC j

end BaseChange

section BaseChangeSurjective

open scoped TensorProduct

/-- When the universal `ℤ[P]`-seed `sP` is generating over a commutative ring `F`, the base-change
homomorphism `baseChangeClusterAlgebraOfRealization` is surjective. -/
theorem baseChangeClusterAlgebraOfRealization_surjective
    {P I K F C E : Type*} [CoefficientSemifield P]
    [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]
    [CommRing C] [Algebra (MonoidAlgebra ℤ P) C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)
    (hφ : ∀ p, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hsP : sP.IsGenerating)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    Function.Surjective
      (baseChangeClusterAlgebraOfRealization φ hφ sP sC hstateP hsC haC hstateC S hleP) := by
  let bc := baseChangeClusterAlgebraOfRealization φ hφ sP sC hstateP hsC haC hstateC S hleP
  let T : Subalgebra C E := bc.range.map (sC.clusterAlgebra S).val
  have hle : sC.clusterAlgebra S ≤ T := by
    rw [sC.clusterAlgebra_le_iff S T]
    refine ⟨fun tC htC k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨w, hwC⟩ := reachable_iff_exists_isMutationWord.mp htC
      let htot := isTotal_isGenerating_ofCoefficientSemifield (P := P) (row := row) (F := F)
      let tP := htot.mutationWord ⟨sP, hsP⟩ w
      have hwP : sP.IsMutationWord w tP.val := htot.isMutationWord_mutationWord ⟨sP, hsP⟩ w
      let g : sP.clusterAlgebra S := ⟨tP.val.chart.monomial (Finsupp.single (row k) 1),
        mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩
      exact ⟨bc (1 ⊗ₜ g), ⟨1 ⊗ₜ g, rfl⟩,
        val_baseChangeClusterAlgebraOfRealization_one_tmul_coordinate φ hφ sP sC hstateP hsC
          haC hstateC S hleP hwP hwC (row k)⟩
    · let g : sP.clusterAlgebra S := ⟨sP.chart.monomial (Finsupp.single j.val 1),
        sP.frozen_coordinate_mem_clusterAlgebra S j⟩
      exact ⟨bc (1 ⊗ₜ g), ⟨1 ⊗ₜ g, rfl⟩,
        val_baseChangeClusterAlgebraOfRealization_one_tmul_coordinate φ hφ sP sC hstateP hsC
          haC hstateC S hleP (IsMutationWord.nil sP) (IsMutationWord.nil sC) j.val⟩
    · let g : sP.clusterAlgebra S := ⟨((sP.chart.monomial (Finsupp.single j.val 1))⁻¹ : Fˣ),
        sP.inv_frozen_mem_clusterAlgebra S hj⟩
      refine ⟨bc (1 ⊗ₜ g), ⟨1 ⊗ₜ g, rfl⟩, ?_⟩
      rw [baseChangeClusterAlgebraOfRealization_tmul, one_smul]
      change ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP g :
          sC.clusterAlgebra S) : E) = _
      have hinv : sP.clusterLaurentExpansion S hleP g =
          AddMonoidAlgebra.single (-Finsupp.single j.val (1 : ℤ)) (1 : MonoidAlgebra ℤ P) := by
        apply sP.laurentChart_injective
        rw [laurentChart_clusterLaurentExpansion, laurentChart_single, one_smul,
          ← sP.chart.monomial_inv sP.isAlt]
      rw [val_clusterAlgebraHomOfRealization, hinv, AddMonoidAlgebra.mapRingHom_single, map_one,
        laurentChart_single, one_smul, ← sC.chart.monomial_inv sC.isAlt]
  intro y
  obtain ⟨z, ⟨a, rfl⟩, hz⟩ := hle y.property
  exact ⟨a, Subtype.ext hz⟩

end BaseChangeSurjective

section BaseChangeCont

open scoped TensorProduct

variable {P I K F C E : Type*} [CoefficientSemifield P]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing C] [Algebra (MonoidAlgebra ℤ P) C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)
  (hφ : ∀ p, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))

/-- `baseChangeClusterAlgebraOfRealization` intertwines `clusterLaurentExpansion` with
`C`-linear extension of `AddMonoidAlgebra.mapRingHom`. -/
theorem clusterLaurentExpansion_baseChangeClusterAlgebraOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleC : sC.clusterAlgebra S ≤ sC.chartAlgebra Set.univ)
    (c : C) (x : sP.clusterAlgebra S) :
    sC.clusterLaurentExpansion S hleC
        (baseChangeClusterAlgebraOfRealization φ hφ sP sC hstateP hsC haC hstateC S hleP
          (c ⊗ₜ[MonoidAlgebra ℤ P] x)) =
      c • AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP x) := by
  rw [baseChangeClusterAlgebraOfRealization_tmul, map_smul,
    clusterLaurentExpansion_clusterAlgebraHomOfRealization]

end BaseChangeCont

section Examples

open CoefficientSemifield

/-- Rank-one zero exchange matrix: mutating once at `()` yields
`X(())⁻¹ + y(()) • X(())⁻¹`. -/
example (P : Type*) [CoefficientSemifield P] (y : Unit → P) :
    let B : ExchangeMatrix (Function.Embedding.refl Unit) :=
      ⟨0, fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ by simp⟩⟩
    B.normalizedLaurent y [()] () =
      MonoidAlgebra.of ℤ P (y () + 1)⁻¹ •
        (MonoidAlgebra.of ℤ P (y ()) •
            AddMonoidAlgebra.single (-Finsupp.single () (1 : ℤ)) (1 : MonoidAlgebra ℤ P) +
          AddMonoidAlgebra.single (-Finsupp.single () (1 : ℤ)) (1 : MonoidAlgebra ℤ P)) := by
  intro B
  have : IsEmpty {x : Unit // x ≠ ()} := ⟨fun ⟨(), h⟩ ↦ h rfl⟩
  have hex := B.normalizedLaurent_append_singleton_mul y [] ()
  simp only [List.nil_append, YSeed.mutationWord_nil, ExchangeMatrix.mutationWord_nil,
    normalizedLaurent_nil] at hex
  have huniv : (Finset.univ : Finset {x : Unit // x ≠ ()}) = ∅ := Finset.univ_eq_empty
  simp only [huniv, Finset.prod_empty] at hex
  have hmul : B.normalizedLaurent y [()] () =
      (B.normalizedLaurent y [()] () * LaurentRing.X ()) *
        AddMonoidAlgebra.single (-Finsupp.single () (1 : ℤ)) (1 : MonoidAlgebra ℤ P) := by
    rw [mul_assoc, LaurentRing.X_def, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
      one_mul, ← AddMonoidAlgebra.one_def, mul_one]
  rw [hmul, hex]
  simp only [Algebra.smul_def, add_mul, mul_add, mul_one]
  simp [AddMonoidAlgebra.single_mul_single]

/-- A specialization of the universal `ℤ[Trop Unit]` seed sending the tropical generator to `-1`
over `ℚ` makes `y () + 1` vanish in `ℚ`, yielding an inadmissible seed for the zero rank-one
exchange matrix. -/
example :
    let B : ExchangeMatrix (Function.Embedding.refl Unit) :=
      ⟨0, fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ by simp⟩⟩
    let φ : Trop Unit →* ℚˣ := Trop.eval fun _ : Unit ↦ (-1 : ℚˣ)
    let y : Unit → Trop Unit := fun _ ↦ Trop.generator ()
    let d := ExchangeData.ofNormalizedBinomials B y
    let s : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl Unit) 1
        (FractionRing (LaurentRing ℚ Unit)) :=
      Seed.ofLaurentChart d (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)
        (Algebra.algHom ℚ (LaurentRing ℚ Unit) (FractionRing (LaurentRing ℚ Unit)))
        (IsFractionRing.injective _ _)
    ¬ s.Admissible := by
  intro B φ y d s hadm
  rw [admissible_iff_isUnit_algebraMap_add_one_of_state_eq_ofNormalizedBinomials s
    (Seed.ofLaurentChart_state _ _ _ _)] at hadm
  have hu := hadm () (fun _ ↦ rfl)
  have hφy : (φ (y ()) : ℚ) = -1 := by
    simp [φ, y, Trop.eval_generator]
  rw [hφy, neg_add_cancel, map_zero] at hu
  exact zero_ne_one (isUnit_zero_iff.mp hu)

end Examples

end TauCeti.Seed
