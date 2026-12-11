/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.SemifieldLaurent.Specialization

/-!
# Base change of cluster algebras along coefficient realizations

When a commutative ring `C` carries a `ℤ[P]`-algebra structure extending a realization
`φ : P →* Cˣ`, the ring specialization `Seed.clusterAlgebraHomOfRealization` of the universal
`ℤ[P]` cluster algebra into the cluster algebra of an admissible generating realized seed `sC`
extends to a `C`-algebra homomorphism `Seed.baseChangeClusterAlgebraOfRealization` from
`C ⊗[ℤ[P]] sP.clusterAlgebra S` to `sC.clusterAlgebra S`. It sends `1 ⊗ x_{j;t}` to the
corresponding coordinate of `sC`, is surjective when `sP` is generating, intertwines the cluster
Laurent expansions, and is compatible with factoring a realization through a coefficient-semifield
homomorphism. Injectivity is not asserted.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  Remark 12.11, where the cluster algebra of finite type over a semifield is obtained from the one
  with universal coefficients by a tensor product, the finite-type precedent for this base change.
  Here the corresponding map is constructed, and shown surjective, for every admissible ring
  realization.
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
    (C ⊗[MonoidAlgebra ℤ P] sP.clusterAlgebra S) →ₐ[C] sC.clusterAlgebra S :=
  letI : Algebra (MonoidAlgebra ℤ P) (sC.clusterAlgebra S) :=
    Algebra.compHom (sC.clusterAlgebra S) (algebraMap (MonoidAlgebra ℤ P) C)
  haveI : IsScalarTower (MonoidAlgebra ℤ P) C (sC.clusterAlgebra S) :=
    IsScalarTower.of_algebraMap_eq' (Algebra.compHom_algebraMap_eq _ _).symm
  Algebra.TensorProduct.lift (Algebra.ofId C (sC.clusterAlgebra S))
    { toRingHom := clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP
      commutes' := fun r ↦ by
        rw [Algebra.compHom_algebraMap_apply, RingHom.toFun_eq_coe,
          clusterAlgebraHomOfRealization_algebraMap]
        -- `algebraMap ℤ[P] C` is the lift of `φ`, as both send `of p` to `φ p`.
        congr 1
        refine (DFunLike.congr_fun (MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _)
          (MonoidHom.ext fun p ↦ ?_) : (MonoidAlgebra.lift ℤ C P
            ((Units.coeHom C).comp φ)).toRingHom = algebraMap (MonoidAlgebra ℤ P) C) r)
        simpa [MonoidAlgebra.lift_of] using (hφ p).symm }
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
  -- `Algebra.TensorProduct.lift f g _ (c ⊗ₜ x) = f c * g x` holds by definition; the bundled
  -- commutation proof in the definition does not match `lift_tmul` syntactically.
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
homomorphism `baseChangeClusterAlgebraOfRealization` is surjective. Its Laurent containment
hypothesis is supplied by `clusterAlgebra_le_chartAlgebra_of_commRing`. -/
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
    (S : Set {i : I // i ∉ Set.range row}) :
    Function.Surjective (baseChangeClusterAlgebraOfRealization φ hφ sP sC hstateP hsC haC hstateC
      S ((sP.clusterAlgebra_le_chartAlgebra_of_commRing S).trans
        (sP.chartAlgebra_mono S.subset_univ))) := by
  let hleP := (sP.clusterAlgebra_le_chartAlgebra_of_commRing S).trans
    (sP.chartAlgebra_mono S.subset_univ)
  let bc := baseChangeClusterAlgebraOfRealization φ hφ sP sC hstateP hsC haC hstateC S hleP
  let T : Subalgebra C E := bc.range.map (sC.clusterAlgebra S).val
  have hle : sC.clusterAlgebra S ≤ T := by
    rw [sC.clusterAlgebra_le_iff S T]
    refine ⟨fun tC htC k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨w, hwC⟩ := reachable_iff_exists_isMutationWord.mp htC
      let htot := isTotal_isGenerating_ofCoefficientSemifield (P := P) (row := row) (F := F)
      have hwP := htot.isMutationWord_mutationWord ⟨sP, hsP⟩ w
      exact ⟨bc (1 ⊗ₜ ⟨_, coordinate_mem_clusterAlgebra hwP.reachable S (row k)⟩), ⟨_, rfl⟩,
        val_baseChangeClusterAlgebraOfRealization_one_tmul_coordinate φ hφ sP sC hstateP hsC
          haC hstateC S hleP hwP hwC (row k)⟩
    · exact ⟨bc (1 ⊗ₜ ⟨_, coordinate_mem_clusterAlgebra (.refl sP) S j.val⟩), ⟨_, rfl⟩,
        val_baseChangeClusterAlgebraOfRealization_one_tmul_coordinate φ hφ sP sC hstateP hsC
          haC hstateC S hleP (.nil sP) (.nil sC) j.val⟩
    · have hinv : ((bc (1 ⊗ₜ ⟨_, sP.inv_frozen_mem_clusterAlgebra S hj⟩) :
          sC.clusterAlgebra S) : E) =
          (((sC.chart.monomial (Finsupp.single j.val 1))⁻¹ : Eˣ) : E) := by
        rw [baseChangeClusterAlgebraOfRealization_tmul, one_smul,
          val_clusterAlgebraHomOfRealization, clusterLaurentExpansion_inv_frozen sP S hleP hj,
          AddMonoidAlgebra.mapRingHom_single, map_one, laurentChart_single, one_smul,
          ← sC.chart.monomial_inv sC.isAlt]
      exact ⟨bc (1 ⊗ₜ ⟨_, sP.inv_frozen_mem_clusterAlgebra S hj⟩), ⟨_, rfl⟩, hinv⟩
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
theorem clusterLaurentExpansion_baseChangeClusterAlgebraOfRealization_tmul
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

section BaseChangeComp

open scoped TensorProduct

variable {P Q I K F G C E : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F] [CommRing G] [Algebra (MonoidAlgebra ℤ Q) G]
  [CommRing C] [Algebra (MonoidAlgebra ℤ P) C] [Algebra (MonoidAlgebra ℤ Q) C]
  [CommRing E] [Algebra C E]

/-- **Composition law** on pure tensors: base change along `φQ.comp ψ.toMonoidHom` agrees, on
ambient values, with applying `clusterAlgebraHomOfSemifieldHom` for `ψ` to the second factor
and then base changing along `φQ`, when the two realized seeds share their Laurent chart. -/
theorem val_baseChangeClusterAlgebraOfRealization_comp_tmul
    (ψ : CoefficientSemifieldHom P Q) (φQ : Q →* Cˣ)
    (hφP : ∀ p, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φQ (ψ p) : C))
    (hφQ : ∀ q, algebraMap (MonoidAlgebra ℤ Q) C (MonoidAlgebra.of ℤ Q q) = (φQ q : C))
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (sCQ : Seed (CoefficientSystem.ofCoefficientSemifield φQ) row 1 E)
    (sCP : Seed (CoefficientSystem.ofCoefficientSemifield (φQ.comp ψ.toMonoidHom)) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (ψ ∘ y))
    (hsCQ : sCQ.IsGenerating) (haCQ : sCQ.Admissible)
    (hstateCQ : sCQ.state = ExchangeData.ofNormalizedBinomials B (ψ ∘ y))
    (hsCP : sCP.IsGenerating) (haCP : sCP.Admissible)
    (hstateCP : sCP.state = ExchangeData.ofNormalizedBinomials B y)
    (hchart : sCQ.laurentChart = sCP.laurentChart)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ)
    (c : C) (x : sP.clusterAlgebra S) :
    ((baseChangeClusterAlgebraOfRealization (φQ.comp ψ.toMonoidHom) hφP sP sCP hstateP hsCP haCP
        hstateCP S hleP (c ⊗ₜ[MonoidAlgebra ℤ P] x) : sCP.clusterAlgebra S) : E) =
      (baseChangeClusterAlgebraOfRealization φQ hφQ sQ sCQ hstateQ hsCQ haCQ hstateCQ S hleQ
        (c ⊗ₜ[MonoidAlgebra ℤ Q]
          clusterAlgebraHomOfSemifieldHom sP sQ ψ hstateP hsQ hstateQ S hleP x) :
        sCQ.clusterAlgebra S) := by
  rw [baseChangeClusterAlgebraOfRealization_tmul, baseChangeClusterAlgebraOfRealization_tmul,
    Subalgebra.coe_smul, Subalgebra.coe_smul,
    val_clusterAlgebraHomOfRealization_comp_homOfSemifieldHom_apply sP sQ ψ φQ sCQ sCP hstateP
      hsQ hstateQ hsCQ haCQ hstateCQ hsCP haCP hstateCP hchart S hleP hleQ x]

end BaseChangeComp

end TauCeti.Seed
