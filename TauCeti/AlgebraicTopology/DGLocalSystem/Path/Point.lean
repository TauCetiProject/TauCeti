/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.ZeroAction
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor
public import TauCeti.AlgebraicTopology.DGLocalSystem.Point
public import TauCeti.Topology.PathSpace.Moore.Homotopy

/-!
# The Brown model of a point

Brown's semi-free model of the chains `C_*(P_b B; R)` on the Moore paths from `b`, over the chains
`R = C_*(Ω_b B; R)` on the Moore loops at `b`, has one free generator for each cell of a CW
structure on `B` (`TauCeti.BrownModel`). For a single `0`-cell at `b` and no other cell, it is the
free module `K = R e` on one generator `e` of index `0`, with the zero twisting cocycle, so that
`D e = 0`, and the comparison `K → C_*(P_b B; R)` sends `e` to the point chain `[b]` of the
constant path. So `K` is `R` itself, the regular left module.

This is a Brown model as soon as the Moore loop space `Ω_b B` is contractible
(`TauCeti.zeroCellBrownModel`), in particular for a point
(`TauCeti.MooreLoopSpace.contractibleSpace_of_subsingleton`). The comparison commutes with the
augmentations, and both augmentations are quasi-isomorphisms onto `R`: the one of `K = R` because
`Ω_b B` is contractible (`TauCeti.bijective_cohomologyMap_loopChainAugmentation`), the one of
`C_*(P_b B; R)` because the based path space is contractible. So the comparison is a
quasi-isomorphism.

For a DG right module `𝓕` over `R`, the twisted complex `𝓕 ⊗_R K` of this model is `𝓕` itself
(`TauCeti.zeroCellBrownModelCoefficientCochainComplexIso`): the zero cocycle on one generator of
index `0` adds nothing to the differential of `𝓕`. Since every Brown model computes the derived
tensor product with the ground ring
(`TauCeti.BrownModel.nonempty_localizedFunctor_iso_derivedTensor`), so does `- ⊗_R K`
(`TauCeti.nonempty_zero_localizedFunctor_iso_derivedTensor_loopChainAugmentation`). For a point,
`R = C_*(Ω(pt))` is quasi-isomorphic to the ground ring
(`TauCeti.bijective_cohomologyMap_loopChainAugmentation`), its Brown model is `R`, and
`𝓕 ⊗_R K = 𝓕`.

## Main definitions

* `TauCeti.zeroCellBrownModel`: the one-generator Brown model `e ↦ [b]`, when `Ω_b B` is
  contractible.
* `TauCeti.zeroCellBrownModelCoefficientCochainComplexIso`: its twisted complex with coefficients
  in `𝓕` is `𝓕`.

## Main results

* `TauCeti.nonempty_zero_localizedFunctor_iso_derivedTensor_loopChainAugmentation`: when the Moore
  loop space `Ω_b B` is contractible (e.g. `B` a point), tensoring with the free module on one
  generator computes the derived tensor product with the ground ring.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe uB uR uM uP

namespace TauCeti

section QuasiIso

variable {B : Type*} [TopologicalSpace B] {b : B} {H : Type*} {R : Type*} [CommRing R]
  {P : Type*} [Unique P]

/-- **The point chain of the constant path is a quasi-isomorphism** when the Moore loop space
`Ω_b B` is contractible. On the free module `P →₀ C_*(Ω_b B; R)` on one generator of index `0`
with the zero twisting cocycle, the comparison `α e ↦ α · [b]` to `C_*(P_b B; R)` sends every
relative cycle `(u, w)`, with `D u = 0` and `α · [b] = d w`, to a relative boundary
`(D u', g(u') + d w')`. -/
private theorem exists_zeroCell_differential_eq_and_add_eq
    [ContractibleSpace (MooreLoopSpace B b)] {u : P →₀ loopChainAlgebra B b R}
    {w : cubicalChainModule (MoorePathFrom B b) H R}
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) (0 : P → P →₀ _) u = 0)
    (hw : Finsupp.linearCombination (loopChainAlgebra B b R)
        (fun _ ↦ cubicalChainModulePoint (MoorePathFrom B b) H R (MoorePathFrom.refl B b)) u =
      cubicalChainModuleDifferential _ H R w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) (0 : P → P →₀ _) u' = u ∧
      Finsupp.linearCombination (loopChainAlgebra B b R)
          (fun _ ↦ cubicalChainModulePoint (MoorePathFrom B b) H R (MoorePathFrom.refl B b)) u' +
        cubicalChainModuleDifferential _ H R w' = w :=
  -- Both augmentations are quasi-isomorphisms onto `R`, the comparison commutes with them, and
  -- the generator is a cycle of augmentation `1`.
  exists_differential_eq_and_add_eq_of_augmentation
    (f := (Finsupp.linearCombination (loopChainAlgebra B b R)
      (fun _ : P ↦ cubicalChainModulePoint (MoorePathFrom B b) H R
        (MoorePathFrom.refl B b))).restrictScalars R)
    (εM := (loopChainAugmentation B b R).toAlgHom.toLinearMap ∘ₗ
      FunLike.evalLinearMap R (P →₀ loopChainAlgebra B b R) default)
    ((forall_linearCombination_rowFiniteTwistedDifferential_iff
      (pathFromChain_isDGLeftModule B b H R) _ _).2 fun _ ↦ by simp)
    (fun v ↦ by
      obtain ⟨α, rfl⟩ : ∃ α, v = Finsupp.single default α := ⟨_, Finsupp.unique_single v⟩
      simp [pathFromChainAugmentation_smul])
    (cubicalChainModuleAugmentation_differential (G := H)) (s := Finsupp.single default 1)
    (by simp [(loopChain_isDGAlgebra B b R).map_one_eq_zero]) (by simp)
    (fun {v} hv hεv ↦ by
      -- The coefficient of the generator is a cycle of augmentation zero of the loop chains,
      -- hence a boundary, since `Ω_b B` is contractible.
      obtain ⟨α, rfl⟩ : ∃ α, v = Finsupp.single default α := ⟨_, Finsupp.unique_single v⟩
      obtain ⟨β, hβ⟩ := ((loopChainAugmentation B b R).bijective_cohomologyMap_iff_forall.1
        (bijective_cohomologyMap_loopChainAugmentation b R)) α
        (by simpa [rowFiniteTwistedDifferential_zero] using hv) (by simpa using hεv)
      exact ⟨Finsupp.single default β, by simp [rowFiniteTwistedDifferential_zero, hβ]⟩)
    exists_pathFromChainDifferential_eq_of_augmentation_eq_zero hu hw

end QuasiIso

section Model

variable {B : Type uB} [TopologicalSpace B] (b : B) (H : Type*) (R : Type uR) [CommRing R]
  (P : Type uP) [Unique P] [ContractibleSpace (MooreLoopSpace B b)]

/-- **The Brown model of a single `0`-cell.** When the Moore loop space `Ω_b B` is contractible,
as for a point, the free module on one generator `e` of index `0` with the zero twisting cocycle,
so `D e = 0`, together with the comparison sending `e` to the point chain `[b]` of the constant
path, is a Brown model of `C_*(P_b B; R)`. Its free module is `C_*(Ω_b B; R)` itself. -/
def zeroCellBrownModel : BrownModel B b H R P fun _ ↦ 0 where
  cocycle := 0
  -- No generator occurs in the row of another.
  wellFounded := RowFiniteTwistingCocycle.wellFounded_mem_support 0 (fun _ _ _ ↦ rfl) (p₀ := 0)
    fun _ ↦ le_rfl
  comparison _ := cubicalChainModulePoint (MoorePathFrom B b) H R (MoorePathFrom.refl B b)
  comparison_mem _ := by
    simpa using cubicalChainModulePoint_mem (G := H) (R := R) (MoorePathFrom.refl B b)
  linearCombination_comparison_m _ := by simp
  exists_differential_eq_and_linearCombination_add_eq _ _ hu hw :=
    exists_zeroCell_differential_eq_and_add_eq hu hw

variable {b H R P}

/-- The cocycle of the Brown model of a single `0`-cell is zero. -/
@[simp]
theorem zeroCellBrownModel_cocycle : (zeroCellBrownModel b H R P).cocycle = 0 :=
  (rfl)

/-- The Brown model of a single `0`-cell sends its generator to the point chain `[b]` of the
constant path. -/
@[simp]
theorem zeroCellBrownModel_comparison (x : P) :
    (zeroCellBrownModel b H R P).comparison x =
      cubicalChainModulePoint (MoorePathFrom B b) H R (MoorePathFrom.refl B b) :=
  (rfl)

end Model

section Coefficients

variable {B : Type uB} [TopologicalSpace B] {b : B} {H : Type*} {R : Type uR} [CommRing R]
  {P : Type uP} [Unique P] [ContractibleSpace (MooreLoopSpace B b)]
  {M : Type uM} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra B b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece ℳ]
  {dM : M →ₗ[R] M}

/-- **`𝓕 ⊗ K = 𝓕` for the Brown model of a single `0`-cell.** For a DG right module `𝓕` over
`C_*(Ω_b B; R)`, the twisted complex `𝓕 ⊗ K` of the Brown model of a single `0`-cell is the
complex of `𝓕` itself: the zero cocycle on one generator of index `0` adds nothing to the
differential, and the coefficient of the generator is an element of `𝓕` of the same degree. -/
def zeroCellBrownModelCoefficientCochainComplexIso
    (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM) :
    (zeroCellBrownModel b H R P).cocycle.coefficientCochainComplex hM ≅
      shiftedModuleComplex.{uR, max uB uR, uM, uP} hM 0 :=
  RowFiniteTwistingCocycle.coefficientCochainComplexIsoOfUnique hM (by simp)

/-- The identification of the twisted complex of the Brown model of a single `0`-cell with `𝓕` is
the evaluation at the generator. -/
@[simp]
theorem zeroCellBrownModelCoefficientCochainComplexIso_hom
    (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM) :
    (zeroCellBrownModelCoefficientCochainComplexIso (H := H) (P := P) hM).hom =
      (zeroCellBrownModel b H R P).cocycle.coefficientEval hM (by simp) default :=
  RowFiniteTwistingCocycle.coefficientCochainComplexIsoOfUnique_hom hM _

/-- The inverse identification of `𝓕` with the twisted complex of the Brown model of a single
`0`-cell is the insertion at the generator. -/
@[simp]
theorem zeroCellBrownModelCoefficientCochainComplexIso_inv
    (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM) :
    (zeroCellBrownModelCoefficientCochainComplexIso (H := H) (P := P) hM).inv =
      (zeroCellBrownModel b H R P).cocycle.coefficientSingle hM (by simp) default :=
  RowFiniteTwistingCocycle.coefficientCochainComplexIsoOfUnique_inv hM _

end Coefficients

section DerivedTensor

variable {B : Type uB} [TopologicalSpace B] {b : B} {R : Type uR} [CommRing R]
  {P : Type (max uB uR)} [Unique P] [ContractibleSpace (MooreLoopSpace B b)]
  {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
  (L₁ : DGRightModuleCat.{uR, max uB uR, uM} (loopChain_isDGAlgebra B b R) ⥤ D₁)
  [L₁.IsLocalization (DGRightModuleCat.quasiIsos (loopChain_isDGAlgebra B b R))]
  (L₂ : CochainComplex (ModuleCat.{max uB uR uM} R) ℤ ⥤ D₂)
  [L₂.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))]

/-- **The free module on one generator computes the derived tensor product with the ground ring**
when the Moore loop space `Ω_b B` is contractible, as for a point. Tensoring DG right modules `𝓕`
over `C_*(Ω_b B; R)` with the free module on one generator of index `0` and the zero cocycle,
which gives the twisted complex `𝓕` (`TauCeti.zeroCellBrownModelCoefficientCochainComplexIso`),
induces on any localizations at the quasi-isomorphisms a functor isomorphic to the derived tensor
product `- ⊗^L R` with the ground ring. -/
theorem nonempty_zero_localizedFunctor_iso_derivedTensor_loopChainAugmentation :
    Nonempty (((0 : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
        (cubicalChainGrading (MooreLoopSpace B b) R)
        (cubicalChainDifferential (MooreLoopSpace B b) R) P fun _ ↦ 0).coefficientLocalizerMorphism
        (loopChain_isDGAlgebra B b R)
        (RowFiniteTwistingCocycle.wellFounded_mem_support 0 (fun _ _ _ ↦ rfl) (p₀ := 0)
          fun _ ↦ le_rfl)).localizedFunctor L₁ L₂ ≅
      (derivedTensorLocalizerMorphism (loopChain_isDGAlgebra B b R)
        (loopChainAugmentation B b R).bimoduleGrading
        (loopChainAugmentation B b R).bimoduleDifferential).localizedFunctor L₁ L₂) :=
  -- The chains on the based paths may be taken over any monoid, since the localized functors do
  -- not involve them.
  by simpa only [zeroCellBrownModel_cocycle] using
    (zeroCellBrownModel b PUnit.{1} R P).nonempty_localizedFunctor_iso_derivedTensor L₁ L₂

end DerivedTensor

end TauCeti
