/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Lefschetz
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.LinearAlgebra.FreeModule.Int
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# The intersection form of a collared oriented four-manifold

The intersection pairing is obtained by applying relative Lefschetz duality to a
homology class, forgetting the relative condition in cohomology, and evaluating
the resulting absolute cohomology class on a second homology class. The
comparison with the map to relative homology uses the same relative fundamental
class in both Lefschetz isomorphisms.

## References

* A. Hatcher, *Algebraic Topology*, Theorems 3.2 (pp. 195–196), 3.11 (p. 210),
  and 3.43 (p. 254).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Set Topology

namespace TauCeti.HomologicalOrientation

variable {X M N : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] {ι : M → X} {f : N → X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] (o : HomologicalOrientation M E 4) (hn : finrank ℝ E = 4)
  (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

local notation "L" => ModuleCat.of ℤ (ULift ℤ)
local notation "P" => TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))
local notation "H₁" => singularHomologyModule ℤ (ULift ℤ) X 1
local notation "H₂" => singularHomologyModule ℤ (ULift ℤ) X 2

/-- The middle-dimensional relative Lefschetz equivalence for a four-manifold. -/
def middleRelativeLefschetz : (P).singularCohomology L ℤ L 2 ≃ₗ[ℤ] H₂ :=
  LinearEquiv.ofBijective (o.capFundamentalClassRel hn hι hιf hf L 2 2 rfl).hom
    (o.bijective_capFundamentalClassRel hn hι hιf hf L 2 2 rfl)

private def middleKroneckerValues : (H₂ ⟶ L) ≃ₗ[ℤ] (H₂ →ₗ[ℤ] ℤ) :=
  ModuleCat.homLinearEquiv ≪≫ₗ
    (LinearEquiv.refl ℤ H₂).arrowCongr (ULift.moduleEquiv (R := ℤ))

/-- The integral intersection pairing, via relative Lefschetz duality and evaluation of
the resulting absolute class. -/
def boundaryIntersectionForm : H₂ →ₗ[ℤ] H₂ →ₗ[ℤ] ℤ :=
  (middleKroneckerValues (X := X)).toLinearMap ∘ₗ
    (TopCat.of X).singularKronecker (R := L) (M := L) ℤ 2 ∘ₗ
    ((P).singularCohomologyπ L ℤ L 2).hom ∘ₗ (o.middleRelativeLefschetz hn hι hιf hf).symm

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private def degreeTwoRelativeCup (pair : TopPair.{0})
    (α β : pair.singularCohomology L ℤ L 2) : pair.singularCohomology L ℤ L 4 :=
  ChainComplex.cup ℤ
    (pair.rightAlexanderWhitneyDiagonal (ModuleCat.uliftTensorSelfIso ℤ).inv ≫
      (pair.singularChainComplexπ L ▷ pair.singularChainComplex L))
    (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl α β

private lemma degreeTwoRelativeCup_mixed (pair : TopPair.{0})
    (α β : pair.singularCohomology L ℤ L 2) :
    (ChainComplex.cup ℤ (pair.alexanderWhitneyDiagonal (ModuleCat.uliftTensorSelfIso ℤ).inv) (ModuleCat.uliftTensorSelfIso ℤ).hom
        2 2 4 rfl α (pair.singularCohomologyπ L ℤ L 2 β) = degreeTwoRelativeCup pair α β) ∧
      (pair.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        2 2 4 rfl (pair.singularCohomologyπ L ℤ L 2 α) β = degreeTwoRelativeCup pair α β) := by
  let u := (ModuleCat.uliftTensorSelfIso ℤ).inv
  let μ := (ModuleCat.uliftTensorSelfIso ℤ).hom
  let π := pair.singularChainComplexπ L
  -- Pulling back in either factor evaluates both relative cochains along the same diagonal.
  let D := pair.rightAlexanderWhitneyDiagonal u ≫ (π ▷ pair.singularChainComplex L)
  have hleft := ChainComplex.cup_naturality (k := ℤ) D μ (pair.alexanderWhitneyDiagonal u)
    (𝟙 _) (𝟙 _) π
    ((Category.id_comp _).trans
      (pair.alexanderWhitneyDiagonal_whiskerLeft_singularChainComplexπ u).symm)
    2 2 4 rfl α β
  have hright := ChainComplex.cup_naturality (k := ℤ) D μ (pair.rightAlexanderWhitneyDiagonal u)
    (𝟙 _) π (𝟙 _) (Category.id_comp _) 2 2 4 rfl α β
  simp only [ChainComplex.homologyMap_linearYonedaFunctor_map_id, ModuleCat.id_apply]
    at hleft hright
  refine ⟨hleft, ?_⟩
  rw [TopPair.singularCup_def]
  exact hright

private lemma degreeTwoRelativeCup_comm (pair : TopPair.{0})
    (α β : pair.singularCohomology L ℤ L 2) :
    degreeTwoRelativeCup pair α β = degreeTwoRelativeCup pair β α := by
  let u := (ModuleCat.uliftTensorSelfIso ℤ).inv
  let μ := (ModuleCat.uliftTensorSelfIso ℤ).hom
  have hμ : (β_ L L).hom ≫ μ = μ := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change μ ((β_ L L).hom (a ⊗ₜ[ℤ] b)) = μ (a ⊗ₜ[ℤ] b)
    rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
    change (ModuleCat.uliftTensorSelfIso ℤ).hom (_ ⊗ₜ[ℤ] _) =
      (ModuleCat.uliftTensorSelfIso ℤ).hom (_ ⊗ₜ[ℤ] _)
    rw [ModuleCat.uliftTensorSelfIso_hom_tmul, ModuleCat.uliftTensorSelfIso_hom_tmul, mul_comm]
  have hdiag : u ≫ (β_ L L).hom = u := by
    rw [← cancel_mono μ, Category.assoc, hμ]
  have hcomm := pair.singularCup_gradedComm ℤ hdiag hμ (by rfl : 2 + 2 = 4)
    (pair.singularCohomologyπ L ℤ L 2 α) β
  calc
    degreeTwoRelativeCup pair α β =
        pair.singularCup ℤ u μ 2 2 4 rfl (pair.singularCohomologyπ L ℤ L 2 α) β :=
      (degreeTwoRelativeCup_mixed pair α β).2.symm
    _ = ChainComplex.cup ℤ (pair.alexanderWhitneyDiagonal u) μ
        2 2 4 rfl β (pair.singularCohomologyπ L ℤ L 2 α) := by
      simpa using hcomm.symm
    _ = degreeTwoRelativeCup pair β α := (degreeTwoRelativeCup_mixed pair β α).1

private lemma uliftIntCoeff_rightUnitor_inv :
    (ρ_ L).inv = (ModuleCat.uliftTensorSelfIso ℤ).inv ≫ (𝟙 L ⊗ₘ integralCoeffIso.hom) := by
  ext x
  rw [ConcreteCategory.comp_apply, ModuleCat.uliftTensorSelfIso_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply, integralCoeffIso_hom_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
  calc
    x ⊗ₜ[ℤ] (1 : ℤ) = (x.down • (ULift.up 1 : ULift ℤ)) ⊗ₜ[ℤ] (1 : ℤ) := by
      congr 1
      ext
      simp
    _ = _ := by rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]

private lemma singularCap_comp_kronecker_ulift (pair : TopPair.{0})
    (a : pair.singularCohomology L ℤ L 2)
    (b : pair.fst.singularCohomology L ℤ L 2) :
    pair.singularCap ℤ (ρ_ L).inv (ρ_ L).hom 2 2 4 rfl a ≫
        pair.fst.singularKronecker ℤ 2 b =
      pair.singularKronecker ℤ 4 (ChainComplex.cup ℤ
        (pair.alexanderWhitneyDiagonal (ModuleCat.uliftTensorSelfIso ℤ).inv)
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b) := by
  let g := integralCoeffIso.hom
  let u := (ModuleCat.uliftTensorSelfIso ℤ).inv
  let μ := (ModuleCat.uliftTensorSelfIso ℤ).hom
  have hμ : (g ▷ L) ≫ (λ_ L).hom = μ := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    change (λ_ L).hom ((g ▷ L) (x ⊗ₜ[ℤ] y)) = μ (x ⊗ₜ[ℤ] y)
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, integralCoeffIso_hom_apply]
    change x.down • y = (ModuleCat.uliftTensorSelfIso ℤ).hom (x ⊗ₜ[ℤ] y)
    rw [ModuleCat.uliftTensorSelfIso_hom_tmul]
    rfl
  have hμ' : (g ▷ L) ≫ (λ_ L).hom = (L ◁ g) ≫ (ρ_ L).hom ≫ 𝟙 L := by
    rw [hμ, Category.comp_id]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    change μ (x ⊗ₜ[ℤ] y) = (ρ_ L).hom ((L ◁ g) (x ⊗ₜ[ℤ] y))
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, integralCoeffIso_hom_apply]
    change (ModuleCat.uliftTensorSelfIso ℤ).hom (x ⊗ₜ[ℤ] y) = _
    rw [ModuleCat.uliftTensorSelfIso_hom_tmul]
    change ULift.up (x.down * y.down) = ULift.up (y.down * x.down)
    rw [mul_comm]
  let a' := HomologicalComplex.homologyMap
    ((pair.singularChainComplex L).linearYonedaObjMap ℤ g) 2 a
  have hcap : pair.singularCap ℤ u (λ_ L).hom 2 2 4 rfl a' =
      pair.singularCap ℤ (ρ_ L).inv (ρ_ L).hom 2 2 4 rfl a := by
    have h := pair.singularCap_coefficient_naturality ℤ (ρ_ L).inv u
      (ρ_ L).hom (λ_ L).hom (𝟙 L) g (𝟙 L) g (𝟙 L)
      ((Category.id_comp _).trans uliftIntCoeff_rightUnitor_inv) hμ' 2 2 4 rfl a
    have hChain : ((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map (𝟙 L)).app
        (TopPair.toSSetPair.obj pair) = 𝟙 (pair.singularChainComplex L) :=
      NatTrans.congr_app ((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map_id L) _
    have hHom : ((singularHomologyFunctor (ModuleCat ℤ) 2).map (𝟙 L)).app pair.fst =
        𝟙 _ := NatTrans.congr_app ((singularHomologyFunctor (ModuleCat ℤ) 2).map_id L) _
    rw [hChain, hHom, op_id, CategoryTheory.Functor.map_id] at h
    erw [Category.id_comp, HomologicalComplex.homologyMap_id, Category.id_comp,
      Category.comp_id] at h
    exact h
  rw [← hcap, pair.singularCap_comp_singularKronecker ℤ u 2 2 4 rfl a' b]
  dsimp only [a']
  rw [ChainComplex.cup_homologyMap_linearYonedaObjMap_left, hμ]

private lemma boundaryIntersectionForm_middleRelativeLefschetz
    (a b : (P).singularCohomology L ℤ L 2) :
    o.boundaryIntersectionForm hn hι hιf hf
        (o.middleRelativeLefschetz hn hι hιf hf a) (o.middleRelativeLefschetz hn hι hιf hf b) =
      ((P).singularKronecker ℤ 4 (degreeTwoRelativeCup P b a)
        (o.fundamentalClassRel hn hι hιf hf)).down := by
  let e := o.middleRelativeLefschetz hn hι hιf hf
  change ((TopCat.of X).singularKronecker ℤ 2
    ((P).singularCohomologyπ L ℤ L 2 (e.symm (e a))) (e b)).down = _
  rw [e.symm_apply_apply]
  change ((TopCat.of X).singularKronecker ℤ 2 ((P).singularCohomologyπ L ℤ L 2 a)
    (o.capFundamentalClassRel hn hι hιf hf L 2 2 rfl b)).down = _
  rw [o.capFundamentalClassRel_apply, ← (degreeTwoRelativeCup_mixed P b a).1]
  exact congrArg ULift.down (ConcreteCategory.congr_hom
    (singularCap_comp_kronecker_ulift P b
      ((P).singularCohomologyπ L ℤ L 2 a)) (o.fundamentalClassRel hn hι hιf hf))

/-- The integral intersection pairing is symmetric. Both evaluations reduce to the
degree-two cup product on the same relative fundamental class. -/
theorem boundaryIntersectionForm_comm (x y : H₂) :
    o.boundaryIntersectionForm hn hι hιf hf x y =
      o.boundaryIntersectionForm hn hι hιf hf y x := by
  obtain ⟨α, rfl⟩ := (o.middleRelativeLefschetz hn hι hιf hf).surjective x
  obtain ⟨β, rfl⟩ := (o.middleRelativeLefschetz hn hι hιf hf).surjective y
  rw [o.boundaryIntersectionForm_middleRelativeLefschetz,
    o.boundaryIntersectionForm_middleRelativeLefschetz, degreeTwoRelativeCup_comm P β α]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F N] (hF : finrank ℝ F + 1 = 4)

/-- The middle-dimensional absolute Lefschetz equivalence for a four-manifold. -/
def middleAbsoluteLefschetz :
    (TopCat.of X).singularCohomology L ℤ L 2 ≃ₗ[ℤ] (P).singularHomology (C := ModuleCat ℤ) L 2 :=
  LinearEquiv.ofBijective (o.absoluteCapFundamentalClassRel hn hι hιf hf L 2 2 rfl).hom
    (o.bijective_absoluteCapFundamentalClassRel hn hι hιf hf L hF 2 2 rfl)

/-- Forgetting the boundary condition in cohomology corresponds to the pair
map in homology under the two middle-dimensional Lefschetz equivalences. -/
theorem middleAbsoluteLefschetz_singularCohomologyπ (α : (P).singularCohomology L ℤ L 2) :
    o.middleAbsoluteLefschetz hn hι hιf hf hF ((P).singularCohomologyπ L ℤ L 2 α) =
      (P).singularHomologyπ L 2 (o.middleRelativeLefschetz hn hι hιf hf α) :=
  o.absoluteCapFundamentalClassRel_singularCohomologyπ hn hι hιf hf L 2 2 rfl α

omit [T2Space X] [CompactSpace X] in
private theorem bijective_middleKronecker (h₁ : IsZero H₁)
    (lin : Linear ℤ (ModuleCat ℤ)) :
    Function.Bijective (@TopCat.singularKronecker (ModuleCat ℤ) _ _ _ L L (TopCat.of X)
      ℤ Int.instRing lin 2) := by
  have : Projective H₁ := Projective.of_iso (h₁.isoZero).symm Projective.zero_projective
  obtain rfl := Subsingleton.elim lin ModuleCat.instLinear
  exact (TopCat.of X).singularKronecker_bijective_succ_of_projective_homology L L 1

/-- When the first integral homology vanishes, absolute Lefschetz duality followed by the
degree-two universal coefficient isomorphism identifies relative middle homology with
the integral dual of absolute middle homology. -/
def relativeMiddleHomologyEquivDual (h₁ : IsZero H₁) :
    (P).singularHomology (C := ModuleCat ℤ) L 2 ≃ₗ[ℤ] (H₂ →ₗ[ℤ] ℤ) :=
  (o.middleAbsoluteLefschetz hn hι hιf hf hF).symm ≪≫ₗ
    LinearEquiv.ofBijective ((TopCat.of X).singularKronecker (R := L) (M := L) ℤ 2)
      (bijective_middleKronecker h₁ Linear.preadditiveIntLinear) ≪≫ₗ middleKroneckerValues

/-- Under the canonical dual identification, the adjoint of the intersection form is
the actual map from absolute to relative middle homology. -/
theorem relativeMiddleHomologyEquivDual_singularHomologyπ (h₁ : IsZero H₁) (x : H₂) :
    o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁ ((P).singularHomologyπ L 2 x) =
      o.boundaryIntersectionForm hn hι hιf hf x := by
  let e := o.middleRelativeLefschetz hn hι hιf hf
  have h := o.middleAbsoluteLefschetz_singularCohomologyπ hn hι hιf hf hF (e.symm x)
  rw [e.apply_symm_apply] at h
  have h' := (o.middleAbsoluteLefschetz hn hι hιf hf hF).symm_apply_eq.mpr h.symm
  exact congrArg (fun a ↦ middleKroneckerValues ((TopCat.of X).singularKronecker ℤ 2 a)) h'

/-! ### The pair sequence -/

attribute [local instance 1100] Submodule.module Submodule.Quotient.module

/-- The map on integral homology induced by inclusion of the subspace of a pair. -/
abbrev pairInclusionOnHomology (pair : TopPair.{0}) (n : ℕ) :=
  SSet.homologyMap (TopCat.toSSet.map pair.map) L n

/-- Integral homology of the subspace of a topological pair. -/
abbrev pairSubspaceHomology (pair : TopPair.{0}) (n : ℕ) : ModuleCat ℤ :=
  (TopPair.toSSetPair.obj pair).left.homology L n

local notation "i₂" => pairInclusionOnHomology P 2
local notation "j₂" => TopPair.singularHomologyπ P L 2
local notation "δ₂" => TopPair.singularHomologyδ P L 2 1 rfl
local notation "B₁" => pairSubspaceHomology P 1
local notation "B₂" => pairSubspaceHomology P 2

include o hn hι hιf hf hF in
/-- The degree-one universal coefficient isomorphism and Lefschetz duality give
vanishing of the degree-three relative homology when the first homology vanishes. -/
theorem isZero_relativeHomologyThree (h₁ : IsZero H₁) :
    IsZero ((P).singularHomology (C := ModuleCat ℤ) L 3) := by
  have : Subsingleton (H₁ ⟶ L) := ⟨h₁.eq_of_src⟩
  have : Subsingleton ((TopCat.of X).singularCohomology L ℤ L 1) :=
    ((TopCat.of X).singularKroneckerEquivOne (R := L) L).injective.subsingleton
  have h : IsZero ((TopCat.of X).singularCohomology L ℤ L 1) :=
    ModuleCat.isZero_of_subsingleton _
  have := o.isIso_absoluteCapFundamentalClassRel hn hι hιf hf L hF 1 3 rfl
  exact h.of_iso (asIso (o.absoluteCapFundamentalClassRel hn hι hιf hf L 1 3 rfl)).symm

private def pairHomologyKernelEquiv (pair : TopPair.{0})
    (h₃ : IsZero (pair.singularHomology (C := ModuleCat ℤ) L 3)) :
    pairSubspaceHomology pair 2 ≃ₗ[ℤ] (pair.singularHomologyπ L 2).hom.ker := by
  let i := pairInclusionOnHomology pair 2
  let j := pair.singularHomologyπ L 2
  have hi : Mono i := pair.mono_homologyMap_map_of_isZero L (n := 2) h₃
  have h : Function.Exact i.hom j.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (pair.singularHomology_exact_space L 2)
  exact h.linearEquivOfInjective ((ModuleCat.mono_iff_injective i).1 hi)

/-- Boundary inclusion identifies the second boundary homology with the kernel
of the actual middle pair map. -/
def boundaryHomologyTwoEquivKernel (h₁ : IsZero H₁) : B₂ ≃ₗ[ℤ] (j₂).hom.ker :=
  pairHomologyKernelEquiv P (o.isZero_relativeHomologyThree hn hι hιf hf hF h₁)

/-- The kernel equivalence is induced by inclusion of the boundary. -/
theorem boundaryHomologyTwoEquivKernel_apply (h₁ : IsZero H₁) (x : B₂) :
    (o.boundaryHomologyTwoEquivKernel hn hι hιf hf hF h₁ x).val = i₂ x := by
  unfold boundaryHomologyTwoEquivKernel pairHomologyKernelEquiv
  dsimp only
  exact Function.Exact.coe_linearEquivOfInjective_apply
    (f := (i₂).hom) (g := (j₂).hom) _ _ x

omit [T2Space X] [CompactSpace X] [TopologicalSpace M] [T2Space M] in
private theorem surjective_boundaryHomologyConnecting (h₁ : IsZero H₁) :
    Function.Surjective (δ₂).hom := by
  have h : Function.Exact (δ₂).hom (SSet.homologyMap (TopCat.toSSet.map (P).map) L 1).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((P).singularHomology_exact_subspace L 2 1 rfl)
  intro x
  apply (h x).mp
  have hz : pairInclusionOnHomology P 1 = 0 := h₁.eq_of_tgt _ _
  exact congrArg (fun m : _ ⟶ H₁ ↦ m x) hz

/-- The connecting morphism identifies the cokernel of the actual middle pair map
with the first boundary homology. -/
def middlePairCokernelEquivBoundaryHomologyOne (h₁ : IsZero H₁) :
    ((P).singularHomology (C := ModuleCat ℤ) L 2 ⧸ (j₂).hom.range) ≃ₗ[ℤ] B₁ := by
  have h : Function.Exact (j₂).hom (δ₂).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((P).singularHomology_exact_relative L 2 1 rfl)
  exact (Submodule.quotEquivOfEq _ _ h.linearMap_ker_eq.symm).trans
    ((δ₂).hom.quotKerEquivOfSurjective (surjective_boundaryHomologyConnecting h₁))

omit [T2Space X] [CompactSpace X] [TopologicalSpace M] [T2Space M] in
/-- The cokernel equivalence evaluates on a class as the connecting morphism. -/
theorem middlePairCokernelEquivBoundaryHomologyOne_mk (h₁ : IsZero H₁)
    (x : (P).singularHomology (C := ModuleCat ℤ) L 2) :
    middlePairCokernelEquivBoundaryHomologyOne h₁ (Submodule.Quotient.mk x) = δ₂ x := by
  simp only [middlePairCokernelEquivBoundaryHomologyOne, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-! ### The marked matrix of the pairing -/

section Matrix

variable {V : Type}

/-- Column `j` consists of the coordinates of the functional given by the
`j`th basis class in the dual basis. -/
def boundaryIntersectionMatrix (b : Basis V ℤ ↑(H₂)) : Matrix V V ℤ :=
  Matrix.of fun (i j : V) ↦ o.boundaryIntersectionForm hn hι hιf hf (b i) (b j)

/-- The row and column basis classes give the entries of the symmetric pairing. -/
theorem boundaryIntersectionMatrix_apply (b : Basis V ℤ ↑(H₂)) (i j : V) :
    o.boundaryIntersectionMatrix hn hι hιf hf b i j =
      o.boundaryIntersectionForm hn hι hιf hf (b i) (b j) := by
  simp only [boundaryIntersectionMatrix, Matrix.of_apply]

variable [Fintype V] [DecidableEq V]

private theorem boundaryIntersectionMatrix_eq_toMatrix (b : Basis V ℤ ↑(H₂)) :
    o.boundaryIntersectionMatrix hn hι hιf hf b =
      LinearMap.toMatrix b b.dualBasis (o.boundaryIntersectionForm hn hι hιf hf) := by
  ext i j
  rw [boundaryIntersectionMatrix_apply, LinearMap.toMatrix_apply, Basis.dualBasis_repr,
    o.boundaryIntersectionForm_comm hn hι hιf hf]

omit [Fintype V] [DecidableEq V] in
/-- The matrix in the marked basis is symmetric. -/
theorem boundaryIntersectionMatrix_isSymm (b : Basis V ℤ ↑(H₂)) :
    (o.boundaryIntersectionMatrix hn hι hιf hf b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, boundaryIntersectionMatrix_apply]
  exact o.boundaryIntersectionForm_comm hn hι hιf hf _ _

local notation "Q(" basis ")" => (o.boundaryIntersectionMatrix hn hι hιf hf basis)

/-- The absolute coordinates in the marked basis and the relative coordinates in
its Kronecker dual basis intertwine the actual pair map with matrix multiplication. -/
theorem boundaryIntersectionMatrix_mulVecLin_comp (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) :
    (Q(b)).mulVecLin ∘ₗ b.equivFun.toLinearMap =
      ((o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁).trans
        b.dualBasis.equivFun).toLinearMap ∘ₗ (j₂).hom := by
  rw [← Matrix.toLin'_apply', boundaryIntersectionMatrix_eq_toMatrix,
    LinearMap.toLin'_toMatrix_comp_equivFun]
  ext x i
  exact congrFun (congrArg b.dualBasis.equivFun
    (o.relativeMiddleHomologyEquivDual_singularHomologyπ hn hι hιf hf hF h₁ x).symm) i

/-- Boundary inclusion followed by marked coordinates identifies the second
boundary homology with the kernel of the intersection matrix. -/
def boundaryHomologyTwoEquivMatrixKernel (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) :
    B₂ ≃ₗ[ℤ] (Q(b)).mulVecLin.ker :=
  let e := (o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁).trans b.dualBasis.equivFun
  let h := o.boundaryIntersectionMatrix_mulVecLin_comp hn hι hιf hf hF b h₁
  (o.boundaryHomologyTwoEquivKernel hn hι hιf hf hF h₁).trans
    (b.equivFun.ofSubmodules _ _
      ((j₂).hom.map_ker_eq_ker_of_comp_eq b.equivFun.surjective e.injective h))

/-- The first boundary homology is the matrix cokernel, with the equivalence in
the direction induced by the connecting morphism. -/
def matrixCokernelEquivBoundaryHomologyOne (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) :
    ((V → ℤ) ⧸ (Q(b)).mulVecLin.range) ≃ₗ[ℤ] B₁ :=
  let e := (o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁).trans b.dualBasis.equivFun
  let h := o.boundaryIntersectionMatrix_mulVecLin_comp hn hι hιf hf hF b h₁
  (Submodule.Quotient.equiv _ _ e
    ((j₂).hom.map_range_eq_range_of_comp_eq b.equivFun.surjective h)).symm.trans
      (middlePairCokernelEquivBoundaryHomologyOne h₁)

/-- In marked coordinates the second boundary homology map is still boundary inclusion. -/
theorem boundaryHomologyTwoEquivMatrixKernel_apply (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) (x : B₂) :
    (o.boundaryHomologyTwoEquivMatrixKernel hn hι hιf hf hF b h₁ x : V → ℤ) =
      b.equivFun (i₂ x) := by
  rw [boundaryHomologyTwoEquivMatrixKernel]
  let e := (o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁).trans b.dualBasis.equivFun
  let h := o.boundaryIntersectionMatrix_mulVecLin_comp hn hι hιf hf hF b h₁
  let a := o.boundaryHomologyTwoEquivKernel hn hι hιf hf hF h₁ x
  exact (b.equivFun.ofSubmodules_apply
    ((j₂).hom.map_ker_eq_ker_of_comp_eq b.equivFun.surjective e.injective h) a).trans
    (congrArg (fun y : H₂ ↦ b.equivFun y)
      (o.boundaryHomologyTwoEquivKernel_apply hn hι hιf hf hF h₁ x))

/-- A class of relative homology maps to its actual boundary after passage to the
matrix cokernel in the marked dual coordinates. -/
theorem matrixCokernelEquivBoundaryHomologyOne_mk (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁)
    (x : (P).singularHomology (C := ModuleCat ℤ) L 2) :
    o.matrixCokernelEquivBoundaryHomologyOne hn hι hιf hf hF b h₁
      (Submodule.Quotient.mk (b.dualBasis.equivFun
        (o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁ x))) = δ₂ x := by
  let e := (o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁).trans b.dualBasis.equivFun
  let h := o.boundaryIntersectionMatrix_mulVecLin_comp hn hι hιf hf hF b h₁
  let q := Submodule.Quotient.equiv _ _ e
    ((j₂).hom.map_range_eq_range_of_comp_eq b.equivFun.surjective h)
  change middlePairCokernelEquivBoundaryHomologyOne h₁
    (q.symm (Submodule.Quotient.mk (e x))) = _
  have hq : q (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := by
    dsimp only [q]
    rw [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
    rfl
  rw [← hq, q.symm_apply_apply]
  exact middlePairCokernelEquivBoundaryHomologyOne_mk h₁ x

include hF in
/-- The determinant gives the order of the first boundary homology
(`Nat.card` records zero for infinite groups). -/
theorem natCard_boundaryHomologyOne (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) :
    Nat.card B₁ = (Q(b)).det.natAbs :=
  (Nat.card_congr
    (o.matrixCokernelEquivBoundaryHomologyOne hn hι hιf hf hF b h₁).symm.toEquiv).trans
      (Q(b)).natCard_quotient_range_mulVecLin_eq_natAbs_det

include hF in
/-- A nonsingular intersection matrix gives finite first boundary homology. -/
theorem finite_boundaryHomologyOne (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) (hQ : (Q(b)).det ≠ 0) : Finite B₁ :=
  Nat.finite_of_card_ne_zero
    (by rw [o.natCard_boundaryHomologyOne hn hι hιf hf hF b h₁]; exact Int.natAbs_ne_zero.mpr hQ)

include hF in
/-- A nonsingular intersection matrix forces the second boundary homology to vanish. -/
theorem isZero_boundaryHomologyTwo (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) (hQ : (Q(b)).det ≠ 0) : IsZero B₂ := by
  have hk : (Q(b)).mulVecLin.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero hQ)
  have : Subsingleton (Q(b)).mulVecLin.ker := by rw [hk]; infer_instance
  have := (o.boundaryHomologyTwoEquivMatrixKernel hn hι hιf hf hF b h₁).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

include hF in
/-- A unimodular intersection matrix forces both middle boundary homology groups to vanish. -/
theorem isZero_boundaryHomology_of_isUnit_det (b : Basis V ℤ ↑(H₂)) (h₁ : IsZero H₁) (hQ : IsUnit (Q(b)).det) :
    IsZero B₁ ∧ IsZero B₂ := by
  have hc : Nat.card B₁ = 1 :=
    (o.natCard_boundaryHomologyOne hn hι hιf hf hF b h₁).trans
      (Int.isUnit_iff_natAbs_eq.mp hQ)
  have : Subsingleton B₁ := (Nat.card_eq_one_iff_unique.mp hc).1
  exact ⟨ModuleCat.isZero_of_subsingleton _, o.isZero_boundaryHomologyTwo hn hι hιf hf hF b h₁
    hQ.ne_zero⟩

variable {V' : Type} [Fintype V'] [DecidableEq V']

private theorem boundaryIntersectionMatrix_eq_gram {I : Type} [Fintype I] [DecidableEq I]
    (d : Basis I ℤ ↑(H₂)) :
    o.boundaryIntersectionMatrix hn hι hιf hf d =
      LinearMap.toMatrix₂ d d (o.boundaryIntersectionForm hn hι hιf hf) := by
  ext i j
  rw [boundaryIntersectionMatrix_apply, LinearMap.toMatrix₂_apply]

omit [DecidableEq V] [Fintype V'] [DecidableEq V'] in
/-- If the columns of the change matrix are the new basis vectors in the old coordinates, the
new intersection matrix is obtained by integral congruence. -/
theorem boundaryIntersectionMatrix_eq_transpose_mul (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) :
    o.boundaryIntersectionMatrix hn hι hιf hf c = (b.toMatrix c).transpose * Q(b) * b.toMatrix c := by
  classical
  let : Fintype V' := Fintype.ofEquiv V (b.indexEquiv c)
  simp only [boundaryIntersectionMatrix_eq_gram]
  exact (LinearMap.toMatrix₂_mul_basis_toMatrix b b c c
    (o.boundaryIntersectionForm hn hι hιf hf)).symm

/-- Change of the marked basis acts by the absolute coordinate change on the source and
by the dual coordinate change on the target of the intersection matrix. -/
theorem boundaryIntersectionMatrix_changeBasis (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) :
    (o.boundaryIntersectionMatrix hn hι hιf hf c).mulVecLin ∘ₗ
      (b.equivFun.symm.trans c.equivFun).toLinearMap =
        (b.dualBasis.equivFun.symm.trans c.dualBasis.equivFun).toLinearMap ∘ₗ (Q(b)).mulVecLin := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := b.equivFun.surjective x
  let a := o.boundaryIntersectionForm hn hι hιf hf
  have hb := LinearMap.congr_fun (LinearMap.toLin'_toMatrix_comp_equivFun b b.dualBasis a) y
  have hc := LinearMap.congr_fun (LinearMap.toLin'_toMatrix_comp_equivFun c c.dualBasis a) y
  simp only [Matrix.toLin'_apply', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply] at hb hc ⊢
  rw [LinearEquiv.symm_apply_apply, boundaryIntersectionMatrix_eq_toMatrix,
    boundaryIntersectionMatrix_eq_toMatrix]
  change (LinearMap.toMatrix c c.dualBasis a).mulVecLin (c.equivFun y) =
    c.dualBasis.equivFun (b.dualBasis.equivFun.symm
      ((LinearMap.toMatrix b b.dualBasis a).mulVecLin (b.equivFun y)))
  rw [hc, hb, LinearEquiv.symm_apply_apply]

/-- The change of marked basis preserves the matrix cokernel, including its order when finite. -/
def boundaryIntersectionMatrixCokernelChangeBasis (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) :
    ((V → ℤ) ⧸ (Q(b)).mulVecLin.range) ≃ₗ[ℤ]
      ((V' → ℤ) ⧸ (o.boundaryIntersectionMatrix hn hι hιf hf c).mulVecLin.range) :=
  let e := b.equivFun.symm.trans c.equivFun
  let d := b.dualBasis.equivFun.symm.trans c.dualBasis.equivFun
  Submodule.Quotient.equiv _ _ d
    ((Q(b)).mulVecLin.map_range_eq_range_of_comp_eq e.surjective
      (o.boundaryIntersectionMatrix_changeBasis hn hι hιf hf b c))

/-- The change of marked basis identifies the matrix kernels. -/
def boundaryIntersectionMatrixKernelChangeBasis (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) :
    (Q(b)).mulVecLin.ker ≃ₗ[ℤ] (o.boundaryIntersectionMatrix hn hι hιf hf c).mulVecLin.ker :=
  let e := b.equivFun.symm.trans c.equivFun
  let d := b.dualBasis.equivFun.symm.trans c.dualBasis.equivFun
  e.ofSubmodules _ _
    ((Q(b)).mulVecLin.map_ker_eq_ker_of_comp_eq e.surjective d.injective
      (o.boundaryIntersectionMatrix_changeBasis hn hι hιf hf b c))

/-- On a new kernel vector the inverse coordinate change multiplies by the matrix
whose columns are the new basis vectors in the old coordinates. -/
theorem boundaryIntersectionMatrixKernelChangeBasis_symm_apply (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂))
    (x : (o.boundaryIntersectionMatrix hn hι hιf hf c).mulVecLin.ker) :
    ((o.boundaryIntersectionMatrixKernelChangeBasis hn hι hιf hf b c).symm x : V → ℤ) =
      (b.toMatrix c).mulVecLin x := by
  rw [boundaryIntersectionMatrixKernelChangeBasis, LinearEquiv.ofSubmodules_symm_apply]
  let y := c.equivFun.symm (x : V' → ℤ)
  change b.equivFun y = _
  have hM : LinearMap.toMatrix c b (LinearMap.id : H₂ →ₗ[ℤ] H₂) = b.toMatrix c := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  have h := LinearMap.toMatrix_mulVec_repr c b (LinearMap.id : H₂ →ₗ[ℤ] H₂) y
  rw [hM] at h
  change (b.toMatrix c).mulVecLin (c.equivFun y) = b.equivFun y at h
  rw [show c.equivFun y = x from c.equivFun.apply_symm_apply x] at h
  exact h.symm

/-- A cokernel class in the old dual coordinates maps to its class after multiplication by
the transpose of the basis change matrix. -/
theorem boundaryIntersectionMatrixCokernelChangeBasis_mk (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) (v : V → ℤ) :
    o.boundaryIntersectionMatrixCokernelChangeBasis hn hι hιf hf b c (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((b.toMatrix c).transpose.mulVecLin v) := by
  rw [boundaryIntersectionMatrixCokernelChangeBasis, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply]
  let a := b.dualBasis.equivFun.symm v
  change Submodule.Quotient.mk (c.dualBasis.equivFun a) = _
  have hM : LinearMap.toMatrix b.dualBasis c.dualBasis
      (LinearMap.id : (H₂ →ₗ[ℤ] ℤ) →ₗ[ℤ] (H₂ →ₗ[ℤ] ℤ)) = (b.toMatrix c).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.id_apply, Basis.dualBasis_repr,
      Matrix.transpose_apply, Basis.toMatrix_apply]
    exact Basis.dualBasis_apply b j (c i)
  have h := LinearMap.toMatrix_mulVec_repr b.dualBasis c.dualBasis
    (LinearMap.id : (H₂ →ₗ[ℤ] ℤ) →ₗ[ℤ] (H₂ →ₗ[ℤ] ℤ)) a
  rw [hM] at h
  change (b.toMatrix c).transpose.mulVecLin (b.dualBasis.equivFun a) = c.dualBasis.equivFun a at h
  rw [show b.dualBasis.equivFun a = v from b.dualBasis.equivFun.apply_symm_apply v] at h
  rw [h]

/-- The kernel change of coordinates agrees with the inclusion of the same boundary class. -/
theorem boundaryIntersectionMatrixKernelChangeBasis_apply (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) (h₁ : IsZero H₁) (x : B₂) :
    o.boundaryIntersectionMatrixKernelChangeBasis hn hι hιf hf b c
      (o.boundaryHomologyTwoEquivMatrixKernel hn hι hιf hf hF b h₁ x) =
        o.boundaryHomologyTwoEquivMatrixKernel hn hι hιf hf hF c h₁ x := by
  apply Subtype.ext
  rw [boundaryIntersectionMatrixKernelChangeBasis]
  refine ((b.equivFun.symm.trans c.equivFun).ofSubmodules_apply _ _).trans ?_
  change c.equivFun (b.equivFun.symm
    ((o.boundaryHomologyTwoEquivMatrixKernel hn hι hιf hf hF b h₁ x).val)) = _
  let y : H₂ := i₂ x
  have hb : (o.boundaryHomologyTwoEquivMatrixKernel hn hι hιf hf hF b h₁ x).val = b.equivFun y :=
    o.boundaryHomologyTwoEquivMatrixKernel_apply hn hι hιf hf hF b h₁ x
  have hc : (o.boundaryHomologyTwoEquivMatrixKernel hn hι hιf hf hF c h₁ x).val = c.equivFun y :=
    o.boundaryHomologyTwoEquivMatrixKernel_apply hn hι hιf hf hF c h₁ x
  exact (congrArg (fun v ↦ c.equivFun (b.equivFun.symm v)) hb).trans
    ((congrArg c.equivFun (b.equivFun.symm_apply_apply y)).trans hc.symm)

/-- The cokernel change of coordinates carries each relative class to the same boundary class. -/
theorem matrixCokernelEquivBoundaryHomologyOne_changeBasis (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) (h₁ : IsZero H₁)
    (x : ((V → ℤ) ⧸ (Q(b)).mulVecLin.range)) :
    o.matrixCokernelEquivBoundaryHomologyOne hn hι hιf hf hF c h₁
      (o.boundaryIntersectionMatrixCokernelChangeBasis hn hι hιf hf b c x) =
        o.matrixCokernelEquivBoundaryHomologyOne hn hι hιf hf hF b h₁ x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let e := (o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁).trans b.dualBasis.equivFun
  obtain ⟨y, rfl⟩ := e.surjective v
  rw [boundaryIntersectionMatrixCokernelChangeBasis, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply]
  change o.matrixCokernelEquivBoundaryHomologyOne hn hι hιf hf hF c h₁
    (Submodule.Quotient.mk (c.dualBasis.equivFun (b.dualBasis.equivFun.symm
      (b.dualBasis.equivFun (o.relativeMiddleHomologyEquivDual hn hι hιf hf hF h₁ y))))) = _
  rw [LinearEquiv.symm_apply_apply,
    o.matrixCokernelEquivBoundaryHomologyOne_mk hn hι hιf hf hF c h₁ y]
  exact (o.matrixCokernelEquivBoundaryHomologyOne_mk hn hι hιf hf hF b h₁ y).symm

/-- The signed determinant of the integral intersection matrix is independent of the marked
basis. This includes degenerate forms and the empty basis. -/
theorem det_boundaryIntersectionMatrix_changeBasis (b : Basis V ℤ ↑(H₂)) (c : Basis V' ℤ ↑(H₂)) :
    (o.boundaryIntersectionMatrix hn hι hιf hf c).det = (Q(b)).det := by
  let e := b.indexEquiv c
  let d := b.reindex e
  have hMatrix : Q(d) = (Q(b)).submatrix e.symm e.symm := by
    ext i j
    simp only [boundaryIntersectionMatrix_apply, Matrix.submatrix_apply, d, Basis.reindex_apply]
  have hdet : (Q(d)).det = (Q(b)).det := by
    rw [hMatrix, Matrix.det_submatrix_equiv_self]
  have hu : IsUnit (d.toMatrix c).det := by
    simpa only [Basis.det_apply] using d.isUnit_det c
  rw [← hdet, o.boundaryIntersectionMatrix_eq_transpose_mul hn hι hιf hf d c,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_eq_one_or hu with h | h <;> rw [h] <;> simp

end Matrix

/-! ### Homology of a connected boundary -/

private def boundaryHomeomorph : N ≃ₜ (Subtype fun x : X ↦ x ∉ range ι) :=
  hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
    (show range f = (range ι)ᶜ from by rw [hιf, compl_compl]))

/-- The zeroth integral homology of the connected boundary is infinite cyclic. -/
def boundaryHomologyZeroEquivInt [ConnectedSpace N] : (pairSubspaceHomology P 0) ≃ₗ[ℤ] ℤ := by
  have : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace F N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have : PathConnectedSpace (P).snd := (boundaryHomeomorph hιf hf).pathConnectedSpace
  exact (asIso ((P).snd.singularHomology₀ε L)).toLinearEquiv.trans (ULift.moduleEquiv (R := ℤ))

/-- The third integral homology of the connected boundary is infinite cyclic, by
boundary Poincaré duality using the boundary of the relative fundamental class. -/
def boundaryHomologyThreeEquivInt [ConnectedSpace N] : (pairSubspaceHomology P 3) ≃ₗ[ℤ] ℤ := by
  let e := boundaryHomologyZeroEquivInt (F := F) hιf hf
  let kronecker := LinearEquiv.ofBijective ((P).snd.singularKronecker (R := L) (M := L) ℤ 0)
    ((P).snd.singularKronecker_bijective_zero (R := L) (M := L) ℤ)
  let h0 := kronecker ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    e.arrowCongr (ULift.moduleEquiv (R := ℤ)) ≪≫ₗ LinearMap.ringLmapEquivSelf ℤ ℤ ℤ
  let cap := (P).snd.singularCapAddHom ℤ (ρ_ L).inv (ρ_ L).hom (by rfl : 0 + 3 = 3)
    ((P).singularHomologyδ L 4 3 rfl (o.fundamentalClassRel hn hι hιf hf))
  have hcap : Function.Bijective cap :=
    o.bijective_singularCapAddHom_singularHomologyδ_fundamentalClassRel hn hι hιf hf L hF
      (r := 3) rfl 0 3 rfl
  exact ((AddEquiv.ofBijective cap hcap).toIntLinearEquiv.symm).trans h0

omit [CompactSpace X] [TopologicalSpace M] [T2Space M] in
include hιf hf hF in
/-- Above dimension three the integral boundary homology vanishes. -/
theorem isZero_boundaryHomology_of_lt {k : ℕ} (hk : 3 < k) : IsZero ((pairSubspaceHomology P k)) := by
  let : ChartedSpace F (Subtype fun x : X ↦ x ∉ range ι) := (boundaryHomeomorph hιf hf).chartedSpace
  exact isZero_singularHomology_of_lt L (M := (Subtype fun x : X ↦ x ∉ range ι))
    (show finrank ℝ F = 3 by omega) hk

include hF in
/-- A connected boundary of a four-manifold with vanishing first homology and a unimodular
intersection matrix has the integral homology of the three-sphere. -/
theorem boundary_integralHomologySphere [ConnectedSpace N]
    {V : Type} [Fintype V] [DecidableEq V] (b : Basis V ℤ H₂) (h₁ : IsZero H₁)
    (hQ : IsUnit (o.boundaryIntersectionMatrix hn hι hιf hf b).det) :
    Nonempty ((pairSubspaceHomology P 0) ≃ₗ[ℤ] ℤ) ∧ Nonempty ((pairSubspaceHomology P 3) ≃ₗ[ℤ] ℤ) ∧
      ∀ k : ℕ, k ≠ 0 → k ≠ 3 → IsZero ((pairSubspaceHomology P k)) := by
  refine ⟨⟨boundaryHomologyZeroEquivInt (F := F) hιf hf⟩,
    ⟨o.boundaryHomologyThreeEquivInt hn hι hιf hf hF⟩, ?_⟩
  obtain ⟨hB₁, hB₂⟩ := o.isZero_boundaryHomology_of_isUnit_det hn hι hιf hf hF b h₁ hQ
  intro k hk₀ hk₃
  rcases lt_or_ge 3 k with hk | hk
  · exact isZero_boundaryHomology_of_lt hιf hf hF hk
  interval_cases k
  · exact (hk₀ rfl).elim
  · exact hB₁
  · exact hB₂
  · exact (hk₃ rfl).elim

end TauCeti.HomologicalOrientation
