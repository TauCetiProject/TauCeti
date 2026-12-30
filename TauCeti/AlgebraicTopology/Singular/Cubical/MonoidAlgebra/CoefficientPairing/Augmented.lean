/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.AugmentedComplex
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CochainComplex.GradedMatrix
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.CochainMap
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing.Augmentation

/-!
# Computing homology by the augmented complex of a twisting cocycle

Let `G` be a topological monoid acting on a space `Y`, and let `m` be a twisting cocycle over the
cubical chains of `G` on a finite set `P`. Chains `c x` of `Y`, one for each `x ∈ P`, with
`∂ c x = Σ_y m x y · c y`, define a pairing `Σ_x σ x ⊗ x ↦ Σ_x f_* (σ x × c x)` from the twisted
complex of `m` with coefficients in the chains of a space `X` with a right action of `G`, along a
map `f : X × Y → Z` balanced over `G` (`TauCeti.coefficientPairingCochainMap`). This file treats the
case where `X` is contractible. The augmentation of the chains of `X` is then a quasi-isomorphism of
modules over the chains of `G` (`TauCeti.isQuasiIso_cubicalChainModuleAugmentationHom`), and the
twisted complex is quasi-isomorphic to the augmented complex of `m`, the complex of free modules on
`P` with differential `x ↦ Σ_y ε(m x y) y`.

On the side of the chains, a map `q : Y → Z` constant on the orbits of `G` pushes the relation for
`∂ c x` forward to `∂ q_* c x = Σ_y ε(m x y) q_* c y`, so that `x ↦ q_* c x` is a cochain map from
the augmented complex to the chains of `Z`, an instance of the map
`TauCeti.gradedMatrixComplexToCubicalChains` out of the complex of a graded matrix. It corresponds
to the pairing along `(x, y) ↦ q y`, and is a quasi-isomorphism when the pairing along a map `f`
with `q y = g (f (x, y))`, for `g` a quasi-isomorphism on chains, is one. This replaces a complex
with coefficients in chains by a complex of finitely generated free modules, as the cellular chain
complex does.

## Main definitions

* `TauCeti.augmentedPairingCochainMap`: the map `x ↦ q_* c x` from the augmented complex.

## Main results

* `TauCeti.cubicalChainModuleDifferential_linearMap_eq_sum_augmentedMatrix_smul`: the boundary of
  the chains `q_* c x`.
* `TauCeti.toAugmentedCochainComplex_comp_augmentedPairingCochainMap`: the pairing along
  `(x, y) ↦ q y` factors through the augmented complex.
* `TauCeti.quasiIso_augmentedPairingCochainMap`: the map from the augmented complex is a
  quasi-isomorphism when the pairing is, for coefficients in the chains of a contractible space.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2, 3 and 7.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex MulOpposite

namespace TauCeti

universe u

/-! ### The map from the augmented complex of a twisting cocycle -/

section Augmented

/-- Two cochain maps to the reindexed normalized cubical chain complex agree when they give the same
elements of the cubical chain module. -/
private theorem hom_extend_normalizedCubicalChainComplex_ext {Z : Type u} [TopologicalSpace Z]
    (K : Type*) {R : Type u} [CommRing R] {A : CochainComplex (ModuleCat.{u} R) ℤ}
    {φ ψ : A ⟶ ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extend
      ComplexShape.embeddingDownNat}
    (h : ∀ {n : ℕ} {i : ℤ} (hn : ComplexShape.embeddingDownNat.f n = i) (a : A.X i),
      cubicalChainModuleLof Z K R n ((((normalizedCubicalChainComplex R).obj
          (TopCat.of Z)).extendXIso ComplexShape.embeddingDownNat hn).hom ((φ.f i).hom a)) =
        cubicalChainModuleLof Z K R n ((((normalizedCubicalChainComplex R).obj
          (TopCat.of Z)).extendXIso ComplexShape.embeddingDownNat hn).hom ((ψ.f i).hom a))) :
    φ = ψ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ModuleCat.hom_ext <| LinearMap.ext fun a ↦
      (((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extendXIso
        ComplexShape.embeddingDownNat hn).toLinearEquiv.injective <|
          cubicalChainModuleLof_injective n (h hn a)
  · exact (isZero_extend_X _ _ i fun n h ↦ hi ⟨n, h⟩).eq_of_tgt _ _

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {Y : Type*}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {Z : Type u} [TopologicalSpace Z]
  {K : Type*} {R : Type u} [CommRing R] {P : Type u} [Fintype P] {ind : P → ℤ}
  (m : TwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
    (cubicalChainGrading G R) (cubicalChainDifferential G R) P ind)
  {c : P → cubicalChainModule Y K R}
  (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-ind x))
  (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (m.toRowFinite.m x) =
    cubicalChainModuleDifferential Y K R (c x))
  {q : C(Y, Z)} (hq : ∀ (g : G) (y : Y), q (g • y) = q y)

include hc hq in
/-- **Chains solving the cocycle equation push forward to chains solving the augmented equation**:
let `Σ_y m x y · c y = ∂ c x`, and let `q : Y → Z` be constant on the orbits of `G`. Then
`∂ q_* c x = Σ_y ε(m x y) q_* c y`. -/
theorem cubicalChainModuleDifferential_linearMap_eq_sum_augmentedMatrix_smul (x : P) :
    cubicalChainModuleDifferential Z K R (cubicalChainModuleLinearMap R q (c x)) =
      ∑ y, m.augmentedMatrix (cubicalChainAugmentation G R) x y •
        cubicalChainModuleLinearMap (G' := K) R q (c y) := by
  rw [cubicalChainModuleDifferential_linearMap, ← hc, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ (fun y a ↦ a • c y) fun y ↦ zero_smul _ (c y), map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [cubicalChainModuleLinearMap_smul_of_apply_smul q hq, TwistingCocycle.toRowFinite_m,
    TwistingCocycle.augmentedMatrix_apply]

/-- **The map from the augmented complex of a twisting cocycle to cubical chains.** Let `m` be a
twisting cocycle over the chains of `G`, let the chains `c x` of a space `Y` with an action of `G`
solve its cocycle equation `Σ_y m x y · c y = ∂ c x`, and let `q : Y → Z` be constant on the orbits
of `G`. The map sends the generator `x` to `q_* c x`. -/
def augmentedPairingCochainMap :
    m.augmentedCochainComplex (cubicalChainAugmentation G R) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extend
        ComplexShape.embeddingDownNat :=
  gradedMatrixComplexToCubicalChains (K := K) _ _ _
    (c := fun x ↦ cubicalChainModuleLinearMap R q (c x))
    (fun x ↦ cubicalChainModuleLinearMap_mem q (hdeg x))
    (cubicalChainModuleDifferential_linearMap_eq_sum_augmentedMatrix_smul m hc hq)

/-- The map `augmentedPairingCochainMap` is the map from the complex of the augmented matrix given
by the push-forwards `q_* c x`. -/
theorem augmentedPairingCochainMap_def :
    augmentedPairingCochainMap m hdeg hc hq =
      gradedMatrixComplexToCubicalChains (K := K) (m.augmentedMatrix (cubicalChainAugmentation G R))
        (fun _ _ ↦ m.augmentedMatrix_degree _) (m.augmentedMatrix_mul_self _)
        (c := fun x ↦ cubicalChainModuleLinearMap R q (c x))
        (fun x ↦ cubicalChainModuleLinearMap_mem q (hdeg x))
        (cubicalChainModuleDifferential_linearMap_eq_sum_augmentedMatrix_smul m hc hq) :=
  (rfl)

/-- The map `augmentedPairingCochainMap` sends the generator `x` to the push-forward `q_* c x`. -/
theorem cubicalChainModuleLof_augmentedPairingCochainMap_f_basis {n : ℕ} {i : ℤ}
    (h : ComplexShape.embeddingDownNat.f n = i) (x : {x // -ind x = i}) :
    cubicalChainModuleLof Z K R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((augmentedPairingCochainMap m hdeg hc hq).f i).hom
            (gradedMatrixComplexBasis _ (m.augmentedMatrix (cubicalChainAugmentation G R))
              (fun _ _ ↦ m.augmentedMatrix_degree _) (m.augmentedMatrix_mul_self _) i x))) =
      cubicalChainModuleLinearMap R q (c x) :=
  cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_basis _ _ _ _ _ h x

variable {X : Type u} [TopologicalSpace X] [MulAction Gᵐᵒᵖ X] [ContinuousSMul Gᵐᵒᵖ X]

/-- **The pairing along a map forgetting the coefficients factors through the augmented complex**:
the pairing of the twisted complex with coefficients in the chains of `X` along `q ∘ pr₂` is the
augmentation of the coefficients followed by the map from the augmented complex. -/
theorem toAugmentedCochainComplex_comp_augmentedPairingCochainMap :
    m.toAugmentedCochainComplex (cubicalChainAugmentation G R)
        (cubicalChainModuleAugmentationHom X G R) ≫ augmentedPairingCochainMap m hdeg hc hq =
      (m.twistedCochainComplexIsoToRowFinite (cubicalChainModule_isDGRightModule X G R)).hom ≫
        coefficientPairingCochainMap m.toRowFinite hdeg hc (f := q.comp ContinuousMap.snd)
          fun g _ y ↦ (hq g y).symm := by
  refine hom_extend_normalizedCubicalChainComplex_ext K fun {n i} hn a ↦ ?_
  -- The augmentation of a coefficient vanishes unless the generator has the degree `i`.
  have hε (x : P) (hx : x ∉ Set.range (Subtype.val : {x // -ind x = i} → P)) :
      cubicalChainModuleAugmentation X G R ((twistedCochainComplexXEquiv m.mem_graded m.twisting
        (cubicalChainModule_isDGRightModule X G R) i a).val x) = 0 :=
    cubicalChainModuleAugmentation_eq_zero_of_mem (i := i + ind x)
      (fun h ↦ hx ⟨⟨x, by omega⟩, rfl⟩) (mem_twistedTotalGrading_iff.1
        (twistedCochainComplexXEquiv m.mem_graded m.twisting _ i a).property x)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  -- The argument of `cubicalChainModuleLof` is a normalized chain only up to unfolding
  -- `normalizedCubicalChainComplex`, which blocks rewriting inside it; the evaluation lemmas are
  -- applied as terms instead.
  calc
    _ = _ := congrArg (fun w ↦ cubicalChainModuleLof Z K R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extendXIso
        ComplexShape.embeddingDownNat hn).hom
          (((augmentedPairingCochainMap m hdeg hc hq).f i).hom w)))
      (m.toAugmentedCochainComplex_f_apply (cubicalChainAugmentation G R)
        (cubicalChainModuleAugmentationHom X G R) i a)
    _ = _ := cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_sum _ _ _ _ _ hn _
    _ = ∑ x, cubicalChainModuleAugmentation X G R
        ((twistedCochainComplexXEquiv m.mem_graded m.twisting
          (cubicalChainModule_isDGRightModule X G R) i a).val x) •
            cubicalChainModuleLinearMap (G' := K) R q (c x) :=
      Fintype.sum_of_injective _ Subtype.val_injective _ _
        (fun x hx ↦ by rw [hε x hx, zero_smul]) fun x ↦ congrArg (· • _)
          (restrictScalarsEquiv_cubicalChainModuleAugmentationHom_apply _)
    _ = coefficientPairing c (q.comp ContinuousMap.snd)
        ((Finsupp.linearEquivFunOnFinite R _ P).symm (twistedCochainComplexXEquiv m.mem_graded
          m.twisting (cubicalChainModule_isDGRightModule X G R) i a).val) := by
      rw [coefficientPairing_comp_snd, Finsupp.sum_fintype _ _ fun _ ↦ by simp]
      simp only [Finsupp.linearEquivFunOnFinite_symm_apply]
    _ = _ := congrArg (coefficientPairing c (q.comp ContinuousMap.snd))
      (m.coefficientCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_hom_f_apply
        (cubicalChainModule_isDGRightModule X G R) i a).symm
    _ = _ := (coefficientPairingCochainMap_f_apply m.toRowFinite hdeg hc _ hn _).symm

/-- **Computing the homology of `Z` by the augmented complex.** Let `X` be contractible with a right
action of `G`, and let `f : X × Y → Z'` be balanced over `G`, such that the pairing along `f` is a
quasi-isomorphism from the twisted complex with coefficients in the chains of `X` to the chains of
`Z'`. Let `g : Z' → Z` be a map inducing a quasi-isomorphism on chains with
`g (f (x, y)) = q y`. Then the map from the augmented complex to the chains of `Z` is a
quasi-isomorphism. -/
theorem quasiIso_augmentedPairingCochainMap [ContractibleSpace X] {Z' : Type u}
    [TopologicalSpace Z'] {f : C(X × Y, Z')}
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y))
    (hfq : QuasiIso (coefficientPairingCochainMap m.toRowFinite hdeg hc hf)) {g : C(Z', Z)}
    (hg : QuasiIso ((normalizedCubicalChainComplex R).map (TopCat.ofHom g)))
    (hgf : ∀ x y, g (f (x, y)) = q y) :
    QuasiIso (augmentedPairingCochainMap m hdeg hc hq) := by
  have := m.quasiIso_toAugmentedCochainComplex (cubicalChainAugmentation G R) _
    (isQuasiIso_cubicalChainModuleAugmentationHom X G R)
  have hext : QuasiIso (extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom g))
    ComplexShape.embeddingDownNat) := (quasiIso_extendMap_iff _ _).2 hg
  have hcomp : g.comp f = q.comp ContinuousMap.snd := ContinuousMap.ext fun z ↦ hgf z.1 z.2
  have key := toAugmentedCochainComplex_comp_augmentedPairingCochainMap (X := X) m hdeg hc hq
  have hpair := coefficientPairingCochainMap_comp_extendMap m.toRowFinite hdeg hc hf g
  simp only [hcomp] at hpair
  rw [← hpair] at key
  have : QuasiIso (m.toAugmentedCochainComplex (cubicalChainAugmentation G R)
      (cubicalChainModuleAugmentationHom X G R) ≫ augmentedPairingCochainMap m hdeg hc hq) := by
    rw [key]
    infer_instance
  exact quasiIso_of_comp_left (m.toAugmentedCochainComplex (cubicalChainAugmentation G R)
    (cubicalChainModuleAugmentationHom X G R)) _

end Augmented

end TauCeti
