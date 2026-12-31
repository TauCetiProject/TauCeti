/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.EquivariantCohomology.TorusBorel
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated.Map
import TauCeti.AlgebraicTopology.Cohomology.Relative.SurjectiveRestriction
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Cohomology.TorusBorel.BettiNumber
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Topology.FiberBundle.Associated.TrivialAction

/-!
# Restriction in the equivariant cohomology of formal torus spaces

For a topological group `G` acting on a space `X`, write `H_G^*(X)` for the cohomology of the Borel
construction `EG ×_G X`. An inclusion `A ⊆ B` of invariant subsets of `X` gives a pair of Borel
constructions, whose relative cohomology is `H_G^*(B, A)`. If `H_G^*(X) → H_G^*(A)` is surjective,
then so is `H_G^*(B) → H_G^*(A)` for every invariant `B ⊇ A`, and the long exact sequence of the
pair breaks up into short exact sequences

`0 → H_G^m(B, A) → H_G^m(B) → H_G^m(A) → 0`.

For the torus `T = (S¹)^ι` and a field `k`, this file gives a criterion for the surjectivity.
Suppose that the homology of `A` is finite-dimensional, and that every class of `A` is the
restriction of a class of `ET ×_T M` along `v ↦ [p, v]`. This holds, for instance, if `M` is
equivariantly formal and `H^*(M; k) → H^*(A; k)` is surjective. Then `A` is equivariantly formal and
`H_T^*(M; k) → H_T^*(A; k)` is surjective. Indeed the lifts to `ET ×_T M` of a basis of `H^*(A; k)`
restrict to Leray–Hirsch classes of `ET ×_T A`, and the restriction map is linear over the
cohomology of the base. The Leray–Hirsch theorem is applied at a finite stage of the Borel
construction, whose base is compact.

The Betti numbers of an equivariantly formal `A` are those of `BT × A`, namely
`dim H_T^m(A; k) = ∑_{i + q = m} bᵢ(BT; k) b_q(A; k)`.

## Main definitions

* `TauCeti.borelInclusion`: the map `EG ×_G A → EG ×_G X` for an invariant subset `A` of `X`.
* `TauCeti.borelPair`: the pair `(EG ×_G B, EG ×_G A)` for invariant subsets `A ⊆ B`.

## Main results

* `TauCeti.shortExact_singularCohomology_borelPair`: the short exact sequences of the pair.
* `TauCeti.EquivariantCohomology.surjective_singularCohomologyMap_totalSpaceMap`: the criterion for
  surjectivity of restriction in the equivariant cohomology of torus spaces.
* `TauCeti.EquivariantCohomology.bettiNumber_borelConstruction_eq_sum`: the Betti numbers of the
  Borel construction of an equivariantly formal torus space.
* `TauCeti.EquivariantCohomology.bettiNumber_milnorClassifyingSpace_prod`: those of `BT × A`.

## References

* A. Borel et al., *Seminar on transformation groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Metric Module
open TauCeti.AssociatedBundle TauCeti.ComplexProjectiveSpace

universe w v u

namespace TauCeti

/-! ### The pair of Borel constructions -/

section Pair

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A B : SubMulAction G X}

variable (A) in
/-- The map of Borel constructions `EG ×_G A → EG ×_G X`, `[p, v] ↦ [p, v]`, of an invariant subset
`A` of a `G`-space `X`. The pullback along it is restriction `H_G^*(X) → H_G^*(A)`. -/
abbrev borelInclusion : TopCat.of (BorelConstruction G A) ⟶ TopCat.of (BorelConstruction G X) :=
  TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) A.subtype,
    continuous_totalSpaceMap A.subtype continuous_subtypeVal⟩

/-- The **pair of Borel constructions** `(EG ×_G B, EG ×_G A)` of invariant subsets `A ⊆ B` of a
`G`-space. Its relative cohomology is the relative equivariant cohomology `H_G^*(B, A)`. -/
abbrev borelPair (hAB : A ≤ B) : TopPair.{u} :=
  TopPair.of (A := TopCat.of (BorelConstruction G A)) (X := TopCat.of (BorelConstruction G B))
    (TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) (SubMulAction.inclusionOfLE hAB),
      continuous_totalSpaceMap _ (SubMulAction.continuous_inclusionOfLE hAB)⟩)
    (isEmbedding_totalSpaceMap _ (by
      rw [SubMulAction.coe_inclusionOfLE]; exact Topology.IsEmbedding.inclusion hAB))

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {N : C}

/-- If restriction from a `G`-space `X` to an invariant subset `A` is surjective in equivariant
cohomology, then so is restriction to `A` from every invariant subset `B` containing `A`. -/
theorem surjective_singularCohomologyMap_borelPair_map (hAB : A ≤ B) {m : ℕ}
    (h : Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := N)
      (borelInclusion A) m)) :
    Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := N)
      (borelPair hAB).map m) := by
  have hcomp : borelInclusion A = (borelPair hAB).map ≫ borelInclusion B :=
    TopCat.ext fun z ↦ (congrArg (fun f ↦ totalSpaceMap f z)
      (SubMulAction.subtype_comp_inclusionOfLE hAB).symm).trans (totalSpaceMap_comp _ _ z)
  rw [hcomp, TopCat.singularCohomologyMap_comp] at h
  exact Function.Surjective.of_comp h

/-- **Splitting the equivariant exact sequence of a pair.** Let `A ⊆ B` be invariant subsets of a
`G`-space `X`. If restriction from `X` to `A` is surjective in equivariant cohomology in every
degree at most `m`, then `0 → H_G^m(B, A) → H_G^m(B) → H_G^m(A) → 0` is exact. -/
theorem shortExact_singularCohomology_borelPair (hAB : A ≤ B) {m : ℕ}
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := N)
      (borelInclusion A) d)) :
    (ShortComplex.mk ((borelPair hAB).singularCohomologyπ R k N m)
      (TopCat.singularCohomologyMap (borelPair hAB).map m)
      ((borelPair hAB).singularCohomologyπ_comp_singularCohomologyMap R k N m)).ShortExact :=
  (borelPair hAB).shortExact_singularCohomology_of_surjective R k N
    (surjective_singularCohomologyMap_borelPair_map hAB (h m le_rfl)) fun d hd ↦
      surjective_singularCohomologyMap_borelPair_map hAB (h d (by omega))

end Pair

/-! ### Torus spaces -/

namespace EquivariantCohomology

/-- Spaces have the same Betti number over a field in a degree in which a map between them is an
isomorphism on cohomology. -/
private theorem bettiNumber_eq_of_isIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (k : Type u) [Field k] (f : C(X, Y)) (m : ℕ)
    (_ : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) m)) : bettiNumber k Y m = bettiNumber k X m := by
  rw [← finrank_singularCohomology_eq_bettiNumber, ← finrank_singularCohomology_eq_bettiNumber]
  exact (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom f) m)).toLinearEquiv.finrank_eq

variable {ι : Type u} [Finite ι]
  {M : Type u} [TopologicalSpace M] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {A : Type u} [TopologicalSpace A] [MulAction (ι → sphere (0 : ℂ) 1) A]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) A]
  {k : Type u} [Field k] {m : ℕ}
  (hA : ∀ d ≤ m, Module.Finite k
    (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj (TopCat.of A)))
  (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)))

omit [Finite ι] in
/-- If the classes of `A` extend to the Borel construction of `M` along `v ↦ [p, j v]`, then they
extend to the Borel construction of `A`: the map factors through the fibre inclusion of `A`. -/
theorem surjective_singularCohomologyMap_fiberInclusion_of_comp (j : A →[ι → sphere (0 : ℂ) 1] M)
    (hj : Continuous j)
    (h : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom
        ((fiberInclusion (ι → sphere (0 : ℂ) 1) M p).comp ⟨j, hj⟩)) m)) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) A p)) m) := by
  have hcomp : (fiberInclusion (ι → sphere (0 : ℂ) 1) M p).comp ⟨j, hj⟩ =
      ContinuousMap.comp ⟨totalSpaceMap j, continuous_totalSpaceMap j hj⟩
        (fiberInclusion (ι → sphere (0 : ℂ) 1) A p) := ContinuousMap.ext fun v ↦ by simp
  rw [hcomp, TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp] at h
  exact Function.Surjective.of_comp h

include hA

/-- **Restriction to an equivariant subspace is surjective when its classes extend.** Let
`j : A → M` be a continuous equivariant map of torus spaces, and let `k` be a field over which the
homology of `A` is finite-dimensional in degrees up to `m`. If every class of `A` of degree at most
`m` is the restriction along `v ↦ [p, j v]` of a class of `ET ×_T M`, then
`H_T^m(M; k) → H_T^m(A; k)` is surjective. For instance this holds when `M` is equivariantly formal
and `H^*(M; k) → H^*(A; k)` is surjective. -/
theorem surjective_singularCohomologyMap_totalSpaceMap (j : A →[ι → sphere (0 : ℂ) 1] M)
    (hj : Continuous j)
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) (TopCat.ofHom
        ((fiberInclusion (ι → sphere (0 : ℂ) 1) M p).comp ⟨j, hj⟩)) d)) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom
        ⟨totalSpaceMap (P := MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) j,
          continuous_totalSpaceMap j hj⟩) m) := by
  -- Compare with the stage `n = m`, whose base is compact.
  obtain ⟨x⟩ : Nonempty (ι → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :=
    ⟨fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let J := TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι m)) j,
    continuous_totalSpaceMap j hj⟩
  have hstage : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) J m) := by
    refine AssociatedBundle.surjective_singularCohomologyMap_totalSpaceMap hA
      ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι m)).symm x) j hj
      fun d hd ↦ ?_
    have hd' := h d hd
    rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp,
      singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined p _),
      ← torusBorelToMilnor_comp_torusBorelFiberInclusion x, TopCat.ofHom_comp,
      TopCat.singularCohomologyMap_comp, Category.assoc] at hd'
    rw [← torusBorelFiberInclusion_eq_fiberInclusion, TopCat.ofHom_comp,
      TopCat.singularCohomologyMap_comp]
    exact Function.Surjective.of_comp hd'
  have hnat : J ≫ TopCat.ofHom (torusBorelToMilnor ι m M) =
      TopCat.ofHom (torusBorelToMilnor ι m A) ≫ TopCat.ofHom
        ⟨totalSpaceMap (P := MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) j,
          continuous_totalSpaceMap j hj⟩ :=
    TopCat.ext fun z ↦ torusBorelToMilnor_totalSpaceMap j z
  have hM := isIso_singularCohomologyMap_torusBorelToMilnor ι M k k (ModuleCat.of k k)
    (n := m) (m := m) (by omega)
  have hA' := isIso_singularCohomologyMap_torusBorelToMilnor ι A k k (ModuleCat.of k k)
    (n := m) (m := m) (by omega)
  have key := congrArg (fun f ↦ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) f m) hnat
  simp only [TopCat.singularCohomologyMap_comp] at key
  rw [← ModuleCat.epi_iff_surjective] at hstage ⊢
  rw [← epi_comp_iff_of_isIso _ (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom (torusBorelToMilnor ι m A)) m), ← key]
  infer_instance

/-- **The Betti numbers of the Borel construction of an equivariantly formal torus space.** Let `A`
be a torus space whose homology over the field `k` is finite-dimensional in degrees up to `m`, and
suppose that restriction `H_T^d(A; k) → Hᵈ(A; k)` to a fibre is surjective for `d ≤ m`. Then
`dim H_T^m(A; k) = ∑_{i + q = m} bᵢ(BT) b_q(A)`. -/
theorem bettiNumber_borelConstruction_eq_sum
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k)
      (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) A p)) d)) :
    bettiNumber k (BorelConstruction (ι → sphere (0 : ℂ) 1) A) m =
      ∑ x ∈ Finset.antidiagonal m,
        bettiNumber k (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)) x.1 *
          bettiNumber k A x.2 := by
  -- Compare with the stage `n = m`, whose base is compact.
  obtain ⟨x⟩ : Nonempty (ι → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :=
    ⟨fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hB (d : ℕ) (hd : d ≤ m) :
      bettiNumber k (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)) d =
        bettiNumber k (ι → ComplexProjectiveSpace m) d :=
    bettiNumber_eq_of_isIso k _ d ((isNConnected_torusModelClassifyingMap ι m
      ).isIso_singularCohomologyMap k k (ModuleCat.of k k) (by omega))
  refine Eq.trans ?_ (Finset.sum_congr rfl fun y hy ↦ congrArg (· * bettiNumber k A y.2)
    (hB y.1 (by have := Finset.mem_antidiagonal.1 hy; omega)).symm)
  rw [bettiNumber_eq_of_isIso k _ m (isIso_singularCohomologyMap_torusBorelToMilnor ι A k k
    (ModuleCat.of k k) (n := m) (by omega))]
  refine AssociatedBundle.bettiNumber_totalSpace_eq_sum_of_surjective hA
    ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι m)).symm x)
    (fun d _ ↦ finite_singularHomology_of_finiteCWType _ (ModuleCat.of k k) d) fun d hd ↦ ?_
  rw [← torusBorelFiberInclusion_eq_fiberInclusion]
  exact (surjective_singularCohomologyMap_fiberInclusion_iff (by omega) p x).1 (h d hd)

/-- The Borel construction of a torus space whose homology over the field `k` is finite-dimensional
in degrees up to `m` has finite-dimensional homology in degree `m`. -/
theorem finite_singularHomology_borelConstruction :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (ModuleCat.of k k)).obj
      (TopCat.of (BorelConstruction (ι → sphere (0 : ℂ) 1) A))) := by
  have := isIso_singularCohomologyMap_torusBorelToMilnor ι A k k (ModuleCat.of k k)
    (n := m) (m := m) (by omega)
  have := (TopCat.finite_singularCohomology_iff (k := k) _ m).2
    (finite_singularHomology_torusBorel (ι := ι) k m hA)
  exact (TopCat.finite_singularCohomology_iff (k := k) _ m).1 (Module.Finite.equiv
    (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (torusBorelToMilnor ι m A)) m)).toLinearEquiv.symm)

omit [MulAction (ι → sphere (0 : ℂ) 1) A] [ContinuousSMul (ι → sphere (0 : ℂ) 1) A] in
/-- **The Betti numbers of `BT × A`**: for a space `A` whose homology over the field `k` is
finite-dimensional in degrees up to `m`, `bₘ(BT × A) = ∑_{i + q = m} bᵢ(BT) b_q(A)`. -/
theorem bettiNumber_milnorClassifyingSpace_prod :
    bettiNumber k (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × A) m =
      ∑ x ∈ Finset.antidiagonal m,
        bettiNumber k (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)) x.1 *
          bettiNumber k A x.2 := by
  -- `BT × A` is the Borel construction of `A` with the trivial action of the torus.
  let _ : MulAction (ι → sphere (0 : ℂ) 1) A :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have hT (t : ι → sphere (0 : ℂ) 1) (x : A) : t • x = x := rfl
  have : ContinuousSMul (ι → sphere (0 : ℂ) 1) A := ⟨continuous_snd⟩
  let e := prodHomeomorphOfTrivial (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) hT
  obtain ⟨p⟩ : Nonempty (TotalSpace (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1))) := inferInstance
  rw [← e.toHomotopyEquiv.bettiNumber_eq k]
  refine bettiNumber_borelConstruction_eq_sum hA p fun d _ y ↦ ?_
  -- The projection `[q, v] ↦ v` splits the fibre inclusion.
  let s : C(BorelConstruction (ι → sphere (0 : ℂ) 1) A, A) :=
    ContinuousMap.snd.comp e.toContinuousMap
  have hs : s.comp (fiberInclusion (ι → sphere (0 : ℂ) 1) A p) = ContinuousMap.id A :=
    ContinuousMap.ext fun v ↦ (congrArg (fun z ↦ (e z).2) (fiberInclusion_apply p v)).trans
      (congrArg Prod.snd (prodHomeomorphOfTrivial_mk hT p.snd v))
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom s) d y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp, hs,
    TopCat.ofHom_id, TopCat.singularCohomologyMap_id, ModuleCat.id_apply]

end EquivariantCohomology

end TauCeti
