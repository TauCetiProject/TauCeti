/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EulerCharacteristic
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents
public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.LocalCoefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coinvariants

/-!
# The column `p = 0` of the Serre spectral sequence as monodromy coinvariants

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a path-connected CW complex, with a point `b`.
The fundamental group `π₁(C, b)` acts on the homology `Hq(p⁻¹(b); R)` of the fibre over `b` by
transport along loops, the monodromy of the local system of fibre homology
(`TauCeti.TopCat.serreFiberLocalSystemOn`). This file identifies the column `p = 0` of the second
page of the Serre spectral sequence of `p` with the coinvariants of this action,

`E²_{0,q} ≅ Hq(p⁻¹(b); R)_{π₁(C, b)}`

(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`), the classical reading of
`E²_{0,q} = H₀(C; Hq(F))` over a connected base. It is the composite of the identification of the
column with zeroth homology with local coefficients
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`), which is relative to the
empty base of the complex, and the computation of zeroth homology with local coefficients of a
path-connected space as monodromy coinvariants
(`TauCeti.LocalCoefficientSystem.twistedHomology₀IsoCoinvariants`).

On the first page, the column is the fibre homology over the `0`-skeleton,
`E¹_{0,q} = Hq(p⁻¹(X⁰); R)`. The map from it to the coinvariants
(`TauCeti.TopCat.serreZeroChainsToCoinvariants`), through which the identification is induced
(`TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom`), sends the
class of a fibre homology class `a` over a point `y` of the `0`-skeleton to the coinvariant class of
its transport `τ_γ a` along any path `γ` from `y` to `b` in `C`
(`TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants`). The
input is the cellular–singular comparison in degree zero on the class of a coefficient
(`TauCeti.ιTwistedHomology₀_comp_twistedCellularSingularHomologyIso_hom`).

In the row `q = 0` the monodromy is a permutation action. A loop at `b` in `C` sends the class of
a point `e₀` of the fibre in `H₀(p⁻¹(b); R)` to the class of the end point of a lift of the loop
starting at `e₀` (`TauCeti.TopCat.monodromyRepresentation_serreFiberLocalSystemOn_zero_apply`), so
the augmentation is invariant
(`TauCeti.TopCat.singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn`). When
every point of the fibre over `b` is joined to a fixed one by a path of `p⁻¹(C)`, the action is
transitive on the classes of the points, and the augmentation identifies the coinvariants with `R`
(`TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv`): then `E²_{0,0} ≅ R`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoOfJoinedIn`), although `H₀` of the fibre
can be much larger.

## Main definitions

* `TauCeti.TopCat.serreZeroChainsToCoinvariants`: the map `Hq(p⁻¹(X⁰); R) ⟶ Hq(p⁻¹(b); R)_{π₁}`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`: `E²_{0,q}` is the module of
  coinvariants of the monodromy action on the fibre homology over `b`.
* `TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv`: the coinvariants of `H₀(p⁻¹(b); R)` are
  `R` when the fibre over `b` lies in one path component of `p⁻¹(C)`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoOfJoinedIn`: in that case `E²_{0,0} ≅ R`.

## Main results

* `TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants`: a fibre
  homology class over a point of the `0`-skeleton goes to the coinvariant class of its transport to
  `b`.
* `TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom`: the
  identification of `E²_{0,q}` with the coinvariants is induced by this map on the first page.
* `TauCeti.TopCat.monodromyRepresentation_serreFiberLocalSystemOn_zero_apply`: a loop sends the
  class of a point of the fibre to the class of the end of a lift of the loop.
* `TauCeti.TopCat.singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn`: the
  augmentation of `H₀(p⁻¹(b); R)` is invariant under the monodromy.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H (zeroth homology with local coefficients as coinvariants).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (C : Set B) [CWComplex C]
  [PathConnectedSpace C] (R : Type u) [CommRing R] (hp : serreFibrations p) (b : C) (q : ℕ)

/-- The map from the fibre homology over the `0`-skeleton of a path-connected CW complex `C`, the
column `E¹_{0,q} = Hq(p⁻¹(X⁰); R)` of the first page of the Serre spectral sequence, to the
coinvariants of the monodromy action of `π₁(C, b)` on the fibre homology over `b`. It sends the
class of a fibre homology class over a point of the `0`-skeleton to the coinvariant class of its
transport to `b`
(`TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants`). -/
def serreZeroChainsToCoinvariants :
    (preimageSkeletonPair p C 0).singularHomology (ModuleCat.of R R) q ⟶
      ModuleCat.of R (LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn C R hp q) b).Coinvariants :=
  (serreZeroChainsIso C R hp q).hom ≫
    cokernel.π (twistedCellularDifferential.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0) ≫
    (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp q)).inv ≫
    (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp q) 0).hom ≫
    (twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).inv ≫
    (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q)
      b).hom

/-- **A fibre homology class over the `0`-skeleton goes to the coinvariant class of its
transport.** For a point `y` of the `0`-skeleton of `C` and a path `γ` from `y` to `b` in `C`, the
map `TauCeti.TopCat.serreZeroChainsToCoinvariants` sends the class in `Hq(p⁻¹(X⁰); R)` of a
fibre homology class `a` over `y` to the coinvariant class of the transport of `a` along `γ`. -/
@[reassoc]
theorem fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants
    (y : skeletonObj C 1)
    (γ : Path (Set.inclusion (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y) b) :
    fiberHomologyToPreimageSkeletonZero p C R q y.property ≫
        serreZeroChainsToCoinvariants C R hp b q =
      fiberHomologyTransport hp (ModuleCat.of R R) q (γ.map continuous_subtypeVal) ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
          (FundamentalGroupoid.mk (b : B))).inv ≫ ModuleCat.ofHom (Representation.Coinvariants.mk
            (LocalCoefficientSystem.monodromyRepresentation
              (serreFiberLocalSystemOn C R hp q) b)) := by
  -- The cellular–singular comparison in degree zero sends the class of a fibre homology class over
  -- `y` to its class with local coefficients, whose coinvariant class is that of its transport.
  have key := ιTwistedHomology₀_comp_twistedCellularSingularHomologyIso_hom C
    (serreFiberLocalSystemOn C R hp q) y =≫
      ((twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).inv ≫
        (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q)
          b).hom)
  simp only [Category.assoc] at key
  have hπ : LocalCoefficientSystem.ιTwistedHomology₀ (serreFiberLocalSystemOn C R hp q)
        (Set.inclusion (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y) ≫
        (complexBasePair C).twistedHomologyπ (serreFiberLocalSystemOn C R hp q) 0 ≫
        (twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).inv ≫
        (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q)
          b).hom =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (FundamentalGroupoid.mk (y : B))).hom ≫
        fiberHomologyTransport hp (ModuleCat.of R R) q (γ.map continuous_subtypeVal) ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
          (FundamentalGroupoid.mk (b : B))).inv ≫ ModuleCat.ofHom (Representation.Coinvariants.mk
            (LocalCoefficientSystem.monodromyRepresentation
              (serreFiberLocalSystemOn C R hp q) b)) := by
    rw [← twistedHomologyIsoComplexBasePair_hom, Iso.hom_inv_id_assoc]
    refine (LocalCoefficientSystem.ιTwistedHomology₀_isoCoinvariants_hom_of_path
      (serreFiberLocalSystemOn C R hp q) b _ γ).trans ?_
    -- On the class of a path, the restriction of the local system of fibre homology to `C` acts
    -- by transport along the image of the path in `B` (`LocalCoefficientSystem.pullback_obj_map`).
    exact (congrArg (· ≫ _) (serreFiberLocalSystem_map_mk hp (ModuleCat.of R R) q
      (b₀ := FundamentalGroupoid.mk (y : B)) (b₁ := FundamentalGroupoid.mk (b : B))
      (γ.map continuous_subtypeVal))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  rw [serreZeroChainsToCoinvariants,
    fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom_assoc,
    fiberHomologyToTwistedZeroChains_def]
  -- The cellular chain group in degree zero is the relative homology of `skeletonPair C 0` only up
  -- to unfolding, so the composites are matched by unification.
  erw [Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (key.trans hπ)).trans ?_
  exact Iso.inv_hom_id_assoc _ _

/-- **The column `p = 0` of the second page of the Serre spectral sequence is the module of
monodromy coinvariants.** For a Serre fibration `p : E ⟶ B` and a path-connected CW complex
`C ⊆ B` with a point `b`, the object `E²_{0,q}` of the second page (numbered `3`) of the Serre
spectral sequence over `C`, at `pq = (a, b')` with `b' = -1` and `a + b' = -q`, is the module of
coinvariants `Hq(p⁻¹(b); R)_{π₁(C, b)}` of the action of the fundamental group by transport. It is
induced by `TauCeti.TopCat.serreZeroChainsToCoinvariants` on the first page
(`TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom`). -/
def serreSpectralSequenceSecondPageXZeroIsoCoinvariants (pq : ℤ × ℤ) (hb : pq.2 = -1)
    (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p R).page 3).X pq ≅
      ModuleCat.of R (LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn C R hp q) b).Coinvariants :=
  serreSpectralSequenceSecondPageXZeroIsoTwistedHomology C R hp q pq hb ha ≪≫
    (twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).symm ≪≫
    LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q) b

/-- Under `TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`, the projection of
the first page onto the second is the map `TauCeti.TopCat.serreZeroChainsToCoinvariants` from the
fibre homology over the `0`-skeleton to the monodromy coinvariants. -/
@[reassoc]
lemma homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom (pq : ℤ × ℤ)
    (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p R).page 2).homologyπ pq ≫
        ((serreSpectralSequence C p R).iso 2 3 pq rfl le_rfl).hom ≫
        (serreSpectralSequenceSecondPageXZeroIsoCoinvariants C R hp b q pq hb ha).hom =
      ((serreSpectralSequence C p R).page 2).iCycles pq ≫
        (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton p) pq pq.2 (pq.2 + 1) rfl rfl _ rfl q ha).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) q)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair 0 pq.2 (by lia))) ≫
        serreZeroChainsToCoinvariants C R hp b q := by
  rw [serreSpectralSequenceSecondPageXZeroIsoCoinvariants, Iso.trans_hom, Iso.trans_hom,
    homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom_assoc,
    Iso.symm_hom, serreZeroChainsToCoinvariants]

/-! ### The row `q = 0` -/

section RowZero

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (C : Set B) (R : Type u) [CommRing R]
  (hp : serreFibrations p)

/-- **The monodromy on the classes of the points of the fibre.** Let `δ` be a loop at `b` in
`C ⊆ B`, and `γ` a path of `E` lifting it, from a point `e₀` to a point `e₁` of the fibre over `b`.
Then the monodromy action of the class of `δ` on `H₀(p⁻¹(b); R)` sends the class of `e₀` to the
class of `e₁`. -/
theorem monodromyRepresentation_serreFiberLocalSystemOn_zero_apply {b : C} (δ : Path b b)
    {e₀ e₁ : p.fiber b} (γ : Path e₀.val e₁.val) (hγ : ∀ t, p (γ t) = δ t) (r : R) :
    LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e₁).hom r) := by
  -- The local system `serreFiberLocalSystemOn` restricts the local system of fibre homology along
  -- the inclusion of `C`, so the class of `δ` acts by transport along its image in `B`.
  have h := (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv_hom_id_assoc
    (fiberHomologyTransport hp (ModuleCat.of R R) 0 (δ.map continuous_subtypeVal) ≫
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv)
  rw [← serreFiberLocalSystem_map_mk hp (ModuleCat.of R R) 0 (b₀ := .mk (b : B))
    (b₁ := .mk (b : B))] at h
  have h' := congrArg (· ≫ (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv)
    (singularHomology₀Section_comp_fiberHomologyTransport hp (ModuleCat.of R R)
      (δ.map continuous_subtypeVal) γ hγ e₀.property e₁.property)
  simp only [Category.assoc, ← h] at h'
  exact ConcreteCategory.congr_hom h' r

/-- **The monodromy permutes the classes of the points of the fibre.** Every element of
`π₁(C, b)` sends the class in `H₀(p⁻¹(b); R)` of a point of the fibre to the class of another
point, the end of a lift of a loop representing it. -/
theorem exists_monodromyRepresentation_serreFiberLocalSystemOn_zero_apply {b : C}
    (g : FundamentalGroup (_root_.TopCat.of C) b) (e₀ : p.fiber b) :
    ∃ e₁ : p.fiber b, ∀ r : R,
      LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b g
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e₁).hom r) := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with | mk δ => ?_
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp
    ((δ.map continuous_subtypeVal).cast e₀.property rfl)
  have hΓ' (t) : p (Γ t) = δ t := congrFun hΓ t
  exact ⟨⟨Γ 1, (hΓ' 1).trans (by simp)⟩,
    monodromyRepresentation_serreFiberLocalSystemOn_zero_apply C R hp δ (e₀ := e₀)
      ⟨Γ, hΓ0, rfl⟩ hΓ'⟩

/-- **The augmentation is invariant under the monodromy.** The augmentation
`H₀(p⁻¹(b); R) → R` is unchanged by the action of `π₁(C, b)`, which permutes the classes of the
points of the fibre. -/
theorem singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn {b : C}
    (g : FundamentalGroup (_root_.TopCat.of C) b) :
    ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom ∘ₗ
        LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b g =
      ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom := by
  -- Both sides are `1` on the class of every point of the fibre.
  have h : (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv ≫
      ModuleCat.ofHom (LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn C R hp 0) b g) ≫
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R) =
      (p.fiber b).singularHomology₀ε (ModuleCat.of R R) := by
    refine singularHomology₀_hom_ext (X := p.fiber b) _ fun e₀ ↦ ?_
    obtain ⟨e₁, he₁⟩ :=
      exists_monodromyRepresentation_serreFiberLocalSystemOn_zero_apply C R hp g e₀
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    -- Read the composite elementwise; `ModuleCat.ofHom` of the monodromy is applied by unfolding,
    -- since its source is the fibre of the local system and not literally `H₀(p⁻¹(b); R)`.
    change ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom
        (LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b g
          ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
            ((singularHomology₀Section (ModuleCat.of R R) e₀).hom 1))) =
      ((p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom
        ((singularHomology₀Section (ModuleCat.of R R) e₀).hom 1)
    refine (congrArg (fun x ↦ ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0
      (.mk (b : B))).hom ≫ (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom x)
        (he₁ 1)).trans ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
    rw [singularHomology₀Section_singularHomology₀ε_apply,
      singularHomology₀Section_singularHomology₀ε_apply]
  have h' : ModuleCat.ofHom (LocalCoefficientSystem.monodromyRepresentation
      (serreFiberLocalSystemOn C R hp 0) b g) ≫
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R) =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R) :=
    (cancel_epi (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv).1
      (h.trans (Iso.inv_hom_id_assoc _ _).symm)
  exact congrArg ModuleCat.Hom.hom h'

variable {C R} in
/-- Two points of the fibre over `b` joined by a path of `p⁻¹(C)` have the same coinvariant class:
the path projects to a loop at `b` in `C`, whose class sends one to the other. -/
private theorem mk_serreFiberLocalSystemObjIso_inv_eq {b : C} {e₀ e₁ : p.fiber b}
    (h : JoinedIn (p ⁻¹' C) e₀.val e₁.val) (r : R) :
    Representation.Coinvariants.mk
        (LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b)
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₁).hom r)) =
      Representation.Coinvariants.mk
        (LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b)
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) := by
  let γ := h.somePath
  let δ : Path b b :=
    { toFun t := ⟨p (γ t), h.somePath_mem t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext ((congrArg p γ.source).trans e₀.property)
      target' := Subtype.ext ((congrArg p γ.target).trans e₁.property) }
  rw [← monodromyRepresentation_serreFiberLocalSystemOn_zero_apply C R hp δ γ (fun _ ↦ rfl) r]
  exact Representation.Coinvariants.mk_self_apply _ _ _

/-- **The coinvariants of the fibre components.** Let `e₀` be a point of the fibre of `p` over a
point `b` of `C ⊆ B`, joined to every point of this fibre by a path of `p⁻¹(C)`. Then the
augmentation identifies the module of coinvariants of the monodromy action of `π₁(C, b)` on
`H₀(p⁻¹(b); R)` with `R`: the monodromy permutes the classes of the points of the fibre, which
span `H₀(p⁻¹(b); R)`, and it permutes them transitively. This is the classical
`H₀(C; H₀(F)) ≅ R` for a fibration whose total space is path-connected. -/
noncomputable def serreFiberZeroCoinvariantsLinearEquiv {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) :
    (LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0)
      b).Coinvariants ≃ₗ[R] R :=
  .ofLinearMap
    (Representation.Coinvariants.lift _
      ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom
      (singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn C R hp))
    (Representation.Coinvariants.mk _ ∘ₗ (singularHomology₀Section (ModuleCat.of R R) e₀ ≫
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv).hom)
    (LinearMap.ext_ring (by
      -- `Representation.Coinvariants.lift` evaluates on `Representation.Coinvariants.mk` by
      -- definition (`Representation.Coinvariants.lift_mk`, which `rw` cannot match here).
      change ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom
          ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
            ((singularHomology₀Section (ModuleCat.of R R) e₀).hom 1)) = 1
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
      exact singularHomology₀Section_singularHomology₀ε_apply R (p.fiber b) (ModuleCat.of R R)
        e₀ 1))
    (by
      refine Representation.Coinvariants.hom_ext ?_
      -- On the class of a point `e`, both sides give the coinvariant class of `e₀`.
      have key : (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv ≫
          ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
            (p.fiber b).singularHomology₀ε (ModuleCat.of R R)) ≫
          (singularHomology₀Section (ModuleCat.of R R) e₀ ≫
            (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv) ≫
            ModuleCat.ofHom (Representation.Coinvariants.mk
              (LocalCoefficientSystem.monodromyRepresentation
                (serreFiberLocalSystemOn C R hp 0) b)) =
          (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv ≫
            ModuleCat.ofHom (Representation.Coinvariants.mk
              (LocalCoefficientSystem.monodromyRepresentation
                (serreFiberLocalSystemOn C R hp 0) b)) := by
        refine singularHomology₀_hom_ext (X := p.fiber b) _ fun e ↦ ?_
        simp only [Category.assoc, Iso.inv_hom_id_assoc,
          singularHomology₀Section_singularHomology₀ε_assoc]
        exact ModuleCat.hom_ext (LinearMap.ext_ring
          (mk_serreFiberLocalSystemObjIso_inv_eq hp (h e) 1).symm)
      exact congrArg ModuleCat.Hom.hom ((cancel_epi
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv).1 key))

/-- `TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv` sends the coinvariant class of a point of
the fibre on the coefficient `r` to `r`. -/
theorem serreFiberZeroCoinvariantsLinearEquiv_mk {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) (e : p.fiber b) (r : R) :
    serreFiberZeroCoinvariantsLinearEquiv C R hp e₀ h (Representation.Coinvariants.mk _
      ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e).hom r))) = r := by
  -- The equivalence is `Representation.Coinvariants.lift` of the augmentation, which evaluates on
  -- `Representation.Coinvariants.mk` by definition.
  change ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
    (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom
      ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e).hom r)) = r
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
  exact singularHomology₀Section_singularHomology₀ε_apply R (p.fiber b) (ModuleCat.of R R) e r

/-- The inverse of `TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv` sends `r` to the
coinvariant class of `e₀` on the coefficient `r`. -/
theorem serreFiberZeroCoinvariantsLinearEquiv_symm_apply {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) (r : R) :
    (serreFiberZeroCoinvariantsLinearEquiv C R hp e₀ h).symm r =
      Representation.Coinvariants.mk _
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) :=
  (LinearEquiv.symm_apply_eq _).2 (serreFiberZeroCoinvariantsLinearEquiv_mk C R hp e₀ h e₀ r).symm

variable [T2Space B] [CWComplex C] [PathConnectedSpace C]

/-- **The object `E²_{0,0}` of the Serre spectral sequence when the fibre lies in one path
component.** If a point `e₀` of the fibre over `b ∈ C` is joined to every point of this fibre by a
path of `p⁻¹(C)`, then `E²_{0,0} ≅ R`: it is the module of monodromy coinvariants
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`), which the augmentation
identifies with `R` (`TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv`). -/
noncomputable def serreSpectralSequenceSecondPageXZeroIsoOfJoinedIn {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) (pq : ℤ × ℤ) (hb : pq.2 = -1)
    (ha : pq.1 + pq.2 = 0) :
    ((serreSpectralSequence C p R).page 3).X pq ≅ ModuleCat.of R R :=
  serreSpectralSequenceSecondPageXZeroIsoCoinvariants C R hp b 0 pq hb (by simpa using ha) ≪≫
    (serreFiberZeroCoinvariantsLinearEquiv C R hp e₀ h).toModuleIso

end RowZero

end TopCat

end TauCeti
