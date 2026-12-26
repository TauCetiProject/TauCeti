/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Equivariant
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Flag
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
public import TauCeti.Data.Finset.Sort

/-!
# Projections of partial flag varieties of the general linear group

For two nested coordinate flags, the inclusion of their stabilizers gives a morphism of
homogeneous quotients. Under the orbit isomorphisms
`TauCeti.GeneralLinear.fppfHomogeneousQuotientIsoFlagScheme`, this morphism forgets the
extra steps of the finer flag. Keeping just one step gives the projection to the corresponding
Grassmannian. Both identifications hold over any commutative ring.

For the standard parabolics of `GL_(n+1)`, increasing the label from `J` to `K` removes the
dimensions `a + 1` with `a ∈ K ∖ J`. Over an algebraically closed field these forgetful maps
exhaust the equivariant morphisms, by the classification in `TauCeti.GeneralLinear` given by
`isModHom_iff_exists_subset_eq_fppfHomogeneousQuotientSchemeMap_standardWeight`.

## References

* M. Brion, *Lectures on the geometry of flag varieties*, §1.2.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 5.22.
-/

public section

open CategoryTheory AlgebraicGeometry CommHopfAlgCat MonoidalCategory

namespace TauCeti.GeneralLinear

open TauCeti.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R] {N m p : ℕ} (S : Fin m → Finset (Fin N)) (hS : Monotone S)

/-- Forgetting steps in the orbit of a coordinate flag gives the orbit of the subflag. -/
@[reassoc (attr := simp)]
theorem flagOrbitPoints_comp_flagSchemeForget {e : Fin p → Fin m} (he : Monotone e) :
    flagOrbitPoints R S hS ≫ ((CommAlgCat.pointsSheafFunctor R).map
        (flagSchemeForget R (Fin N → R) (fun i ↦ (S i)ᶜ.card) he)).hom =
      flagOrbitPoints R (S ∘ e) (hS.comp he) := by
  ext A ⟨g⟩
  -- On affine points the sheaf map postcomposes with the forgetful morphism.
  refine ULift.ext (flagSchemeHomEquiv.injective
    ((flagSchemeHomEquiv_comp_flagSchemeForget he
      ((flagOrbitPoints R S hS).app A (ULift.up g)).down).trans ?_))
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [GrassmannianFlag.restrict_val]
  exact (flagSchemeHomEquiv_flagOrbitPoints_app R S hS A g (e i)).trans
    (flagSchemeHomEquiv_flagOrbitPoints_app R (S ∘ e) (hS.comp he) A g i).symm

/-- Projecting the orbit of a flag to one step gives the Grassmannian orbit of that step. -/
@[reassoc (attr := simp)]
theorem flagOrbitPoints_comp_flagSchemeπ (l : Fin m) :
    flagOrbitPoints R S hS ≫ ((CommAlgCat.pointsSheafFunctor R).map
        (Over.homMk (flagSchemeπ R (Fin N → R) (fun i ↦ (S i)ᶜ.card) l)
          (flagSchemeπ_toSpec _ _ _ _))).hom =
      grassmannianOrbitPoints R (S l) := by
  ext A ⟨g⟩
  -- The underlying scheme morphism of the composite is postcomposition with the projection.
  refine ULift.ext (Over.OverMorphism.ext
    ((toSchemeHom_flagSchemeHomEquiv_apply
      ((flagOrbitPoints R S hS).app A (ULift.up g)).down l).symm.trans ?_))
  exact (congrArg Module.Grassmannian.toSchemeHom
    (flagSchemeHomEquiv_flagOrbitPoints_app R S hS A g l)).trans
    (grassmannianOrbitPoints_app_apply R (S l) A g).symm

variable {α β : Type*} [LinearOrder α] [LinearOrder β] (w : Fin N → α)
  (hw : ∀ i j, w i < w j ↔ ∃ l, i ∉ S l ∧ j ∈ S l) (v : Fin N → β)

/-- For the stabilizers of two coordinate flags related by a monotone reindexing, the
projection on homogeneous quotients is the forgetful morphism of flag schemes. -/
theorem fppfHomogeneousQuotientSchemeMap_eq_flagSchemeForget
    {e : Fin p → Fin m} (he : Monotone e) (T : Fin p → Finset (Fin N))
    (hv : ∀ i j, v i < v j ↔ ∃ l, i ∉ T l ∧ j ∈ T l) (h : S ∘ e = T)
    (hle : weightParabolicDefiningHopfIdeal R v ≤ weightParabolicDefiningHopfIdeal R w) :
    fppfHomogeneousQuotientSchemeMap _ hle (fppfHomogeneousQuotientIsoFlagScheme R S hS w hw)
        (fppfHomogeneousQuotientIsoFlagScheme R T (h ▸ hS.comp he) v hv) =
      flagSchemeForget R (Fin N → R) (fun i ↦ (S i)ᶜ.card) he ≫
        eqToHom (congrArg (fun U ↦ flagScheme R (Fin N → R) fun i ↦ (U i)ᶜ.card) h) := by
  subst T
  rw [eqToHom_refl, Category.comp_id, eq_comm, fppfHomogeneousQuotientSchemeMap_eq_iff]
  simp

/-- For the stabilizer of a coordinate flag and that of its step at `l`, the projection on
homogeneous quotients is the `l`th Grassmannian projection. -/
theorem fppfHomogeneousQuotientSchemeMap_eq_flagSchemeπ (l : Fin m)
    (hv : ∀ i j, v i < v j ↔ i ∉ S l ∧ j ∈ S l)
    (hle : weightParabolicDefiningHopfIdeal R v ≤ weightParabolicDefiningHopfIdeal R w) :
    fppfHomogeneousQuotientSchemeMap _ hle (fppfHomogeneousQuotientIsoFlagScheme R S hS w hw)
        (fppfHomogeneousQuotientIsoGrassmannian R (S l) v hv) =
      Over.homMk (flagSchemeπ R (Fin N → R) (fun i ↦ (S i)ᶜ.card) l)
        (flagSchemeπ_toSpec _ _ _ _) := by
  rw [eq_comm, fppfHomogeneousQuotientSchemeMap_eq_iff]
  simp

section Standard

variable {n : ℕ} {J K : Finset (Fin n)}

/-- **Projection between standard partial flags.** For `J ⊆ K`, the projection
`GL_(n+1)/P_J ⟶ GL_(n+1)/P_K` retains just the steps indexed by `Kᶜ` in the enumeration
of `Jᶜ`. The final identification matches the two enumerations of their quotient ranks. -/
theorem fppfHomogeneousQuotientSchemeMap_standardWeight_eq_flagSchemeForget (h : J ⊆ K) :
    fppfHomogeneousQuotientSchemeMap _
        (weightParabolicDefiningHopfIdeal_standardWeight_antitone R h)
        (fppfHomogeneousQuotientStandardWeightIsoFlagScheme R J)
        (fppfHomogeneousQuotientStandardWeightIsoFlagScheme R K) =
      flagSchemeForget R (Fin (n + 1) → R)
          (fun l : Fin Jᶜ.card ↦ (Finset.Iic (Jᶜ.orderEmbOfFin rfl l).castSucc)ᶜ.card)
          (Finset.orderEmbOfFinSubset (Finset.compl_subset_compl.mpr h) rfl rfl).monotone ≫
        eqToHom (by simp [Function.comp_def]) := by
  -- Identify the standard and coordinate flag presentations via their forward maps.
  have hflag (L : Finset (Fin n)) :
      fppfHomogeneousQuotientStandardWeightIsoFlagScheme R L =
        fppfHomogeneousQuotientIsoFlagScheme R _
          (fun _ _ h' ↦ Finset.Iic_subset_Iic.mpr
            (Fin.castSucc_le_castSucc_iff.mpr ((Lᶜ.orderEmbOfFin rfl).monotone h')))
          _ (standardWeight_lt_iff_exists_orderEmbOfFin L) := by
    apply Iso.ext
    erw [fppfHomogeneousQuotientStandardWeightIsoFlagScheme_hom,
      fppfHomogeneousQuotientIsoFlagScheme_hom]
  rw [hflag J, hflag K]
  refine fppfHomogeneousQuotientSchemeMap_eq_flagSchemeForget R _ _ _ _ _ _ _ _ ?_ _
  funext i
  simp

private theorem schemeMap_eq_flagSchemeπ_of_ranks (l : Fin m)
    (hv : ∀ i j, v i < v j ↔ i ∉ S l ∧ j ∈ S l)
    (hle : weightParabolicDefiningHopfIdeal R v ≤ weightParabolicDefiningHopfIdeal R w)
    (q : Fin m → ℕ) (hq : (fun i ↦ (S i)ᶜ.card) = q) :
    fppfHomogeneousQuotientSchemeMap _ hle
        (fppfHomogeneousQuotientIsoFlagScheme R S hS w hw ≪≫
          eqToIso (congrArg (fun r ↦ CommAlgCat.pointsSheaf (flagScheme R (Fin N → R) r)) hq))
        (fppfHomogeneousQuotientIsoGrassmannian R (S l) v hv ≪≫
          eqToIso (congrArg (fun r ↦ CommAlgCat.pointsSheaf
            (Over.mk (Module.Grassmannian.toSpec R (Fin N → R) r))) (congrFun hq l))) =
      Over.homMk (flagSchemeπ R (Fin N → R) q l) (flagSchemeπ_toSpec _ _ _ _) := by
  subst q
  simpa using fppfHomogeneousQuotientSchemeMap_eq_flagSchemeπ R S hS w hw v l hv hle

/-- **Full flags to Grassmannians.** The quotient projection for the maximal parabolic
omitting `a` selects the submodule of rank `a + 1`, of quotient rank `n - a`. -/
@[simp]
theorem fppfHomogeneousQuotientSchemeMap_standardWeight_empty_eq_flagSchemeπ (a : Fin n) :
    fppfHomogeneousQuotientSchemeMap _
        (weightParabolicDefiningHopfIdeal_standardWeight_antitone R (Finset.empty_subset _))
        (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme R n)
        (fppfHomogeneousQuotientStandardWeightIsoGrassmannian R a) =
      Over.homMk (flagSchemeπ R (Fin (n + 1) → R) (fun i : Fin n ↦ n - i) a)
        (flagSchemeπ_toSpec _ _ _ _) := by
  have hmap := schemeMap_eq_flagSchemeπ_of_ranks R (fun i : Fin n ↦ Finset.Iic i.castSucc)
    (fun _ _ h ↦ Finset.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr h))
    _ standardWeight_empty_lt_iff_exists_mem_Iic _ a (standardWeight_compl_singleton_lt_iff a)
    (weightParabolicDefiningHopfIdeal_standardWeight_antitone R (Finset.empty_subset _))
    (fun i ↦ n - i) (funext fun i ↦ by simp [Finset.card_compl, Fin.card_Iic])
  -- Compare forward maps after transporting the ranks on both sides of the projection.
  rw [eq_comm, fppfHomogeneousQuotientSchemeMap_eq_iff] at hmap ⊢
  simp only [Iso.trans_hom, eqToIso.hom] at hmap
  erw [fppfHomogeneousQuotientIsoFlagScheme_hom, fppfHomogeneousQuotientIsoGrassmannian_hom] at hmap
  rw [fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme_hom,
    fppfHomogeneousQuotientStandardWeightIsoGrassmannian_hom]
  exact hmap

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] ModObj.regular

/-- **Equivariant morphisms of standard partial flag schemes are forgetful.** For the actions
induced by the coordinate flags, a morphism is equivariant exactly when the target dimensions
are among the source dimensions and it retains those steps. -/
theorem isModHom_iff_exists_subset_eq_flagSchemeForget
    (f : flagScheme k (Fin (n + 1) → k)
          (fun l : Fin Jᶜ.card ↦ (Finset.Iic (Jᶜ.orderEmbOfFin rfl l).castSucc)ᶜ.card) ⟶
        flagScheme k (Fin (n + 1) → k)
          (fun l : Fin Kᶜ.card ↦ (Finset.Iic (Kᶜ.orderEmbOfFin rfl l).castSucc)ᶜ.card)) :
    let := representedQuotientModObj _ _ (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k J)
    let := representedQuotientModObj _ _ (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k K)
    IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
        (Spec (CommRingCat.of k))) f ↔
      ∃ h : J ⊆ K, f =
        flagSchemeForget k (Fin (n + 1) → k)
            (fun l : Fin Jᶜ.card ↦ (Finset.Iic (Jᶜ.orderEmbOfFin rfl l).castSucc)ᶜ.card)
            (Finset.orderEmbOfFinSubset (Finset.compl_subset_compl.mpr h) rfl rfl).monotone ≫
          eqToHom (by simp [Function.comp_def]) := by
  intro _ _
  have := isModHom_representedQuotientProjection _ _
    (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k J)
  have := isModHom_representedQuotientProjection _ _
    (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k K)
  rw [isModHom_iff_exists_subset_eq_fppfHomogeneousQuotientSchemeMap_standardWeight
    (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k J)
    (fppfHomogeneousQuotientStandardWeightIsoFlagScheme k K)]
  exact exists_congr fun h ↦ by
    rw [fppfHomogeneousQuotientSchemeMap_standardWeight_eq_flagSchemeForget k h]

/-- **The unique equivariant map from full flags to the Grassmannian of subspaces of
dimension `a + 1` is the projection to that step.** In dimension three these are the
projections of an incident line and plane onto the line and onto the plane. -/
theorem isModHom_iff_eq_flagSchemeπ (a : Fin n)
    (f : flagScheme k (Fin (n + 1) → k) (fun i : Fin n ↦ n - i) ⟶
      Over.mk (Module.Grassmannian.toSpec k (Fin (n + 1) → k) (n - a))) :
    let := representedQuotientModObj _ _
      (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme k n)
    let := representedQuotientModObj _ _
      (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k a)
    IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k (n + 1)))).asOver
        (Spec (CommRingCat.of k))) f ↔
      f = Over.homMk (flagSchemeπ k (Fin (n + 1) → k) (fun i : Fin n ↦ n - i) a)
        (flagSchemeπ_toSpec _ _ _ _) := by
  intro _ _
  have := isModHom_representedQuotientProjection _ _
    (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme k n)
  have := isModHom_representedQuotientProjection _ _
    (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k a)
  rw [isModHom_iff_exists_subset_eq_fppfHomogeneousQuotientSchemeMap_standardWeight
      (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme k n)
      (fppfHomogeneousQuotientStandardWeightIsoGrassmannian k a),
    ← fppfHomogeneousQuotientSchemeMap_standardWeight_empty_eq_flagSchemeπ]
  exact ⟨fun ⟨_, hf⟩ ↦ hf, fun hf ↦ ⟨Finset.empty_subset _, hf⟩⟩

end Standard

end TauCeti.GeneralLinear
