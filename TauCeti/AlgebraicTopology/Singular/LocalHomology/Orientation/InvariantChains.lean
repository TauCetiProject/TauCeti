/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import TauCeti.Algebra.Category.ModuleCat.Invariants
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.CategoryTheory.Limits.Shapes.SingleObj

/-!
# Invariant local chains with coefficients in the dual orientation line

Let `σ` be a real representation of a group `G` on a finite-dimensional space `V` of dimension
`m`. Then `G` acts on the pair `(V, V ∖ 0)` (`Representation.complZeroPairAction`) and on the dual
`o_V^∨` of the orientation line `o_V = H_m(V, V ∖ 0; ℤ)` (`Representation.dualOrientationLine`),
hence diagonally on the relative chains `C(V, V ∖ 0; o_V^∨)`
(`Representation.complZeroPairChains`). This file computes the homology of the invariant chains
`C(V, V ∖ 0; o_V^∨)^G` when `G` is finite of order a unit of the coefficient ring `k`.

* **The action on homology is trivial**
  (`Representation.homologyMap_complZeroPairChains_map`). An element `g` acts on
  `H_i(V, V ∖ 0; o_V^∨)` through the pair by the sign of the determinant of `σ g`
  (`Representation.singularHomologyMap_complZeroPairAction_map`), and through the coefficients by
  the same sign (`Representation.dual_baseChange_orientation_eq_sign_det_smul`), so by its square
  `1`. This holds also when `g` reverses the orientation of `V`: the dual coefficient
  compensates.
* **Invariants and homology.** Averaging over `G` retracts the chains onto the invariant chains
  (`CategoryTheory.Limits.SingleObj.limRetract`), and a linear functor that trivializes an action
  sends the inclusion of its invariants to an isomorphism
  (`CategoryTheory.Limits.SingleObj.isIso_map_limit_π_of_map_eq_id`). So the inclusion of the
  invariant chains is an isomorphism on homology
  (`Representation.isIso_homologyMap_limit_π_complZeroPairChains`).
* **The homology.** The local homology of `V` at the origin vanishes outside the degree `m`
  (`TauCeti.isZero_singularHomology_complSingleton_of_ne`), so the invariant chains have homology
  only in degree `m` (`Representation.isZero_homology_limit_complZeroPairChains`), where it is
  `H_m(V, V ∖ 0; o_V^∨)` (`Representation.limitComplZeroPairChainsHomologyIso`).

With `V` the obstruction space `E_B` of a finite set `B` of charts of an implicit atlas and `G` its
isotropy group `Γ_B`, these invariant chains are Pardon's obstruction complex
(`TauCeti.ImplicitAtlas.obstructionComplex`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines)
  and Definition 4.2.4.
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe u

namespace CategoryTheory.Limits.SingleObj

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] {k : Type*}
  [CommRing k] [Linear k C] [Linear k D] {G : Type*} [Group G] [Fintype G]
  (hG : IsUnit (Fintype.card G : k)) [HasLimitsOfShape (SingleObj G) C]

include hG in
/-- **Invariants under an action that a linear functor trivializes.** Let a finite group `G`, whose
order is a unit of `k`, act on an object of a `k`-linear category. If a `k`-linear functor `F` sends
the action of every element of `G` to the identity, then `F` sends the inclusion of the invariants
to an isomorphism: its inverse is the image of the averaging retraction, since `F` sends the
averaging map `|G|⁻¹ • ∑_{g ∈ G} J.map g` to the identity. -/
theorem isIso_map_limit_π_of_map_eq_id (F : C ⥤ D) [F.Additive] [F.Linear k]
    {J : SingleObj G ⥤ C}
    (hJ : ∀ g : G, F.map (J.map (X := SingleObj.star G) (Y := SingleObj.star G) g) = 𝟙 _) :
    IsIso (F.map (limit.π J (SingleObj.star G))) := by
  refine ⟨F.map (limit.lift J (averageCone hG J)), ?_, ?_⟩
  · rw [← F.map_comp, limit_π_comp_lift_averageCone, F.map_id]
  · rw [← F.map_comp, limit.lift_π, averageCone_π_app, F.map_smul, F.map_sum]
    simp_rw [hJ]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      IsUnit.val_inv_mul, one_smul]

end CategoryTheory.Limits.SingleObj

namespace Representation

open TauCeti

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type u} [Group G] (σ : Representation ℝ G V) (k : Type u) [CommRing k]

/-- **The local chains with coefficients in the dual orientation line**: the relative chains
`C(V, V ∖ 0; o_V^∨)` of the pair `(V, V ∖ 0)` with coefficients in the dual `o_V^∨` of the
orientation line of `V`, with the diagonal action of `G` on the pair and on the coefficients. -/
abbrev complZeroPairChains : SingleObj G ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  TopPair.diagonalChainAction (σ.dualOrientationLine k) σ.complZeroPairAction

/-- **`G` acts trivially on the local homology with coefficients in the dual orientation line**:
an element `g` acts on the pair `(V, V ∖ 0)` and on the coefficients `o_V^∨` by the same sign,
that of the determinant of `σ g`, so it acts on `H_i(V, V ∖ 0; o_V^∨)` by its square `1`, in
every degree `i`. -/
theorem homologyMap_complZeroPairChains_map (g : G) (i : ℕ) :
    HomologicalComplex.homologyMap ((σ.complZeroPairChains k).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g) i = 𝟙 _ := by
  set ε : ℤ := (SignType.sign (LinearMap.det (σ g)) : ℤ)
  -- `σ g` is invertible, so its determinant is nonzero and `ε = ±1`.
  have hε : ε * ε = 1 := by
    have hdet : LinearMap.det (σ g) ≠ 0 := fun h ↦ by
      simpa [h] using congrArg LinearMap.det (map_mul σ g g⁻¹).symm
    have hpos : 0 < LinearMap.det (σ g) * LinearMap.det (σ g) := mul_self_pos.2 hdet
    rw [← SignType.coe_mul, ← sign_mul, sign_pos hpos, SignType.coe_one]
  have hg : (σ.dualOrientationLine k).map (X := SingleObj.star _) (Y := SingleObj.star _) g =
      ε • 𝟙 _ := ModuleCat.hom_ext <| by
    rw [dualOrientationLine_map, dual_baseChange_orientation_eq_sign_det_smul,
      ModuleCat.hom_zsmul, ModuleCat.hom_id]
    rfl
  have hP : HomologicalComplex.homologyMap (TopPair.singularChainComplexMap
      (σ.complZeroPairAction.map (X := SingleObj.star _) (Y := SingleObj.star _) g)
        ((σ.dualOrientationLine k).obj (SingleObj.star _))) i = ε • 𝟙 _ :=
    singularHomologyMap_complZeroPairAction_map _ σ g i
  have key := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ i)
    (TopPair.diagonalChainAction_map_comp_eqToHom_of_map_eq_zsmul
      (σ.dualOrientationLine k) (P := σ.complZeroPairAction) g ε hg)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_smul, hP, smul_smul, hε, one_smul, Category.comp_id] at key
  exact (cancel_mono _).1 (key.trans (Category.id_comp _).symm)

/-- The local chains with coefficients in the dual orientation line, as the value of the diagonal
action, have the local homology `H_i(V, V ∖ 0; o_V^∨)`. -/
def complZeroPairChainsHomologyIso (i : ℕ) :
    ((σ.complZeroPairChains k).obj (SingleObj.star _)).homology i ≅
      (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularHomology
        ((σ.dualOrientationLine k).obj (SingleObj.star _)) i :=
  eqToIso <| congrArg (fun K ↦ HomologicalComplex.homology K i)
    (TopPair.diagonalChainAction_obj_eq _ _)

variable {k} [Finite G] (hG : IsUnit (Nat.card G : k))

include hG in
/-- **The inclusion of the invariant local chains is an isomorphism on homology**, in every degree
`i`, when `G` is finite of order a unit of `k`: averaging over `G` retracts the chains onto the
invariant chains, and `G` acts trivially on homology
(`Representation.homologyMap_complZeroPairChains_map`). -/
theorem isIso_homologyMap_limit_π_complZeroPairChains (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (limit.π (σ.complZeroPairChains k) (SingleObj.star _)) i) := by
  let := Fintype.ofFinite G
  exact SingleObj.isIso_map_limit_π_of_map_eq_id (by rwa [← Nat.card_eq_fintype_card])
    (HomologicalComplex.homologyFunctor _ _ i) fun g ↦ homologyMap_complZeroPairChains_map σ k g i

include hG in
/-- **The invariant local chains have no homology outside the dimension**: for `i ≠ dim V`, the
homology `H_i` of `C(V, V ∖ 0; o_V^∨)^G` vanishes, as the local homology of `V` at the origin
does. -/
theorem isZero_homology_limit_complZeroPairChains {i : ℕ} (hi : i ≠ finrank ℝ V) :
    IsZero ((limit (σ.complZeroPairChains k)).homology i) := by
  have := isIso_homologyMap_limit_π_complZeroPairChains σ hG i
  refine IsZero.of_iso ?_ (asIso (HomologicalComplex.homologyMap (limit.π _ _) i) ≪≫
    complZeroPairChainsHomologyIso σ k i)
  exact isZero_singularHomology_complSingleton_of_ne _ (OpenPartialHomeomorph.refl _)
    (Set.mem_univ (0 : V)) rfl hi

include hG in
/-- **The homology of the invariant local chains in the dimension** `m = dim V` is the top local
homology `H_m(V, V ∖ 0; o_V^∨)`, through the inclusion of the invariant chains. -/
def limitComplZeroPairChainsHomologyIso :
    (limit (σ.complZeroPairChains k)).homology (finrank ℝ V) ≅
      (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularHomology
        ((σ.dualOrientationLine k).obj (SingleObj.star _)) (finrank ℝ V) :=
  haveI := isIso_homologyMap_limit_π_complZeroPairChains σ hG (finrank ℝ V)
  asIso (HomologicalComplex.homologyMap (limit.π (σ.complZeroPairChains k) (SingleObj.star _))
    (finrank ℝ V)) ≪≫ complZeroPairChainsHomologyIso σ k _

end Representation
