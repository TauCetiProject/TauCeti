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
  (`Representation.homologyMap_complZeroPairChains_map_eq_id`). An element `g` acts on
  `H_i(V, V ∖ 0; o_V^∨)` through the pair by the sign of the determinant of `σ g`
  (`Representation.singularHomologyMap_complZeroPairAction_map_eq_sign_det_smul`), and through
  the coefficients by the same sign (`Representation.dual_baseChange_orientation_eq_sign_det_smul`),
  so by its square `1`. This holds also when `g` reverses the orientation of `V`: the dual
  coefficient compensates.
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
theorem homologyMap_complZeroPairChains_map_eq_id (g : G) (i : ℕ) :
    HomologicalComplex.homologyMap ((σ.complZeroPairChains k).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g) i = 𝟙 _ := by
  set ε : ℤ := (SignType.sign (LinearMap.det (σ g)) : ℤ) with hε_def
  -- `σ g` is invertible, so its determinant is nonzero and `ε = ±1`.
  have hε : ε * ε = 1 := by
    have hdet : LinearMap.det (σ g) ≠ 0 :=
      (LinearMap.isUnit_det _ ((Group.isUnit g).map σ)).ne_zero
    have hpos : 0 < LinearMap.det (σ g) * LinearMap.det (σ g) := mul_self_pos.2 hdet
    rw [← SignType.coe_mul, ← sign_mul, sign_pos hpos, SignType.coe_one]
  have hg : (σ.dualOrientationLine k).map (X := SingleObj.star _) (Y := SingleObj.star _) g =
      ε • 𝟙 _ := ModuleCat.hom_ext <| by
    rw [dualOrientationLine_map, dual_baseChange_orientation_eq_sign_det_smul,
      ModuleCat.hom_zsmul, ModuleCat.hom_id, ← hε_def]
    -- The sides differ only in the module they act on: the value `(σ.dualOrientationLine k).obj _`
    -- is `ModuleCat.of k (Dual k _)`, whose carrier and module structure are by definition those
    -- of the dual line, so the two identities `LinearMap.id` and the two `ℤ`-actions agree.
    rfl
  have hP : HomologicalComplex.homologyMap (TopPair.singularChainComplexMap
      (σ.complZeroPairAction.map (X := SingleObj.star _) (Y := SingleObj.star _) g)
        ((σ.dualOrientationLine k).obj (SingleObj.star _))) i = ε • 𝟙 _ :=
    singularHomologyMap_complZeroPairAction_map_eq_sign_det_smul _ σ g i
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

/-- The identification of the homology of the local chains with the local homology is the
transport along the equality of complexes `TopPair.diagonalChainAction_obj_eq`. -/
theorem complZeroPairChainsHomologyIso_hom (i : ℕ) :
    (complZeroPairChainsHomologyIso σ k i).hom =
      eqToHom (congrArg (fun K ↦ HomologicalComplex.homology K i)
        (TopPair.diagonalChainAction_obj_eq _ _)) :=
  (rfl)

variable {k} [Finite G] (hG : IsUnit (Nat.card G : k))

include hG in
/-- **The inclusion of the invariant local chains is an isomorphism on homology**, in every degree
`i`, when `G` is finite of order a unit of `k`: averaging over `G` retracts the chains onto the
invariant chains, and `G` acts trivially on homology
(`Representation.homologyMap_complZeroPairChains_map_eq_id`). -/
theorem isIso_homologyMap_limit_π_complZeroPairChains (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (limit.π (σ.complZeroPairChains k) (SingleObj.star _)) i) := by
  let := Fintype.ofFinite G
  exact SingleObj.isIso_map_limit_π_of_map_eq_id (by rwa [← Nat.card_eq_fintype_card])
    (HomologicalComplex.homologyFunctor _ _ i) fun g ↦
      homologyMap_complZeroPairChains_map_eq_id σ k g i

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

/-- The identification of the homology of the invariant local chains in the dimension with the
top local homology is induced by the inclusion of the invariant chains. -/
@[reassoc]
theorem limitComplZeroPairChainsHomologyIso_hom :
    (limitComplZeroPairChainsHomologyIso σ hG).hom =
      HomologicalComplex.homologyMap (limit.π (σ.complZeroPairChains k) (SingleObj.star _))
        (finrank ℝ V) ≫ (complZeroPairChainsHomologyIso σ k _).hom :=
  (rfl)

end Representation
