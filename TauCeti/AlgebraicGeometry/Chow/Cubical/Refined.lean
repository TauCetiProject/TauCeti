/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Complex
public import TauCeti.AlgebraicGeometry.Chow.Cubical.Connection
public import TauCeti.AlgebraicTopology.CubicalModule.Connection.Retraction
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over

/-!
# Refined cubical cycles

Let `X` be a scheme locally of finite type over a field `k`. A normalized cubical cycle on `𝔸ⁿ_X`,
one whose faces `x_i = 1` all vanish, is **refined** if its faces `x_i = 0` also vanish, except
possibly the one in the first coordinate. The refined cycles form a subcomplex of the cubical cycle
complex, on which the boundary is the single face `x_0 = 0`. So a refined cycle has boundary zero
exactly when its intersection with every face is zero as a cycle.

This file shows that the refined cycles compute the cubical higher Chow groups, integrally and over
every field. The pullbacks of cycles along the maps of cubes replacing two adjacent coordinates `x`
and `y` by `x + y - x y` are a connection on the cubical abelian group of cycles
(`Chow.cubicalCycleConnection`). The theory of cubical modules with connection then gives, without
any moving of cycles,

* a retraction `(cubicalCycleConnection k X j).refinedComplexRetraction` of the cubical cycle
  complex onto the refined subcomplex,
* a homotopy `(cubicalCycleConnection k X j).refinedComplexHomotopy` from it to the identity,
* the homotopy equivalence `(cubicalCycleConnection k X j).refinedHomotopyEquiv` between the refined
  subcomplex and the cubical cycle complex.

These are natural for flat pullback, in particular for open restriction, and for proper pushforward,
because the connection maps are.

## Main declarations

* `Chow.cubicalCycleConnection`: the connection on the cubical abelian group of cycles.
* `Chow.refinedCubicalCycleComplex`: the complex of refined cubical cycles.
* `Chow.mem_refined_cubicalCycleModule_succ_iff`: a cycle is refined exactly when all its faces
  vanish, except possibly the face at `0` in the first coordinate.
* `Chow.exists_forall_cubicalFace_eq_zero_and_boundary_eq_sub`: every normalized cycle of positive
  cube degree with boundary zero is homologous to a cycle all of whose faces vanish.
* `Chow.cubicalCycleConnection_conn_cubicalCycleModulePullback` and
  `Chow.cubicalCycleConnection_conn_cubicalCycleModuleMap`: flat pullback and proper pushforward
  commute with the connections.
* `Chow.cubicalCycleModulePullback_comp_refinedComplexRetraction` and
  `Chow.cubicalCycleModuleMap_comp_refinedComplexRetraction`: they commute with the retractions.
* `Chow.cubicalCycleModulePullback_comp_refinedComplexHomotopy_hom` and
  `Chow.cubicalCycleModuleMap_comp_refinedComplexHomotopy_hom`: they commute with the homotopies.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  Definition 1.18, Proposition 1.20 and §2.1.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k]

/-- The **connection on the cubical abelian group of cycles**: the connection map `Γ_i` is the
pullback of cycles along the map of cubes replacing the coordinates `x` and `y` in positions `i` and
`i + 1` by `x + y - x y`. -/
def cubicalCycleConnection (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : (cubicalCycleModule k X j).Connection :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  { conn i := (cubicalCyclesConn j i).toIntLinearMap
    face_castSucc_false_comp_conn i :=
      LinearMap.ext (cubicalFace_castSucc_false_cubicalCyclesConn k i)
    face_succ_false_comp_conn i := LinearMap.ext (cubicalFace_succ_false_cubicalCyclesConn k i)
    face_castSucc_true_comp_conn i :=
      LinearMap.ext (cubicalFace_castSucc_true_cubicalCyclesConn k i)
    face_succ_true_comp_conn i := LinearMap.ext (cubicalFace_succ_true_cubicalCyclesConn k i)
    face_comp_conn_of_le h ε := LinearMap.ext (cubicalFace_castSucc_cubicalCyclesConn_succ k h ε)
    face_comp_conn_of_lt h ε := LinearMap.ext (cubicalFace_succ_cubicalCyclesConn_castSucc k h ε)
    conn_comp_conn h :=
      LinearMap.ext fun α ↦ congr($(cubicalCyclesConn_comp_cubicalCyclesConn h) α) }

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  {j j' : ℤ} {n : ℕ}

/-- The connection maps are those on cubical cycles. -/
@[simp]
theorem cubicalCycleConnection_conn_apply [IsLocallyNoetherian X] (i : Fin (n + 1))
    (α : cubicalCycles X j (n + 1)) :
    (cubicalCycleConnection k X j).conn i α = cubicalCyclesConn j i α :=
  (rfl)

/-- The **refined cubical cycle complex** of a scheme `X` locally of finite type over a field, in
dimension grading `j`: the subcomplex of `cubicalCycleComplex k X j` of the cycles whose faces at
`0` vanish in all coordinates but the first. By
`(cubicalCycleConnection k X j).refinedHomotopyEquiv` its homology groups are the cubical higher
Chow groups of `X`. -/
abbrev refinedCubicalCycleComplex (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (cubicalCycleModule k X j).refinedComplex

/-- A cubical cycle of positive cube degree is refined exactly when all its faces vanish, except
possibly the face at `0` in the first coordinate. -/
theorem mem_refined_cubicalCycleModule_succ_iff [IsLocallyNoetherian X]
    {α : cubicalCycles X j (n + 1)} :
    α ∈ (cubicalCycleModule k X j).refined (n + 1) ↔
      (∀ i, cubicalFace k j i true α = 0) ∧ ∀ i : Fin n, cubicalFace k j i.succ false α = 0 :=
  -- The faces of `cubicalCycleModule k X j` are `cubicalFace` by definition
  -- (`cubicalCycleModule_face_apply`), on cubical cycles which are its elements only by definition.
  CubicalModule.mem_refined_succ_iff _ |>.trans
    (and_congr (CubicalModule.mem_normalized_succ_iff _) Iff.rfl)

/-- **Representatives with vanishing faces.** Every normalized cubical cycle `α` of positive cube
degree with boundary zero differs by the boundary of a normalized cubical cycle from a cycle `β` all
of whose faces vanish, as cycles and not only up to rational equivalence. -/
theorem exists_forall_cubicalFace_eq_zero_and_boundary_eq_sub [IsLocallyNoetherian X]
    {α : cubicalCycles X j (n + 1)} (hα : ∀ i, cubicalFace k j i true α = 0)
    (h : (cubicalCycleModule k X j).boundary n α = 0) :
    ∃ β : cubicalCycles X j (n + 1), (∀ i ε, cubicalFace k j i ε β = 0) ∧
      ∃ γ : cubicalCycles X j (n + 2), (∀ i, cubicalFace k j i true γ = 0) ∧
        (cubicalCycleModule k X j).boundary (n + 1) γ = β - α := by
  -- As in `mem_refined_cubicalCycleModule_succ_iff`, the faces of the cubical abelian group are
  -- `cubicalFace` by definition.
  obtain ⟨β, -, hβ, γ, hγ, hγβ⟩ := (cubicalCycleConnection k X
    j).exists_forall_face_eq_zero_and_boundary_eq_sub_of_boundary_eq_zero
      ((CubicalModule.mem_normalized_succ_iff _).mpr hα) h
  exact ⟨β, hβ, γ, (CubicalModule.mem_normalized_succ_iff _).mp hγ, hγβ⟩

/-! ### Functoriality -/

/-- Flat pullback commutes with the connections. -/
theorem cubicalCycleConnection_conn_cubicalCycleModulePullback (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j')
    (i : Fin (n + 1)) (α : (cubicalCycleModule k X j).X (n + 1)) :
    (cubicalCycleConnection k Y j').conn i ((cubicalCycleModulePullback k f e h).f (n + 1) α) =
      (cubicalCycleModulePullback k f e h).f (n + 2)
        ((cubicalCycleConnection k X j).conn i α) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  subst h
  have hf (m : ℕ) (β : cubicalCycles X j m) :
      (cubicalCycleModulePullback k f e rfl).f m β = cubicalCyclesPullback k f e j m β :=
    Subtype.ext (coe_cubicalCycleModulePullback_f_apply f e rfl β)
  -- The elements of `(cubicalCycleModule k X j).X n` are cubical cycles only by definition, which
  -- `rw` and `simp` do not see, so the equalities are composed as terms.
  refine (congrArg _ (hf (n + 1) α)).trans <| (cubicalCycleConnection_conn_apply k i _).trans <|
    (cubicalCyclesPullback_cubicalCyclesConn k f e i α).symm.trans ?_
  exact (hf (n + 2) _).symm.trans (congrArg _ (cubicalCycleConnection_conn_apply k i α).symm)

/-- Proper pushforward commutes with the connections. -/
theorem cubicalCycleConnection_conn_cubicalCycleModuleMap (f : X ⟶ Y) [IsProper f]
    (i : Fin (n + 1)) (α : (cubicalCycleModule k X j).X (n + 1)) :
    (cubicalCycleConnection k Y j).conn i ((cubicalCycleModuleMap k f j).f (n + 1) α) =
      (cubicalCycleModuleMap k f j).f (n + 2) ((cubicalCycleConnection k X j).conn i α) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  -- As for the pullback, `rw` does not see that the elements of the module are cubical cycles.
  refine (congrArg _ (cubicalCycleModuleMap_f_apply k f α)).trans <|
    (cubicalCycleConnection_conn_apply k i _).trans <| Eq.trans ?_ <|
      (cubicalCycleModuleMap_f_apply k f _).symm.trans
        (congrArg _ (cubicalCycleConnection_conn_apply k i α).symm)
  -- Cycles do not refer to the structure over `k`; use the one on `X` induced by `f`.
  refine f.induced_over (Spec (.of k)) ?_
  intro _ _ _
  exact (cubicalCyclesMap_cubicalCyclesConn k f i α).symm

/-- Flat pullback commutes with the retractions onto the refined cubical cycle complexes. -/
@[reassoc]
theorem cubicalCycleModulePullback_comp_refinedComplexRetraction (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    CubicalModule.normalizedComplexFunctor.map (cubicalCycleModulePullback k f e h) ≫
        (cubicalCycleConnection k Y j').refinedComplexRetraction =
      (cubicalCycleConnection k X j).refinedComplexRetraction ≫
        CubicalModule.refinedComplexFunctor.map (cubicalCycleModulePullback k f e h) :=
  CubicalModule.Connection.refinedComplexRetraction_naturality _
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k f e h)

/-- Proper pushforward commutes with the retractions onto the refined cubical cycle complexes. -/
@[reassoc]
theorem cubicalCycleModuleMap_comp_refinedComplexRetraction (f : X ⟶ Y) [IsProper f] :
    CubicalModule.normalizedComplexFunctor.map (cubicalCycleModuleMap k f j) ≫
        (cubicalCycleConnection k Y j).refinedComplexRetraction =
      (cubicalCycleConnection k X j).refinedComplexRetraction ≫
        CubicalModule.refinedComplexFunctor.map (cubicalCycleModuleMap k f j) :=
  CubicalModule.Connection.refinedComplexRetraction_naturality _
    (cubicalCycleConnection_conn_cubicalCycleModuleMap k f)

/-- Flat pullback commutes with the homotopies from the retractions to the identity. -/
@[reassoc]
theorem cubicalCycleModulePullback_comp_refinedComplexHomotopy_hom (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (m n : ℕ) :
    (CubicalModule.normalizedComplexFunctor.map (cubicalCycleModulePullback k f e h)).f m ≫
        (cubicalCycleConnection k Y j').refinedComplexHomotopy.hom m n =
      (cubicalCycleConnection k X j).refinedComplexHomotopy.hom m n ≫
        (CubicalModule.normalizedComplexFunctor.map (cubicalCycleModulePullback k f e h)).f n :=
  CubicalModule.Connection.refinedComplexHomotopy_hom_naturality _
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k f e h) m n

/-- Proper pushforward commutes with the homotopies from the retractions to the identity. -/
@[reassoc]
theorem cubicalCycleModuleMap_comp_refinedComplexHomotopy_hom (f : X ⟶ Y) [IsProper f] (m n : ℕ) :
    (CubicalModule.normalizedComplexFunctor.map (cubicalCycleModuleMap k f j)).f m ≫
        (cubicalCycleConnection k Y j).refinedComplexHomotopy.hom m n =
      (cubicalCycleConnection k X j).refinedComplexHomotopy.hom m n ≫
        (CubicalModule.normalizedComplexFunctor.map (cubicalCycleModuleMap k f j)).f n :=
  CubicalModule.Connection.refinedComplexHomotopy_hom_naturality _
    (cubicalCycleConnection_conn_cubicalCycleModuleMap k f) m n

end TauCeti.AlgebraicGeometry.Chow
