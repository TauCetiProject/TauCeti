/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Boundary
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# Barycentric comparison and the last-vertex homotopy

The barycentric homeomorphism of a subdivided standard simplex and its realized
last-vertex map are joined by a straight-line homotopy in the topological simplex.
The homotopy commutes with injective simplex operators, so it preserves every face.
After composing with a map constant on the boundary, it is fixed on the realization
of the subdivided boundary. This compares the two precompositions of a pointed
simplex relative to its constant boundary.

The construction follows the barycentre/last-vertex comparison in J. F. Jardine,
*Simplicial approximation* (2004), using Mathlib's subdivision and realization.
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits Opposite Convexity PartialOrder
open scoped Simplicial

namespace TauCeti.SSet.stdSimplex

open _root_.SSet

/-- The realization of the last-vertex map of a standard simplex, in barycentric
coordinates on its target. -/
def lastVertexRealization (n : ℕ) :
    C(toTop.obj (sd.obj (Δ[n] : SSet.{u})), StdSimplex ℝ (Fin (n + 1))) :=
  (ContinuousMap.ofClass (SimplexCategory.toTopHomeo ⦋n⦌)).comp
    (toTop.map (lastVertex.app (Δ[n] : SSet.{u}))).hom

/-- On a chain of faces, the realized last-vertex map pushes the weights to the
largest vertices of those faces, adding weights when the maxima repeat. -/
@[simp]
theorem lastVertexRealization_toTopObjMk {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    (dsimp% only [Functor.comp_obj] lastVertexRealization n
      (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app (op ⦋d⦌) s) w)) =
        w.map (fun i => (SimplexCategory.lastVertexOrderHom ⦋n⦌ (s.obj i)).down) := by
  simp only [lastVertexRealization, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    toTop_map_toTopObjMk, _root_.SSet.stdSimplex.toTopHomeo_toTopObjMk]
  congr 1
  funext i
  exact lastVertex_stdSimplex_apply s i

/-- The last-vertex realization commutes with every simplex operator. -/
theorem lastVertexRealization_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (x : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    lastVertexRealization m (toTop.map (sd.map (_root_.SSet.stdSimplex.map f)) x) =
      (lastVertexRealization n x).map f := by
  have h := congrArg (fun g => toTop.map g) (lastVertex.naturality
    (_root_.SSet.stdSimplex.map f))
  simp only [Functor.map_comp, Functor.id_map] at h
  simp only [lastVertexRealization, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
  rw [← TopCat.comp_app, h, TopCat.comp_app,
    SimplexCategory.toTopHomeo_naturality_apply]

/-- A face-vertex realizes at its largest vertex under the last-vertex map. -/
@[simp]
theorem lastVertexRealization_sdVertex {n : ℕ}
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    lastVertexRealization n (toTopPoint (sdVertex n s)) =
      StdSimplex.single (SimplexCategory.lastVertexOrderHom ⦋n⦌ s).down := by
  rw [toTopPoint_eq_toTopObjMk _ (StdSimplex.single 0), s.sdVertex_def]
  -- The constant nerve chain has the concrete face type after unfolding `toPartOrd`.
  erw [lastVertexRealization_toTopObjMk, StdSimplex.map_single]
  rfl

/-- Straight-line homotopy from barycentric realization to last-vertex realization.
Its compatibility with faces allows the homotopy to be used with prescribed
constant boundary values. -/
def sdRealizationHomotopy (n : ℕ) :
    (ContinuousMap.ofClass (sdRealizationHomeomorph.{u} n)).Homotopy
      (lastVertexRealization n) where
  toFun p := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    (sdRealizationHomeomorph n p.2) (lastVertexRealization n p.2)
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    refine continuous_pi fun i => ?_
    simp only [Function.comp_apply, StdSimplex.weights_convexCombPair,
      unitInterval.coe_symm_eq, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- The homotopy interpolates affinely between its two endpoint maps. -/
theorem sdRealizationHomotopy_apply (n : ℕ) (t : unitInterval)
    (x : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    sdRealizationHomotopy n (t, x) =
      convexCombPair (R := ℝ) (unitInterval.symm t) t
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
        (sdRealizationHomeomorph n x) (lastVertexRealization n x) := (rfl)

/-- The barycentric weights of the comparison homotopy. -/
@[simp]
theorem sdRealizationHomotopy_weights (n : ℕ) (t : unitInterval)
    (x : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    (sdRealizationHomotopy n (t, x)).weights =
      (1 - (t : ℝ)) • (sdRealizationHomeomorph n x).weights +
        (t : ℝ) • (lastVertexRealization n x).weights := by
  rw [sdRealizationHomotopy_apply, StdSimplex.weights_convexCombPair,
    unitInterval.coe_symm_eq]

/-- The barycentre/last-vertex homotopy commutes with injective simplex operators. -/
theorem sdRealizationHomotopy_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (hf : Function.Injective f) (t : unitInterval)
    (x : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    sdRealizationHomotopy m (t, toTop.map (sd.map (_root_.SSet.stdSimplex.map f)) x) =
      (sdRealizationHomotopy n (t, x)).map f := by
  rw [sdRealizationHomotopy_apply, sdRealizationHomotopy_apply,
    sdRealizationHomeomorph_naturality f hf, lastVertexRealization_naturality,
    (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair]

/-- The barycentre/last-vertex homotopy fixes every original vertex. -/
@[simp]
theorem sdRealizationHomotopy_sdVertex_singleton {n : ℕ} (a : Fin (n + 1))
    (t : unitInterval) :
    sdRealizationHomotopy n (t, toTopPoint (sdVertex n
      ⟨{ULift.up a}, Finset.singleton_nonempty _, fun i j => le_total i j⟩)) =
        StdSimplex.single a := by
  simp [sdRealizationHomotopy_apply, sdRealizationHomeomorph_sdVertex,
    SimplexCategory.lastVertexOrderHom_apply]

end TauCeti.SSet.stdSimplex

namespace SSet

/-- Every point of the subdivided simplex boundary lies on a subdivided facet. -/
lemma exists_toTop_map_sd_boundary_ι_eq {n : ℕ}
    (x : toTop.obj (sd.obj (∂Δ[n + 1] : SSet.{u}))) :
    ∃ (j : Fin (n + 2)) (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))),
      toTop.map (sd.map (boundary.ι j)) z = x := by
  let F := sd ⋙ toTop ⋙ forget TopCat
  let c := (boundary.multicoequalizerDiagram.{u} (n + 1)).multicofork.toLinearOrder.map
    Subcomplex.toSSetFunctor
  have hc := Multicofork.isColimitMapOfPreserves c F (boundary.isColimit.{u} (n + 1))
  have h := (Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨hc⟩
  have hs := (Functor.CoconeTypes.isMulticoequalizer_iff
    (d := (((boundary.multicoequalizerDiagram.{u} (n + 1)).multispanIndex.toLinearOrder.map
      Subcomplex.toSSetFunctor).map F)) _).mp h
  obtain ⟨j, y, hy⟩ := hs.2 x
  dsimp only [MultispanShape.ofLinearOrder] at j
  -- Normalize the right-hand object of the mapped multispan to its concrete face.
  change toTop.obj (sd.obj (stdSimplex.face.{u} {j}ᶜ : SSet.{u})) at y
  refine ⟨j, toTop.map (sd.map (stdSimplex.faceSingletonComplIso j).inv) y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    boundary.faceSingletonComplIso_inv_ι]
  exact hy

end SSet

namespace TauCeti.SSet.stdSimplex

open _root_.SSet

/-- On a subdivided facet the comparison homotopy is the homotopy for that facet,
followed by its inclusion. -/
theorem sdRealizationHomotopy_face {n : ℕ} (i : Fin (n + 2)) (t : unitInterval)
    (x : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    sdRealizationHomotopy (n + 1)
      (t, toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i))) x) =
        (sdRealizationHomotopy n (t, x)).map i.succAbove :=
  sdRealizationHomotopy_naturality (SimplexCategory.δ i) i.succAbove_right_injective t x

end TauCeti.SSet.stdSimplex

namespace ContinuousMap

open SSet TauCeti.SSet.stdSimplex

/-- A simplex constant on each facet has homotopic barycentric and last-vertex
precompositions, relative to the realization of the subdivided boundary. -/
def sdRealizationHomotopyRel {X : Type v} [TopologicalSpace X] {n : ℕ}
    (g : C(StdSimplex ℝ (Fin (n + 2)), X)) (b : Fin (n + 2) → X)
    (hg : ∀ (i : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))),
      g (w.map i.succAbove) = b i) :
    (g.comp (ContinuousMap.ofClass (sdRealizationHomeomorph.{u} (n + 1)))).HomotopyRel
      (g.comp (lastVertexRealization (n + 1)))
      (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι))) where
  toHomotopy := (ContinuousMap.Homotopy.refl g).comp (sdRealizationHomotopy (n + 1))
  prop' t x hx := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨i, z, rfl⟩ := exists_toTop_map_sd_boundary_ι_eq y
    have hcomp := congrArg (fun f => toTop.map (sd.map f)) (boundary.ι_ι i)
    simp only [Functor.map_comp] at hcomp
    have hpoint := ConcreteCategory.congr_hom hcomp z
    simp only [TopCat.comp_app] at hpoint
    -- Convert the composite boundary inclusion to the standard facet operator.
    rw [hpoint]
    -- The relative-homotopy field exposes `toFun` rather than the homotopy coercion.
    change g (sdRealizationHomotopy (n + 1)
      (t, toTop.map (sd.map (_root_.SSet.stdSimplex.δ i)) z)) =
        g (sdRealizationHomeomorph (n + 1)
          (toTop.map (sd.map (_root_.SSet.stdSimplex.δ i)) z))
    simp only [CosimplicialObject.δ]
    rw [sdRealizationHomotopy_face, sdRealizationHomeomorph_face]
    exact (hg i (sdRealizationHomotopy n (t, z))).trans
      (hg i (sdRealizationHomeomorph n z)).symm

/-- The relative comparison is the original affine homotopy followed by `g`. -/
@[simp]
theorem sdRealizationHomotopyRel_apply {X : Type v} [TopologicalSpace X] {n : ℕ}
    (g : C(StdSimplex ℝ (Fin (n + 2)), X)) (b : Fin (n + 2) → X)
    (hg : ∀ (i : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))),
      g (w.map i.succAbove) = b i)
    (t : unitInterval) (z : toTop.obj (sd.obj (Δ[n + 1] : SSet.{u}))) :
    g.sdRealizationHomotopyRel b hg (t, z) =
      g (sdRealizationHomotopy (n + 1) (t, z)) := (rfl)

end ContinuousMap

namespace SSet.PtSimplex

open TauCeti.SSet TauCeti.SSet.stdSimplex

/-- The realization of a pointed simplex has homotopic barycentric and last-vertex
precompositions, fixed on the actual subdivided boundary. No Kan hypothesis is
needed for this topological comparison. -/
def toTopHomotopyRelLastVertex {K : SSet.{u}} {x : K _⦋0⦌} {n : ℕ}
    (p : K.PtSimplex (n + 1) x) :
    ((toTop.map p.map).hom.comp
      ((ContinuousMap.ofClass (SimplexCategory.toTopHomeo ⦋n + 1⦌).symm).comp
        (ContinuousMap.ofClass (sdRealizationHomeomorph (n + 1))))).HomotopyRel
      (toTop.map (lastVertex.app Δ[n + 1] ≫ p.map)).hom
      (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι))) := by
  let g := (toTop.map p.map).hom.comp
    (ContinuousMap.ofClass (SimplexCategory.toTopHomeo ⦋n + 1⦌).symm)
  have hg (i : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))) :
      g (w.map i.succAbove) = toTopPoint x := by
    have hface : (SimplexCategory.toTopHomeo.{u} ⦋n + 1⦌).symm (w.map i.succAbove) =
        toTop.map (_root_.SSet.stdSimplex.δ i)
          ((SimplexCategory.toTopHomeo ⦋n⦌).symm w) := by
      apply (SimplexCategory.toTopHomeo ⦋n + 1⦌).injective
      simp only [Homeomorph.apply_symm_apply, toTopHomeo_toTop_map_δ]
    have h := ConcreteCategory.congr_hom (congrArg (fun f => toTop.map f) (p.δ_map i))
      ((SimplexCategory.toTopHomeo ⦋n⦌).symm w)
    simpa only [g, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
      Functor.map_comp, TopCat.comp_app, toTop_map_const, TopCat.const_apply,
      hface] using h
  refine (g.sdRealizationHomotopyRel (fun _ => toTopPoint x) hg).cast rfl ?_
  ext z
  simp [g, lastVertexRealization, Functor.map_comp]

/-- The pointed-simplex comparison evaluates the simplex on the affine
barycentre/last-vertex homotopy. -/
@[simp]
theorem toTopHomotopyRelLastVertex_apply {K : SSet.{u}} {x : K _⦋0⦌} {n : ℕ}
    (p : K.PtSimplex (n + 1) x) (t : unitInterval)
    (z : toTop.obj (sd.obj (Δ[n + 1] : SSet.{u}))) :
    p.toTopHomotopyRelLastVertex (t, z) =
      toTop.map p.map ((SimplexCategory.toTopHomeo ⦋n + 1⦌).symm
        (sdRealizationHomotopy (n + 1) (t, z))) := (rfl)

end SSet.PtSimplex
