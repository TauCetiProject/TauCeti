/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.MappingSpace.Based
public import TauCeti.Topology.PathSpace.Moore
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.AlgebraicTopology.Homotopy.CWType.MappingSpace
import TauCeti.AlgebraicTopology.Homotopy.CWType.Polyhedron
import TauCeti.Topology.Algebra.Group.Shear
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.Homotopy.Extension.Cube
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HurewiczFibration.MappingPath
import TauCeti.Topology.Homotopy.MappingPath.Transport
import TauCeti.Topology.MappingSpace.Fibration
import TauCeti.Topology.PathSpace.Moore.Comparison.Basic

/-!
# Homotopy fibres and loop spaces have CW type

Let `f : E → B` be a map between spaces of the homotopy type of a CW complex. Then every homotopy
fibre of `f` has the homotopy type of a CW complex (`TauCeti.MappingPathFiber.cwType`). For the
inclusion of a point this says that path spaces and loop spaces of `B` have CW type. A Hurewicz
fibration has the same fibres up to homotopy, so its fibres have CW type as well; for restriction of
maps along a closed cofibration `A ⊆ K` with `K` compact and locally compact these are the spaces of
maps `K → X` with prescribed values on `A`.

The spaces `E` and `B` are dominated by open subsets `V ⊆ M` and `U ⊆ N` of real normed spaces. A
homotopy retraction of the source or of the target of `f` induces one of homotopy fibres, so the
homotopy fibre of `f` is dominated by a homotopy fibre of a map `g : V → U`. The latter consists of
the pairs of a point `x` of `V` and a path in `U` from `g x` to a fixed point `y`. Subtracting from
each path the straight path in `N` with the same ends identifies it with an open subset of the
product of `M` with the normed space of the maps `[0, 1] → N` vanishing at both ends, and an open
subset of a normed space has CW type.

## Main results

* `TauCeti.MappingPathFiber.cwType`: the homotopy fibres of a map between spaces of CW type have CW
  type.
* `TauCeti.IsHurewiczFibration.cwType_fiber`: so do the fibres of a Hurewicz fibration.
* `Path.cwType`, `TauCeti.MooreLoopSpace.cwType`: path spaces, loop spaces and Moore loop spaces
  of a space of CW type have CW type.
* `TauCeti.HasHomotopyExtensionProperty.cwType_restrict_eq`: the space of maps from a compact and
  locally compact space with prescribed values on a closed cofibration has CW type, and
  `TauCeti.BasedMap.cwType`, `GenLoop.cwType` are the cases of based maps and of generalized loops.

## References

* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280, Theorem 3 and its corollaries.
-/

public section

open ContinuousMap Topology unitInterval
open scoped Topology.Homotopy

universe u v

namespace TauCeti

/-! ### Homotopy fibres -/

/-- The homotopy fibre of a map between open subsets of real normed spaces has CW type: it has an
open embedding into a normed space. -/
private theorem MappingPathFiber.cwType_of_isOpen {M : Type u} {N : Type v} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [NormedAddCommGroup N] [NormedSpace ℝ N] {V : Set M} {U : Set N}
    (hV : IsOpen V) (hU : IsOpen U) (g : C(V, U)) (y : U) : CWType (MappingPathFiber g y) := by
  -- Subtracting the straight path from `g x` to `y` puts the paths in a normed space.
  let line : C(V, C(I, N)) :=
    ContinuousMap.curry ⟨fun z ↦ (1 - (z.2 : ℝ)) • (g z.1 : N) + (z.2 : ℝ) • (y : N), by fun_prop⟩
  have hline (x : V) (t : I) : line x t = (1 - (t : ℝ)) • (g x : N) + (t : ℝ) • (y : N) := by
    simp [line]
  let C₀ : Submodule ℝ C(I, N) :=
    (evalCLM ℝ (0 : I)).ker ⊓ (evalCLM ℝ (1 : I)).ker
  let ι : C(U, N) := ⟨Subtype.val, continuous_subtypeVal⟩
  let shear := (prodVAddHomeomorph (Y := C(I, N)) line line.continuous).symm
  let φ (q : MappingPathFiber g y) : V × C₀ := (q.val.1, ⟨ι.comp q.val.2 - line q.val.1, by
    simp [C₀, hline, ι, q.property.1, q.property.2]⟩)
  have hφ : Continuous φ := by
    refine continuous_subtypeVal.fst.prodMk (Continuous.subtype_mk ?_ _)
    exact ((ι.continuous_postcomp).comp continuous_subtypeVal.snd).sub
      (line.continuous.comp continuous_subtypeVal.fst)
  have hφe : IsOpenEmbedding φ := by
    refine ⟨.of_comp hφ (g := Prod.map id Subtype.val) (by fun_prop) ?_, ?_⟩
    · have hφs : Prod.map id Subtype.val ∘ φ =
          shear ∘ Prod.map id (ι.comp ·) ∘ Subtype.val := by
        funext q
        simp [shear, φ, sub_eq_neg_add]
      rw [hφs]
      exact shear.isEmbedding.comp <|
        (IsEmbedding.id.prodMap (isEmbedding_postcomp ι .subtypeVal)).comp .subtypeVal
    · have hU' := (isOpenEmbedding_postcomp (X := I) ι hU.isOpenEmbedding_subtypeVal).isOpen_range
      convert hU'.preimage (f := fun z : V × C₀ ↦ z.2.val + line z.1) (by fun_prop)
      ext ⟨x, η, hη⟩
      simp only [Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨q, hq⟩
        simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at hq
        obtain ⟨rfl, hq⟩ := hq
        exact ⟨q.val.2, sub_eq_iff_eq_add.1 hq⟩
      · rintro ⟨δ, hδ⟩
        have hδ' (t : I) : (δ t : N) = η t + line x t := by
          simpa [ι] using DFunLike.congr_fun hδ t
        obtain ⟨hη₀, hη₁⟩ : η 0 = 0 ∧ η 1 = 0 := by simpa [C₀] using hη
        refine ⟨⟨(x, δ), Subtype.ext ?_, Subtype.ext ?_⟩, ?_⟩
        · simp [hδ', hη₀, hline]
        · simp [hδ', hη₁, hline]
        · simpa only [φ, Prod.mk.injEq, Subtype.mk.injEq, true_and] using sub_eq_iff_eq_add.2 hδ
  exact ((hV.isOpenEmbedding_subtypeVal.prodMap .id).comp hφe).cwType

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- **The homotopy fibres of a map between spaces of CW type have CW type.** -/
instance MappingPathFiber.cwType [CWType E] [CWType B] (f : C(E, B)) (b : B) :
    CWType (MappingPathFiber f b) := by
  obtain ⟨M, _, _, V, hV, j, s, hs⟩ := CWType.exists_isOpen_homotopic_id E
  obtain ⟨N, _, _, U, hU, i, r, hr⟩ := CWType.exists_isOpen_homotopic_id B
  obtain ⟨u, hu⟩ := exists_map_comp_homotopic_id hs f b
  obtain ⟨v, hv⟩ := exists_comp_map_homotopic_id hr (f.comp s) b
  have := cwType_of_isOpen hV hU (i.comp (f.comp s)) (i b)
  exact (hu.comp_comp_comp_homotopic_id hv).cwType

/-- **The fibres of a Hurewicz fibration between spaces of CW type have CW type.** -/
theorem IsHurewiczFibration.cwType_fiber [CWType E] [CWType B] {p : C(E, B)}
    (hp : IsHurewiczFibration.{max u v} p) (b : B) : CWType {e // p e = b} :=
  -- The fibre and the homotopy fibre may lie in different universes.
  (hp.fiberHomotopyEquiv b).left_inv.cwType

/-! ### Path spaces and loop spaces -/

/-- **Path spaces have CW type.** If `B` has the homotopy type of a CW complex, then so does the
space of paths between any two points of `B`. For equal endpoints this is the loop space. -/
instance _root_.Path.cwType [CWType B] (x y : B) : CWType (Path x y) :=
  (mappingPathFiberConstHomeomorphPath x y).symm.cwType

/-- **Moore loop spaces have CW type.** -/
instance MooreLoopSpace.cwType [CWType B] (b : B) : CWType (MooreLoopSpace B b) :=
  (homotopyEquivPath b).cwType

/-! ### Mapping spaces with prescribed values -/

variable {K : Type u} {X : Type v} [TopologicalSpace K] [TopologicalSpace X] [CompactSpace K]
  [LocallyCompactSpace K] [CWType X]

/-- **Mapping spaces with prescribed values on a cofibration have CW type.** Let `A` be a closed
subset with the homotopy extension property of a compact and locally compact space `K`, and let `X`
have CW type. Then the space of maps `K → X` which restrict to a given map `g : A → X` has CW type.
-/
theorem HasHomotopyExtensionProperty.cwType_restrict_eq {A : Set K}
    (h : HasHomotopyExtensionProperty A) (hA : IsClosed A) (g : C(A, X)) :
    CWType {f : C(K, X) // f.restrict A = g} :=
  have := isCompact_iff_compactSpace.1 hA.isCompact
  IsHurewiczFibration.cwType_fiber (p := ⟨_, continuous_restrict A⟩)
    (h.isHurewiczFibration_restrict hA) g

/-- **Based mapping spaces have CW type**: the based maps from a compact and locally compact space,
whose basepoint is a closed cofibration, to a space of CW type. -/
theorem BasedMap.cwType {b₀ : K} (h : HasHomotopyExtensionProperty ({b₀} : Set K))
    (hb₀ : IsClosed ({b₀} : Set K)) (x : X) : CWType (BasedMap K X b₀ x) :=
  have := (h.isHurewiczFibration_mappingSpaceEval (X := X) hb₀).cwType_fiber x
  (Homeomorph.setCongr (s := {f : C(K, X) | f b₀ = x}) (t := {f | mappingSpaceEval b₀ f = x}) <| by
    simp).cwType

/-- **Iterated loop spaces have CW type.** If `X` has the homotopy type of a CW complex, then so
does the space `Ω^ N X x` of generalized loops. -/
instance _root_.GenLoop.cwType {N : Type*} [Finite N] (x : X) : CWType (Ω^ N X x) :=
  have := hasHomotopyExtensionProperty_cubeBoundary.cwType_restrict_eq
    (Cube.isClosed_boundary (N := N)) (.const _ x)
  (Homeomorph.setCongr (s := Ω^ N X x) (t := {f | f.restrict (Cube.boundary N) = .const _ x}) <| by
    ext f
    simp [GenLoop, ContinuousMap.ext_iff]).cwType

end TauCeti
