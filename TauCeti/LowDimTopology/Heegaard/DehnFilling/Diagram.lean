/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.DehnFilling.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.StraightDiagram

/-!
# Genus-one diagrams drawn on the Heegaard torus of a filling of the unknot

Let `Y` be a Dehn filling of the exterior of the unknot whose gluing carries the meridian of the
filling solid torus to the `(p, q)` curve of the boundary torus, in the framing of
`TauCeti.unknotSolidTorus`: a lens space for `p > 0` (`TauCeti.unknotLensSpaceDehnFilling`),
`S¹ × S²` for `p = 0` (`TauCeti.unknotZeroDehnFilling`). Its genus-one Heegaard diagram is drawn on
the torus `T² = ℝ² / ℤ²` (`UnitAddTorus (Fin 2)`) with the straight circles `α` of direction
`(1, 0)` and `β` of direction `(q, p)`, as in `TauCeti.LowDimTopology.Heegaard.StraightDiagram`.
This file puts the drawing on the Heegaard torus of `Y` and identifies `H₁(T²) / ⟨[α], [β]⟩` with
the first singular homology of `Y`.

**The drawing.** The map `TauCeti.DehnFilling.unknotDiagramTorusMap` sends the point `(x, y)` of
`T²` to the point `Φ (e^{2πiy}, e^{2πix})` of the boundary torus of the unknot exterior. It draws
the diagram on the Heegaard surface of the splitting of `Y` into the exterior and the filling
solid torus:

* the curve `α` is the boundary of the meridian disc of the exterior, which is a solid torus
  through `TauCeti.unknotExteriorHomeomorph`
  (`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`);
* the curve `β` is the meridian of the filling solid torus, the boundary of its meridian disc
  (`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`).

**First homology.** Write `[n] ∈ H₁(T²; ℤ)` for the class of `n ∈ ℤ²` under
`TauCeti.torusFirstHomologyEquiv`, the class of the straight loop of direction `n`. Its image in
`Y` is the class of the `(n₁, n₀)` curve of the boundary torus of the unknot
(`TauCeti.DehnFilling.singularHomologyMap_unknotDiagramTorusMap`), which the first homology
`H₁(Y; ℤ) ≅ ℤ / p` of `TauCeti.DehnFilling.unknotFirstHomologyEquivZMod` reads as `n₁` modulo
`p`. The classes `[α] = [(1, 0)]` and `[β] = [(q, p)]` therefore vanish in `Y`, and the drawing
induces an isomorphism

  `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)`

(`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`,
`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`).
This is the Mayer–Vietoris identification `H₁(Y) = H₁(Σ) / ⟨[α], [β]⟩` of a genus-one Heegaard
diagram, read on the torus where the diagram is drawn. Through it, the classes `ε(x, y)` of the
straight diagram, lattice displacements of loops along `α` and back along `β`, become classes in
`H₁(Y)` (`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_straightDiagramEpsilon`).

The `3`-sphere, the filling along the meridian, is the case `p = 1, q = 0`: its diagram has
`α = (1, 0)` and `β = (0, 1)`, and `H₁(S³) = ℤ² / ⟨(1, 0), (0, 1)⟩ = 0`
(`TauCeti.unknotMeridianDiagramQuotientEquiv`). `S¹ × S²`, the `0`-surgery, is the case
`p = 0, q = 1`: the meridian of the filling solid torus is glued to `α` itself, and
`H₁(S¹ × S²) = ℤ² / ⟨(1, 0)⟩ ≅ ℤ` (`TauCeti.circleProdSphereDiagramQuotientEquiv`). The lens
spaces, with the comparison of their region systems, are in
`TauCeti.LowDimTopology.Heegaard.LensSpace.FirstHomology`.

## Main definitions

* `TauCeti.DehnFilling.unknotDiagramTorusMap`: the drawing torus `ℝ² / ℤ²` mapped onto the
  Heegaard torus of a filling of the unknot exterior.
* `TauCeti.DehnFilling.unknotDiagramQuotientEquiv`: the isomorphism
  `ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)` induced by the drawing.

## Main results

* `TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`,
  `TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`: the drawn curves `α` and `β` are
  the boundaries of the meridian discs of the two solid tori.
* `TauCeti.DehnFilling.singularHomologyMap_unknotDiagramTorusMap`: the drawing on first homology.
* `TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`: the isomorphism is induced by the drawing.
* `TauCeti.DehnFilling.unknotDiagramQuotientEquiv_straightDiagramEpsilon`: the classes `ε(x, y)`
  of the straight diagram in `H₁(Y)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology
  `H₁(Σ) / ⟨[α₁], …, [α_g], [β₁], …, [β_g]⟩` of the manifold presented by a Heegaard diagram) and
  §2.4 (Definition 2.11 of `ε(x, y)`).
* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Chapter 9 (genus-one Heegaard diagrams
  of lens spaces and of `S¹ × S²` as surgeries on the unknot).
-/

public section

noncomputable section

open Module ContinuousMap TauCeti.HurewiczOne

namespace TauCeti

namespace DehnFilling

variable {s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace E Y] (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y)

/-! ### The drawing -/

/-- **The drawing torus on the Heegaard torus of a filling of the unknot.** The point `(x, y)` of
`ℝ² / ℤ²` goes to the point `Φ (e^{2πiy}, e^{2πix})` of the boundary torus of the unknot exterior,
in the coordinates of `TauCeti.unknotSolidTorus`. The straight circles of directions `(1, 0)` and
`(q, p)` go to the boundaries of the meridian discs of the exterior and of the filling solid torus
(`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`,
`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`). -/
def unknotDiagramTorusMap : C(UnitAddTorus (Fin 2), Y) :=
  F.unknotBoundaryTorusMap.comp
    (ContinuousMap.prodSwap.comp (circleProdHomeomorphUnitAddTorus.symm : C(_, Circle × Circle)))

@[simp]
theorem unknotDiagramTorusMap_apply (x : UnitAddTorus (Fin 2)) :
    F.unknotDiagramTorusMap x =
      F.unknotBoundaryTorusMap (AddCircle.toCircle (x 1), AddCircle.toCircle (x 0)) := by
  simp [unknotDiagramTorusMap, circleProdHomeomorphUnitAddTorus_symm_apply]

/-- **The drawn `α` bounds a disc in the exterior.** The straight circle of direction `(1, 0)`,
run at the time `t`, is drawn as the point `e⁻¹ (e^{2πit}, 1)` of the boundary of the meridian disc
`e⁻¹ (D² × {1})` of the exterior of the unknot, a solid torus through
`e = TauCeti.unknotExteriorHomeomorph`. -/
theorem unknotDiagramTorusMap_straightCircleHom_one_zero (t : unitInterval) :
    F.unknotDiagramTorusMap (straightCircleHom UnitAddCircle ![1, 0] ((t : ℝ) : UnitAddCircle)) =
      F.exteriorEmbedding (unknotExteriorHomeomorph.symm
        (SolidTorus.boundaryInclusion (torusCurve 1 0 t))) := by
  rw [unknotDiagramTorusMap_apply, unknotBoundaryTorusMap_apply]
  refine congrArg F.exteriorEmbedding ((Homeomorph.eq_symm_apply _).2 ?_)
  rw [unknotExteriorHomeomorph_exteriorBoundaryInclusion]
  simp [torusCurve_apply, AddCircle.toCircle_apply_mk]

variable {p : ℕ} {q : ℤ} (hpq : ∀ t, F.gluing (torusCurve 1 0 t) = torusCurve p q t)

include hpq in
/-- **The drawn `β` is the meridian of the filling solid torus.** If the gluing carries the
meridian `(1, 0)` of the filling solid torus to the `(p, q)` curve, the straight circle of
direction `(q, p)`, run at the time `t`, is drawn as the point `(e^{2πit}, 1)` of the boundary of
the meridian disc `D² × {1}` of the filling solid torus. -/
theorem unknotDiagramTorusMap_straightCircleHom (t : unitInterval) :
    F.unknotDiagramTorusMap
        (straightCircleHom UnitAddCircle ![q, (p : ℤ)] ((t : ℝ) : UnitAddCircle)) =
      F.solidTorusEmbedding (SolidTorus.boundaryInclusion (torusCurve 1 0 t)) := by
  rw [← F.exteriorEmbedding_exteriorBoundaryInclusion, hpq, unknotDiagramTorusMap_apply,
    unknotBoundaryTorusMap_apply]
  simp [torusCurve_apply, AddCircle.toCircle_nsmul, AddCircle.toCircle_zsmul,
    AddCircle.toCircle_apply_mk, mul_left_comm]

/-! ### First homology -/

/-- **The drawing on first homology.** The class in `H₁(ℝ² / ℤ²; ℤ)` of `n ∈ ℤ²`, the class of
the straight loop of direction `n`, is drawn as the class of the `(n₁, n₀)` curve of the boundary
torus of the unknot. -/
theorem singularHomologyMap_unknotDiagramTorusMap (n : Fin 2 → ℤ) :
    singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) =
      singularHomologyMap ℤ 1 F.unknotBoundaryTorusMap (torusClass (n 1) (n 0)) := by
  rw [torusFirstHomologyEquiv_symm_apply, singularHomologyMap,
    homologyMap_H₁AddEquivHomology_loopClass, singularHomologyMap_torusClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  simp only [Path.map_coe, Function.comp_apply, TopCat.hom_ofHom, unknotDiagramTorusMap_apply,
    torusLoop_apply, torusCurve_apply, AddCircle.toCircle_apply_mk, div_one]
  congr 3 <;> ring

variable (hE : finrank ℝ E = 3)

include hpq hE in
/-- Read through the first homology `H₁(Y; ℤ) ≅ ℤ / p` of the filling, the class drawn from
`n ∈ ℤ²` is `n₁` modulo `p`. -/
private theorem unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap
    (n : Fin 2 → ℤ) :
    F.unknotFirstHomologyEquivZMod hE hpq
        (singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
          ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n)) =
      (n 1 : ZMod (p : ℤ).natAbs) := by
  rw [singularHomologyMap_unknotDiagramTorusMap,
    unknotFirstHomologyEquivZMod_singularHomologyMap_torusClass]

/-- **The first homology of a filling of the unknot from its drawn diagram.** If the gluing
carries the meridian of the filling solid torus to the `(p, q)` curve, the genus-one diagram drawn
on `ℝ² / ℤ²` with straight circles `α` of direction `(1, 0)` and `β` of direction `(q, p)`
presents `Y` on first homology: the drawing `TauCeti.DehnFilling.unknotDiagramTorusMap` induces
an isomorphism `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)`, sending the class of
`n ∈ ℤ²` to the image of the class of the straight loop of direction `n`
(`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`). -/
def unknotDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj (TopCat.of Y)).homology 1 :=
  (lensQuotientEquiv p q).trans
    ((ZMod.ringEquivCongr (Int.natAbs_natCast p)).symm.toAddEquiv.trans
      (F.unknotFirstHomologyEquivZMod hE hpq).symm.toAddEquiv)

/-- **The isomorphism `ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)` is induced by the drawing**: it sends
the class of `n ∈ ℤ²` to the image in `Y` of the class in `H₁(ℝ² / ℤ²; ℤ)` of the straight loop of
direction `n`. -/
@[simp]
theorem unknotDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    F.unknotDiagramQuotientEquiv hpq hE (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) := by
  refine (F.unknotFirstHomologyEquivZMod hE hpq).injective ?_
  rw [unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap]
  simp [unknotDiagramQuotientEquiv]

/-- Read through `H₁(Y; ℤ) ≅ ℤ / p`, the isomorphism `ℤ² / ⟨(1, 0), (q, p)⟩ ≃ H₁(Y; ℤ)` is the
second coordinate modulo `p`, as is `TauCeti.lensQuotientEquiv`. -/
theorem unknotFirstHomologyEquivZMod_unknotDiagramQuotientEquiv
    (ξ : (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]}).toAddSubgroup) :
    F.unknotFirstHomologyEquivZMod hE hpq (F.unknotDiagramQuotientEquiv hpq hE ξ) =
      ZMod.ringEquivCongr (Int.natAbs_natCast p).symm (lensQuotientEquiv p q ξ) := by
  obtain ⟨n, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [unknotDiagramQuotientEquiv_mk,
    unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap, lensQuotientEquiv_mk]
  exact (map_intCast (ZMod.ringEquivCongr (Int.natAbs_natCast p).symm) (n 1)).symm

/-- **The classes `ε` of the drawn diagram in `H₁(Y)`.** For generators `x` and `y` of the
straight diagram with `α` of direction `(1, 0)` and `β` of direction `(q, p)`, let the loop from
`x` along `α` by the time `a` to `y` and back along `β` by the time `b` close up with lattice
displacement `n = a (1, 0) + b (q, p)`. Then the class `ε(x, y)` is sent to the image in `Y` of the
class of the straight loop of direction `n`. -/
theorem unknotDiagramQuotientEquiv_straightDiagramEpsilon (hq : IsCoprime q p) (hp : p ≠ 0)
    {x y : straightDiagramGenerators ![1, 0] ![q, (p : ℤ)]} {a b : ℝ} {n : Fin 2 → ℤ}
    (hn : ∀ i, a * (![1, 0] : Fin 2 → ℤ) i + b * (![q, (p : ℤ)] : Fin 2 → ℤ) i = n i)
    (hxy : (x : UnitAddTorus (Fin 2)) +
      straightCircleHom UnitAddCircle ![1, 0] (a : UnitAddCircle) = y) :
    F.unknotDiagramQuotientEquiv hpq hE (straightDiagramEpsilon (by simp [isCoprime_one_left])
        (by simpa using hq) (by simpa using hp) x y) =
      singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) := by
  exact (congrArg _ (straightDiagramEpsilon_eq _ _ _ hn hxy)).trans
    (F.unknotDiagramQuotientEquiv_mk hpq hE n)

end DehnFilling

/-! ### The `3`-sphere and `S¹ × S²` -/

/-- The filling of the unknot exterior along the meridian glues by the identity, which carries the
meridian to the `(1, 0)` curve. -/
private theorem meridianDehnFilling_unknot_gluing_torusCurve (t : unitInterval) :
    isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.gluing (torusCurve 1 0 t) =
      torusCurve (1 : ℕ) 0 t := by
  simp [IsSolidTorusNeighborhood.meridianDehnFilling_gluing]

/-- **The diagram of the `3`-sphere.** The genus-one diagram drawn on `ℝ² / ℤ²` with straight
circles `α` of direction `(1, 0)` and `β` of direction `(0, 1)` presents the `3`-sphere, the
filling of the unknot exterior along the meridian: the drawing induces an isomorphism
`ℤ² / ⟨(1, 0), (0, 1)⟩ ≃ H₁(S³; ℤ)`, both groups being zero. -/
def unknotMeridianDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![0, 1]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).homology 1 :=
  isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.unknotDiagramQuotientEquiv
    (E := EuclideanSpace ℝ (Fin 3)) meridianDehnFilling_unknot_gluing_torusCurve (by simp)

/-- The isomorphism `ℤ² / ⟨(1, 0), (0, 1)⟩ ≃ H₁(S³; ℤ)` is induced by the drawing of the diagram
on the Heegaard torus of `S³`. -/
@[simp]
theorem unknotMeridianDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    unknotMeridianDiagramQuotientEquiv (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1
        isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  DehnFilling.unknotDiagramQuotientEquiv_mk _ _ _ n

/-- The `0`-surgery on the unknot glues by the exchange of the circle factors, which carries the
meridian to the `(0, 1)` curve. -/
private theorem unknotZeroDehnFilling_gluing_torusCurve (t : unitInterval) :
    unknotZeroDehnFilling.gluing (torusCurve 1 0 t) = torusCurve (0 : ℕ) 1 t := by
  simp [torusCurve_apply]

/-- **The diagram of `S¹ × S²`.** For the `0`-surgery on the unknot, `S¹ × S²`, the gluing carries
the meridian of the filling solid torus to the curve `α` of direction `(1, 0)` itself, and the
drawing induces an isomorphism `ℤ² / ⟨(1, 0)⟩ ≃ H₁(S¹ × S²; ℤ)`. Isotoping `β` off `α`, for instance
to the graph of `ε sin (2πx)` drawn in `TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus`,
gives a diagram with transverse curves and does not change the class `[β] = (1, 0)`. -/
def circleProdSphereDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![1, 0]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 :=
  unknotZeroDehnFilling.unknotDiagramQuotientEquiv
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    unknotZeroDehnFilling_gluing_torusCurve (by simp)

/-- The isomorphism `ℤ² / ⟨(1, 0)⟩ ≃ H₁(S¹ × S²; ℤ)` is induced by the drawing of the diagram on
the Heegaard torus of `S¹ × S²`. -/
@[simp]
theorem circleProdSphereDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    circleProdSphereDiagramQuotientEquiv (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  DehnFilling.unknotDiagramQuotientEquiv_mk _ _ _ n

end TauCeti
