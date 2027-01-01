/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Map

/-!
# Hecke orbits on the analytic points of a Shimura variety

Let `(G, X)` be a pure Shimura datum and `K` a subgroup of `G(𝔸_f)`. The Hecke orbit of `x ∈ X` at
level `K` is the set of the points `[x, a]_K` of `Sh_K(G, X)`, for `a ∈ G(𝔸_f)`. It depends only on
the orbit of `x` under `G(ℚ)`, and the Hecke orbits at level `K` form a partition of `Sh_K(G, X)`.
Change of level and right translation map the Hecke orbit of `x` onto the Hecke orbit of `x`, and a
morphism `f` of data maps it into the Hecke orbit of `f x`.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints.heckeOrbit`: the Hecke orbit of a point of `X`.

## Main results

* `TauCeti.Shimura.AnalyticPoints.heckeOrbit_eq_heckeOrbit_iff`: two points of `X` have the same
  Hecke orbit exactly when they are in the same orbit under `G(ℚ)`.
* `TauCeti.Shimura.AnalyticPoints.heckeOrbit_eq_of_mem`: two Hecke orbits that meet are equal.
* `TauCeti.Shimura.AnalyticPoints.mapsTo_map_heckeOrbit`: functoriality.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5 and §13.
-/

public section

namespace TauCeti.Shimura.AnalyticPoints

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

variable {D E : PureDatum} {K K' : Subgroup D.FiniteAdelicPoints}
  {L : Subgroup E.FiniteAdelicPoints} {x y : D.Point}

variable (K x) in
/-- **The Hecke orbit** of `x ∈ X` at level `K`: the set of the points `[x, a]_K` of `Sh_K(G, X)`,
for `a ∈ G(𝔸_f)`. -/
def heckeOrbit : Set (AnalyticPoints D K) :=
  Set.range (LocallySymmetricSpace.mk K x)

variable (K x) in
/-- The Hecke orbit of `x` is the range of the map `a ↦ [x, a]_K`. -/
theorem heckeOrbit_def : heckeOrbit K x = Set.range (LocallySymmetricSpace.mk K x) := (rfl)

/-- The points of the Hecke orbit of `x` are the classes `[x, a]_K`. -/
theorem mem_heckeOrbit {s : AnalyticPoints D K} :
    s ∈ heckeOrbit K x ↔ ∃ a, LocallySymmetricSpace.mk K x a = s := by
  rw [heckeOrbit_def, Set.mem_range]

/-- The class `[x, a]_K` lies in the Hecke orbit of `x`. -/
theorem mk_mem_heckeOrbit (x : D.Point) (a : D.FiniteAdelicPoints) :
    LocallySymmetricSpace.mk K x a ∈ heckeOrbit K x :=
  mem_heckeOrbit.2 ⟨a, rfl⟩

/-- The class `[y, b]_K` lies in the Hecke orbit of `x` exactly when `y` is in the orbit of `x`
under `G(ℚ)`. -/
@[simp]
theorem mk_mem_heckeOrbit_iff {b : D.FiniteAdelicPoints} :
    LocallySymmetricSpace.mk K y b ∈ heckeOrbit K x ↔ y ∈ MulAction.orbit D.RationalPoints x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := mem_heckeOrbit.1 h
    obtain ⟨q, -, -, hq, -⟩ := LocallySymmetricSpace.mk_eq_mk_iff.1 ha
    exact ⟨q, hq.symm⟩
  · rintro ⟨q, rfl⟩
    exact mem_heckeOrbit.2 ⟨q⁻¹ • b, by rw [← LocallySymmetricSpace.mk_smul_smul q, smul_inv_smul]⟩

/-- Two points of `X` have the same Hecke orbit exactly when they are in the same orbit under
`G(ℚ)`. -/
theorem heckeOrbit_eq_heckeOrbit_iff :
    heckeOrbit K x = heckeOrbit K y ↔ x ∈ MulAction.orbit D.RationalPoints y := by
  refine ⟨fun h ↦ mk_mem_heckeOrbit_iff.1 (h ▸ mk_mem_heckeOrbit (K := K) x 1), fun h ↦ ?_⟩
  ext s
  cases s using LocallySymmetricSpace.ind
  rw [mk_mem_heckeOrbit_iff, mk_mem_heckeOrbit_iff, MulAction.orbit_eq_iff.2 h]

/-- The points `x` and `q x` have the same Hecke orbit, for `q ∈ G(ℚ)`. -/
@[simp]
theorem heckeOrbit_smul (q : D.RationalPoints) (x : D.Point) :
    heckeOrbit K (q • x) = heckeOrbit K x :=
  heckeOrbit_eq_heckeOrbit_iff.2 (MulAction.mem_orbit x q)

/-- Two Hecke orbits that have a common point are equal. -/
theorem heckeOrbit_eq_of_mem {s : AnalyticPoints D K} (hx : s ∈ heckeOrbit K x)
    (hy : s ∈ heckeOrbit K y) : heckeOrbit K x = heckeOrbit K y := by
  obtain ⟨a, rfl⟩ := mem_heckeOrbit.1 hx
  exact heckeOrbit_eq_heckeOrbit_iff.2 (mk_mem_heckeOrbit_iff.1 hy)

/-- Change of level maps the Hecke orbit of `x` onto the Hecke orbit of `x`. -/
@[simp]
theorem image_levelMap_heckeOrbit (h : K' ≤ K) (x : D.Point) :
    LocallySymmetricSpace.levelMap h '' heckeOrbit K' x = heckeOrbit K x := by
  simp only [heckeOrbit_def, ← Set.range_comp, Function.comp_def, LocallySymmetricSpace.levelMap_mk]

/-- Right translation maps the Hecke orbit of `x` onto the Hecke orbit of `x`. -/
@[simp]
theorem image_rightTranslation_heckeOrbit {g : D.FiniteAdelicPoints}
    (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K') (x : D.Point) :
    LocallySymmetricSpace.rightTranslation g hg '' heckeOrbit K x = heckeOrbit K' x := by
  simp only [heckeOrbit_def, ← Set.range_comp, Function.comp_def,
    LocallySymmetricSpace.rightTranslation_mk]
  exact (mul_right_surjective g).range_comp (LocallySymmetricSpace.mk K' x)

/-- A morphism `f` of data maps the Hecke orbit of `x` into the Hecke orbit of `f x`. -/
theorem mapsTo_map_heckeOrbit (f : D ⟶ E) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L)
    (x : D.Point) : Set.MapsTo (map f hf) (heckeOrbit K x) (heckeOrbit L (f.mapPoint x)) := by
  intro s hs
  obtain ⟨a, rfl⟩ := mem_heckeOrbit.1 hs
  simp

/-- If a morphism of data sends one point `[x, a]_K` to a point `[y, b]_L`, then it maps the Hecke
orbit of `x` into the Hecke orbit of `y`. -/
theorem mapsTo_map_heckeOrbit_of_map_mk_eq_mk (f : D ⟶ E)
    (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L) {y : E.Point} {a : D.FiniteAdelicPoints}
    {b : E.FiniteAdelicPoints}
    (h : map f hf (LocallySymmetricSpace.mk K x a) = LocallySymmetricSpace.mk L y b) :
    Set.MapsTo (map f hf) (heckeOrbit K x) (heckeOrbit L y) := by
  rw [← heckeOrbit_eq_of_mem (mapsTo_map_heckeOrbit f hf x (mk_mem_heckeOrbit x a))
    (h ▸ mk_mem_heckeOrbit y b)]
  exact mapsTo_map_heckeOrbit f hf x

end

end TauCeti.Shimura.AnalyticPoints
