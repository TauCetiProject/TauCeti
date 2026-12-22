/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Perfect

/-!
# Algebra maps of function fields come from maps of points

Let `X` and `Y` be compact connected Riemann surfaces and `σ : M(Y) →ₐ[ℂ] M(X)` a homomorphism of
`ℂ`-algebras between their fields of meromorphic functions. This file shows that `σ` comes from a
map of points `X → Y` (`TauCeti.RiemannSurface.MeromorphicFunction.pointMap`), the unique map `φ`
with `g (φ x) = σ g x` for every meromorphic function `g` on `Y` and every point `x` of `X`.

The point `φ x` is found through places. The meromorphic functions on `Y` which `σ` sends to
functions without a pole at `x` form a valuation subring of `M(Y)` containing the constants. It is
not all of `M(Y)`: if `g` is not constant and `σ g` takes the finite value `c` at `x`, then
`σ ((g - c)⁻¹) = (σ g - c)⁻¹` has a pole at `x`. It is therefore the valuation ring of a place of
`M(Y)` (Stichtenoth, Theorem 1.1.13), and every place of `M(Y)` is the place at a point of `Y`
(`TauCeti.RiemannSurface.MeromorphicFunction.place_surjective`). At that point every `g` takes
the value of `σ g` at `x`, because a value of a meromorphic function is read off from which
translates of it have a pole.

Meromorphic functions separate the points of `Y`, so `φ x` is the only point with this property,
and the graph of `φ` is the closed set of pairs `(x, y)` with `g y = σ g x` for all `g`. A map into
a compact space with closed graph is continuous, so `φ` is continuous. When `φ` is holomorphic, `σ`
is the pullback of meromorphic functions along it
(`TauCeti.RiemannSurface.MeromorphicFunction.comap_pointMap`). Conversely the point map of the
pullback along a nonconstant holomorphic map is that map, and point maps are functorial.

## Main definitions

* `TauCeti.RiemannSurface.MeromorphicFunction.pointMap`: the map of points `X → Y` induced by a
  homomorphism of `ℂ`-algebras `M(Y) →ₐ[ℂ] M(X)`.

## Main results

* `TauCeti.RiemannSurface.MeromorphicFunction.apply_pointMap` and
  `TauCeti.RiemannSurface.MeromorphicFunction.pointMap_eq_iff`: the defining property of the point
  map, and its uniqueness.
* `TauCeti.RiemannSurface.MeromorphicFunction.continuous_pointMap`: the point map is continuous.
* `TauCeti.RiemannSurface.MeromorphicFunction.comap_pointMap` and
  `TauCeti.RiemannSurface.MeromorphicFunction.pointMap_comap`: pulling back along the point map
  recovers the algebra map, and the point map of a pullback is the map pulled back along.
* `TauCeti.RiemannSurface.MeromorphicFunction.pointMap_id` and
  `TauCeti.RiemannSurface.MeromorphicFunction.pointMap_comp`: functoriality.
* `TauCeti.RiemannSurface.MeromorphicFunction.comapAlgEquiv_injective`: a biholomorphism is
  determined by its pullback of meromorphic functions.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, CUP, 2012, Proposition 1.95 (compact Riemann surfaces and
  function fields of one variable over `ℂ` are equivalent categories).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.1.13 (a proper valuation subring containing the constants is the valuation ring of a
  place).
-/

public noncomputable section

open Function OnePoint
open scoped Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable {X Y Z : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  [CompactSpace Z] [T2Space Z] [ConnectedSpace Z]
  (σ : MeromorphicFunction Y →ₐ[ℂ] MeromorphicFunction X)

omit [CompactSpace Y] [T2Space Y] in
/-- The meromorphic functions on `Y` in the valuation ring of the place at `x` contracted along `σ`
are those `g` for which `σ g` has no pole at `x`. -/
private theorem mem_comap_integers_place_iff {x : X} {g : MeromorphicFunction Y} :
    g ∈ (place x).integers.comap σ.toRingHom ↔ σ g x ≠ ∞ :=
  mem_integers_place_iff

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
/-- If `σ g` takes the finite value `c` at `x` and `g` is not the constant `c`, then
`σ ((g - c)⁻¹) = (σ g - c)⁻¹` has a pole at `x`. -/
private theorem map_inv_sub_algebraMap_apply_eq_infty {g : MeromorphicFunction Y} {x : X} {c : ℂ}
    (hc : σ g x = c) (hne : g - algebraMap ℂ _ c ≠ 0) : σ (g - algebraMap ℂ _ c)⁻¹ x = ∞ := by
  rw [map_inv₀, inv_apply_eq_infty_iff ((map_ne_zero σ).mpr hne), map_sub, AlgHom.commutes]
  exact sub_algebraMap_apply_eq_zero hc

/-- If the valuation ring of the place at `y` consists of the meromorphic functions `g` on `Y` for
which `σ g` has no pole at `x`, then every `g` takes at `y` the value of `σ g` at `x`. If `g`
is not constantly `c`, the value `c` is recognized by the pole of `(g - c)⁻¹`, which `σ` carries to
the pole of `(σ g - c)⁻¹`. -/
theorem _root_.AlgHom.apply_eq_of_integers_place_eq {x : X} {y : Y}
    (h : (place y).integers = (place x).integers.comap σ.toRingHom) (g : MeromorphicFunction Y) :
    g y = σ g x := by
  have hinf : ∀ g : MeromorphicFunction Y, g y = ∞ ↔ σ g x = ∞ := fun g ↦ by
    have hg := Iff.of_eq (congrArg (g ∈ ·) h)
    rw [mem_integers_place_iff, mem_comap_integers_place_iff] at hg
    exact not_iff_not.mp hg
  rcases eq_or_ne (σ g x) ∞ with hσg | hσg
  · rw [hσg, hinf g, hσg]
  obtain ⟨c, hc⟩ := ne_infty_iff_exists.mp hσg
  rw [← hc]
  by_cases hg : g - algebraMap ℂ _ c = 0
  · exact apply_eq_of_sub_algebraMap_eq_zero hg y
  -- `σ ((g - c)⁻¹)` has a pole at `x`, so `(g - c)⁻¹` has a pole at `y` and `g - c` vanishes.
  have hzero : (g - algebraMap ℂ _ c) y = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← inv_apply_eq_infty_iff hg, hinf]
    exact map_inv_sub_algebraMap_apply_eq_infty σ hc.symm hg
  simpa using add_apply_of_eq_coe hzero (congrFun (coe_algebraMap (X := Y) c) y)

/-- **An algebra map of function fields sends each point to a point.** For every point `x` of
`X` there is a point `y` of `Y` at which each meromorphic function `g` on `Y` takes the value of
`σ g` at `x`. -/
theorem exists_forall_apply_eq (x : X) : ∃ y : Y, ∀ g : MeromorphicFunction Y, g y = σ g x := by
  have hk : ∀ c : ℂ, algebraMap ℂ (MeromorphicFunction Y) c ∈
      (place x).integers.comap σ.toRingHom := fun c ↦ by
    rw [mem_comap_integers_place_iff, AlgHom.commutes, coe_algebraMap]
    exact OnePoint.coe_ne_infty c
  -- The contracted valuation ring is proper: for a nonconstant `g` with `σ g x = c`, the function
  -- `(σ g - c)⁻¹ = σ ((g - c)⁻¹)` has a pole at `x`.
  have hA : (place x).integers.comap σ.toRingHom ≠ ⊤ := by
    intro htop
    have hmem : ∀ g : MeromorphicFunction Y, σ g x ≠ ∞ := fun g ↦
      (mem_comap_integers_place_iff σ).mp (htop ▸ ValuationSubring.mem_top g)
    have := ChartedSpace.perfectSpace (H := ℂ) (X := Y)
    obtain ⟨y₁, y₂, hy⟩ := (PerfectSpace.nontrivial Y).exists_pair_ne
    obtain ⟨g, hg⟩ := exists_apply_ne_apply_of_ne hy
    obtain ⟨c, hc⟩ := ne_infty_iff_exists.mp (hmem g)
    have hne : g - algebraMap ℂ _ c ≠ 0 := fun h0 ↦ hg <|
      (apply_eq_of_sub_algebraMap_eq_zero h0 y₁).trans
        (apply_eq_of_sub_algebraMap_eq_zero h0 y₂).symm
    exact hmem _ (map_inv_sub_algebraMap_apply_eq_infty σ hc.symm hne)
  obtain ⟨Q, hQ, -⟩ := Place.existsUnique_integers_eq isFunctionField hk hA
  exact ⟨placeEquiv.symm Q,
    σ.apply_eq_of_integers_place_eq (by rw [place_placeEquiv_symm, hQ])⟩

/-- **The map of points induced by an algebra map of function fields.** For a homomorphism of
`ℂ`-algebras `σ : M(Y) →ₐ[ℂ] M(X)`, the point `pointMap σ x` of `Y` is the unique point at which
each meromorphic function `g` on `Y` takes the value of `σ g` at `x`
(`TauCeti.RiemannSurface.MeromorphicFunction.pointMap_eq_iff`). -/
def pointMap (x : X) : Y :=
  (exists_forall_apply_eq σ x).choose

/-- **The defining property of the point map**: `g (pointMap σ x) = σ g x`. -/
@[simp]
theorem apply_pointMap (g : MeromorphicFunction Y) (x : X) : g (pointMap σ x) = σ g x :=
  (exists_forall_apply_eq σ x).choose_spec g

/-- The point map is characterized by its defining property, since meromorphic functions separate
the points of `Y`. -/
theorem pointMap_eq_iff {x : X} {y : Y} :
    pointMap σ x = y ↔ ∀ g : MeromorphicFunction Y, g y = σ g x := by
  refine ⟨fun h g ↦ h ▸ apply_pointMap σ g x, fun h ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_apply_ne_apply_of_ne hne
  exact hg ((apply_pointMap σ g x).trans (h g).symm)

/-- **The point map is continuous.** Its graph is the closed set of pairs `(x, y)` with
`g y = σ g x` for every meromorphic function `g` on `Y`, and `Y` is compact. -/
theorem continuous_pointMap : Continuous (pointMap σ) := by
  refine continuous_of_isClosed_graph ?_
  have hgraph : (pointMap σ).graph =
      ⋂ g : MeromorphicFunction Y, {p : X × Y | g p.2 = σ g p.1} := by
    ext ⟨x, y⟩
    simp only [Function.mem_graph, Set.mem_iInter, Set.mem_ofPred_eq, ← pointMap_eq_iff]
  rw [hgraph]
  exact isClosed_iInter fun g ↦
    isClosed_eq (g.continuous.comp continuous_snd) ((σ g).continuous.comp continuous_fst)

/-- The point map takes two distinct values: if it were constant with value `y`, then for a
meromorphic function `g` with a pole at `y` the function `σ g` would be the constant `∞`. -/
theorem exists_pointMap_ne : ∃ x₁ x₂ : X, pointMap σ x₁ ≠ pointMap σ x₂ := by
  by_contra! h
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨g, hg, -⟩ := exists_apply_eq_infty_and_forall_ne_infty (pointMap σ x₀)
  refine (σ g).coe_ne_infty (funext fun x ↦ ?_)
  rw [← apply_pointMap, h x x₀, hg]

/-- **An algebra map of function fields is the pullback along its point map**, once the point map
is known to be holomorphic. -/
theorem comap_pointMap (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (pointMap σ))
    (hne : ∃ x₁ x₂, pointMap σ x₁ ≠ pointMap σ x₂) : comap (pointMap σ) hφ hne = σ :=
  AlgHom.ext fun g ↦ ext fun x ↦ by rw [comap_apply, apply_pointMap]

/-- The point map of the pullback along a nonconstant holomorphic map is that map. -/
@[simp]
theorem pointMap_comap (φ : X → Y) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hne : ∃ x₁ x₂, φ x₁ ≠ φ x₂) : pointMap (comap φ hφ hne) = φ :=
  funext fun x ↦ (pointMap_eq_iff _).mpr fun g ↦ (comap_apply φ hφ hne g x).symm

/-- The point map of the identity is the identity. -/
@[simp]
theorem pointMap_id : pointMap (AlgHom.id ℂ (MeromorphicFunction X)) = id :=
  funext fun _ ↦ (pointMap_eq_iff _).mpr fun _ ↦ (rfl)

/-- **Functoriality of the point map**: the point map of a composite of algebra maps is the
composite of their point maps, in the opposite order. -/
@[simp]
theorem pointMap_comp (τ : MeromorphicFunction Z →ₐ[ℂ] MeromorphicFunction Y) :
    pointMap (σ.comp τ) = pointMap τ ∘ pointMap σ :=
  funext fun x ↦ (pointMap_eq_iff _).mpr fun g ↦ by
    rw [comp_apply, apply_pointMap, apply_pointMap, AlgHom.comp_apply]

end TauCeti.RiemannSurface.MeromorphicFunction

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-- **Automorphisms act faithfully on the function field.** For a compact connected Riemann
surface `Y`, a biholomorphism `X ≃ Y` is determined by its pullback of meromorphic functions,
since meromorphic functions on `Y` separate points. -/
theorem comapAlgEquiv_injective {X : Type*} {Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] :
    Function.Injective (comapAlgEquiv : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y (⊤ : ℕ∞) → _) := by
  intro e e' h
  ext x
  by_contra hx
  obtain ⟨f, hf⟩ := exists_apply_ne_apply_of_ne hx
  exact hf (by simpa using congr($h f x))

end TauCeti.RiemannSurface.MeromorphicFunction
