/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic

/-!
# Homotopy invariance of the James reduced product

The James reduced product `J X` of a pointed space `(X, x₀)` is functorial in based continuous maps
(`TauCeti.JamesReducedProduct.map`). This file shows that the functor `J` is homotopy invariant:

* a based homotopy `H` from `f` to `g`, that is a homotopy fixing the basepoint, induces the
  homotopy `(t, w) ↦ J(H t) w` from `J f` to `J g`
  (`TauCeti.JamesReducedProduct.mapHomotopy`). At every time it is a continuous monoid
  homomorphism, and it preserves each stage `J_r X` of the word-length filtration
  (`TauCeti.JamesReducedProduct.mapsTo_mapHomotopy_filtration`). So based homotopic maps induce
  maps of James reduced products that are homotopic through continuous monoid homomorphisms
  (`TauCeti.JamesReducedProduct.map_homotopicWith`);
* consequently, a based homotopy equivalence `X ≃ Y` induces a homotopy equivalence
  `J X ≃ₕ J Y` (`TauCeti.JamesReducedProduct.mapHomotopyEquiv`).

No separation or connectivity hypothesis is needed. The topology of `J X` is the final topology of
the maps from the compactly generated powers of `X`, and its product with the unit interval carries
the final topology of the induced maps, because the unit interval is locally compact
(`TauCeti.JamesReducedProduct.continuous_prod_iff`). By the second point, the homotopy type of
`J X` depends only on the based homotopy type of `(X, x₀)`.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

open Set unitInterval ContinuousMap

universe u

namespace TauCeti

namespace JamesReducedProduct

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- At the time `t`, the curried homotopy `H.curry t` sends `x` to `H (t, x)`. -/
private theorem homotopyWith_curry_apply {P : C(X, Y) → Prop} {f g : C(X, Y)}
    (H : f.HomotopyWith g P) (t : I) (x : X) : H.curry t x = H (t, x) :=
  rfl

/-- At each time, a homotopy fixing the basepoint `x₀`, starting at a map sending `x₀` to `y₀`, is
a based map. -/
theorem curry_apply_basepoint {f g : C(X, Y)} (H : f.HomotopyRel g {x₀})
    (hf : f x₀ = y₀) (t : I) : H.curry t x₀ = y₀ := by
  rw [homotopyWith_curry_apply, H.eq_fst t rfl, hf]

/-- The map `J(H t) : J X → J Y` induced by a based homotopy `H` at the time `t` sends a letter `x`
to the letter `H (t, x)`. -/
private theorem map_curry_letter {f g : C(X, Y)} (H : f.HomotopyRel g {x₀}) (hf : f x₀ = y₀)
    (t : I) (x : X) :
    map (H.curry t) (curry_apply_basepoint H hf t) (letter x : JamesReducedProduct X x₀) =
      letter (H (t, x)) := by
  rw [map_letter, homotopyWith_curry_apply]

/-- The **homotopy invariance** of the James reduced product: a based homotopy `H` from `f` to `g`
induces the homotopy `(t, w) ↦ J(H t) w` from `J f` to `J g`, through continuous monoid
homomorphisms `J X → J Y`. -/
def mapHomotopy {f g : C(X, Y)} (H : f.HomotopyRel g {x₀}) (hf : f x₀ = y₀) (hg : g x₀ = y₀) :
    (map f hf).toContinuousMap.HomotopyWith (map g hg).toContinuousMap
      (· ∈ range ContinuousMonoidHom.toContinuousMap) where
  toFun p := map (H.curry p.1) (curry_apply_basepoint H hf p.1) p.2
  continuous_toFun := by
    -- Test continuity on `J X × I`, which carries the final topology of the maps `S × I → J X × I`
    -- induced by the continuous families of words `S → Xⁿ` over compact Hausdorff spaces `S`.
    have h : Continuous fun p : JamesReducedProduct X x₀ × I =>
        map (H.curry p.2) (curry_apply_basepoint H hf p.2) p.1 :=
      continuous_prod_iff.2 fun n S v => by
        simp only [map_mk, Function.comp_def, homotopyWith_curry_apply]
        exact continuous_mk (by fun_prop)
    exact h.comp continuous_swap
  map_zero_left w := by
    refine DFunLike.congr_fun (hom_ext fun x _ => ?_) w
    rw [map_curry_letter H hf, H.apply_zero, map_letter f hf]
  map_one_left w := by
    refine DFunLike.congr_fun (hom_ext fun x _ => ?_) w
    rw [map_curry_letter H hf, H.apply_one, map_letter g hg]
  prop' t := ⟨map (H.curry t) (curry_apply_basepoint H hf t), rfl⟩

/-- At the time `t`, the homotopy `TauCeti.JamesReducedProduct.mapHomotopy` induced by a based
homotopy `H` is the continuous monoid homomorphism `J(H t)`. -/
theorem mapHomotopy_apply {f g : C(X, Y)} (H : f.HomotopyRel g {x₀}) (hf : f x₀ = y₀)
    (hg : g x₀ = y₀) (t : I) (w : JamesReducedProduct X x₀) :
    mapHomotopy H hf hg (t, w) =
      map (H.curry t) (curry_apply_basepoint H hf t) w :=
  (rfl)

/-- The homotopy induced by a based homotopy sends a letter `x` at the time `t` to the letter
`H (t, x)`. -/
@[simp]
theorem mapHomotopy_letter {f g : C(X, Y)} (H : f.HomotopyRel g {x₀}) (hf : f x₀ = y₀)
    (hg : g x₀ = y₀) (t : I) (x : X) :
    mapHomotopy H hf hg (t, letter x) = letter (H (t, x)) := by
  rw [mapHomotopy_apply, map_curry_letter H hf]

/-- The homotopy induced by a based homotopy sends the reduced word of `v : Fin n → X` at the time
`t` to the reduced word of `i ↦ H (t, v i)`. -/
@[simp]
theorem mapHomotopy_mk {f g : C(X, Y)} (H : f.HomotopyRel g {x₀}) (hf : f x₀ = y₀)
    (hg : g x₀ = y₀) (t : I) {n : ℕ} (v : Fin n → X) :
    mapHomotopy H hf hg (t, mk v) = mk fun i => H (t, v i) := by
  simp [mapHomotopy_apply, Function.comp_def]

/-- The homotopy induced by a based homotopy preserves, at every time, each stage `J_r` of the
word-length filtration. -/
theorem mapsTo_mapHomotopy_filtration {f g : C(X, Y)} (H : f.HomotopyRel g {x₀})
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) (t : I) (r : ℕ) :
    MapsTo (fun w => mapHomotopy H hf hg (t, w)) (filtration X x₀ r) (filtration Y y₀ r) :=
  fun w hw => by
    simpa only [mapHomotopy_apply] using mapsTo_map_filtration _ _ r hw

/-- **Based homotopic maps induce homotopic maps of James reduced products**: if `f` and `g` are
homotopic relative to the basepoint, then `J f` and `J g` are homotopic through continuous monoid
homomorphisms. -/
theorem map_homotopicWith {f g : C(X, Y)} (h : f.HomotopicRel g {x₀}) (hf : f x₀ = y₀)
    (hg : g x₀ = y₀) :
    (map f hf).toContinuousMap.HomotopicWith (map g hg).toContinuousMap
      (· ∈ range ContinuousMonoidHom.toContinuousMap) :=
  h.map fun H => mapHomotopy H hf hg

/-- **A based homotopy equivalence induces a homotopy equivalence of James reduced products**: for
based maps `f : X → Y` and `g : Y → X` whose composites are homotopic to the identities relative to
the basepoints, `J f : J X → J Y` is a homotopy equivalence with homotopy inverse `J g`. -/
def mapHomotopyEquiv (f : C(X, Y)) (hf : f x₀ = y₀) (g : C(Y, X)) (hg : g y₀ = x₀)
    (hgf : (g.comp f).HomotopicRel (.id X) {x₀}) (hfg : (f.comp g).HomotopicRel (.id Y) {y₀}) :
    JamesReducedProduct X x₀ ≃ₕ JamesReducedProduct Y y₀ where
  toFun := (map f hf).toContinuousMap
  invFun := (map g hg).toContinuousMap
  left_inv := by
    obtain ⟨H⟩ := map_homotopicWith hgf (by rw [comp_apply, hf, hg]) (id_apply x₀)
    -- `map_id` is stated for the proof `rfl`; any other proof gives the same map.
    rw [map_comp g hg f hf, show map (.id X) (id_apply x₀) = .id _ from map_id] at H
    exact ⟨H.toHomotopy⟩
  right_inv := by
    obtain ⟨H⟩ := map_homotopicWith hfg (by rw [comp_apply, hg, hf]) (id_apply y₀)
    rw [map_comp f hf g hg, show map (.id Y) (id_apply y₀) = .id _ from map_id] at H
    exact ⟨H.toHomotopy⟩

/-- The homotopy equivalence induced by a based homotopy equivalence is `J f`. -/
@[simp]
theorem coe_mapHomotopyEquiv (f : C(X, Y)) (hf : f x₀ = y₀) (g : C(Y, X)) (hg : g y₀ = x₀)
    (hgf : (g.comp f).HomotopicRel (.id X) {x₀}) (hfg : (f.comp g).HomotopicRel (.id Y) {y₀}) :
    ⇑(mapHomotopyEquiv f hf g hg hgf hfg) = map f hf :=
  ContinuousMonoidHom.coe_toContinuousMap _

/-- The homotopy inverse of the homotopy equivalence induced by a based homotopy equivalence is
`J g`. -/
@[simp]
theorem coe_mapHomotopyEquiv_symm (f : C(X, Y)) (hf : f x₀ = y₀) (g : C(Y, X))
    (hg : g y₀ = x₀) (hgf : (g.comp f).HomotopicRel (.id X) {x₀})
    (hfg : (f.comp g).HomotopicRel (.id Y) {y₀}) :
    ⇑(mapHomotopyEquiv f hf g hg hgf hfg).symm = map g hg :=
  ContinuousMonoidHom.coe_toContinuousMap _

end JamesReducedProduct

end TauCeti
