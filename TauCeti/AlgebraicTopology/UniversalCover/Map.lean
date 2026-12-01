/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient

/-!
# Maps of universal covers induced by based maps

A point of the universal cover `UniversalCover x₀` of `X` is a point `x` of `X` together with a
homotopy class of paths from `x₀` to `x`. A continuous map `f : X → Y` with `f x₀ = y₀` carries
paths from `x₀` to paths from `y₀`, compatibly with homotopies of paths, so it induces a continuous
map of universal covers

`UniversalCover x₀ → UniversalCover y₀`,  `(x, [γ]) ↦ (f x, [f ∘ γ])`

(`TauCeti.UniversalCover.map`). It lies over `f` (`TauCeti.UniversalCover.proj_map`), sends the
constant path at `x₀` to the constant path at `y₀` (`TauCeti.UniversalCover.map_mk_refl`), is
functorial in `f` (`TauCeti.UniversalCover.map_id`, `TauCeti.UniversalCover.map_map`), and is
equivariant for the actions of the fundamental groups through the induced homomorphism
`FundamentalGroup.mapOfEq f hf` (`TauCeti.UniversalCover.map_smul`).

Let `H` be a subgroup of `π₁(X, x₀)` and `H'` one of `π₁(Y, y₀)`. By equivariance, this map
descends to the quotients `UniversalCover x₀ / H → UniversalCover y₀ / H'`, the covering spaces
attached to `H` and `H'`, as soon as `f` carries `H` into `H'`
(`TauCeti.UniversalCover.SubgroupQuotient.map`). A
homeomorphism carrying `x₀` to `y₀` and `H` onto `H'` induces a homeomorphism of these covering
spaces over it (`TauCeti.UniversalCover.SubgroupQuotient.homeomorphOfEq`), which matches their
distinguished points. This is the naturality of the subgroup-to-cover direction of the
classification of covering spaces.

## Main definitions

* `TauCeti.UniversalCover.map`: the map of universal covers induced by a based map.
* `TauCeti.UniversalCover.SubgroupQuotient.map`: the induced map of the quotients by subgroups of
  the fundamental groups.
* `TauCeti.UniversalCover.SubgroupQuotient.homeomorphOfEq`: the homeomorphism of these quotients
  induced by a homeomorphism matching the subgroups.

## Main results

* `TauCeti.UniversalCover.proj_map`, `TauCeti.UniversalCover.subgroupQuotientProj_map`,
  `TauCeti.UniversalCover.subgroupQuotientProj_homeomorphOfEq`: the induced maps lie over the base
  map.
* `TauCeti.UniversalCover.map_smul`: the induced map is equivariant along
  `FundamentalGroup.mapOfEq f hf`.
* `TauCeti.UniversalCover.map_id`, `TauCeti.UniversalCover.map_map`: functoriality.

## References

* A. Hatcher, *Algebraic Topology*, Section 1.3, the construction of the covering spaces attached
  to subgroups of the fundamental group.
-/

public section
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

namespace TauCeti.UniversalCover

/-- **The map of universal covers induced by a based map** `f : X → Y` with `f x₀ = y₀`: the point
given by the class of a path `γ` from `x₀` to `x` goes to the class of the path `f ∘ γ` from `y₀`
to `f x`. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) : C(UniversalCover x₀, UniversalCover y₀) where
  toFun e := mk (f e.proj) ((e.path.map f).cast hf.symm rfl)
  continuous_toFun := by
    rw [(isQuotientMap_ofBasedPath x₀).continuous_iff]
    -- On based paths the map is `ofBasedPath` of the composite `f ∘ β`, a based path at `y₀`.
    let fβ (β : BasedPath x₀) : BasedPath y₀ :=
      ⟨f.comp β.val, by rw [ContinuousMap.comp_apply, β.property, hf]⟩
    have hfβ : Continuous fβ := BasedPath.continuous_iff.2 (f.continuous.comp continuous_eval)
    have h : (fun e : UniversalCover x₀ ↦ mk (f e.proj) ((e.path.map f).cast hf.symm rfl)) ∘
        ofBasedPath x₀ = ofBasedPath y₀ ∘ fβ := by
      funext β
      rw [Function.comp_apply, Function.comp_apply, ofBasedPath_def, ofBasedPath_def,
        ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      -- The endpoint of `fβ β` is `f β.endpoint` by definition, and the two paths agree pointwise.
      exact congrArg (mk _) (congrArg Path.Homotopic.Quotient.mk (by ext; rfl))
    rw [h]
    exact (continuous_ofBasedPath y₀).comp hfβ

/-- The induced map sends the class of a path from `x₀` to `x` to the class of its image under
`f`, read as a path from `y₀`. -/
@[simp]
theorem map_mk (f : C(X, Y)) (hf : f x₀ = y₀) (x : X) (q : Path.Homotopic.Quotient x₀ x) :
    map f hf (mk x q) = mk (f x) ((q.map f).cast hf.symm rfl) :=
  (rfl)

/-- **The induced map lies over `f`**: the endpoint of the image is the image of the endpoint. -/
@[simp]
theorem proj_map (f : C(X, Y)) (hf : f x₀ = y₀) (e : UniversalCover x₀) :
    (map f hf e).proj = f e.proj :=
  (rfl)

/-- The induced map sends the constant path at `x₀` to the constant path at `y₀`. -/
@[simp high]
theorem map_mk_refl (f : C(X, Y)) (hf : f x₀ = y₀) :
    map f hf (mk x₀ (Path.Homotopic.Quotient.refl x₀)) =
      mk y₀ (Path.Homotopic.Quotient.refl y₀) := by
  subst hf
  rw [map_mk, ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_refl]
  -- The image of the constant path is the constant path at the image point.
  exact congrArg (mk (f x₀)) (congrArg Path.Homotopic.Quotient.mk (by ext; rfl))

/-- The identity map induces the identity of the universal cover. -/
@[simp]
theorem map_id : map (ContinuousMap.id X) (rfl : ContinuousMap.id X x₀ = x₀) = .id _ := by
  ext ⟨x, q⟩ : 1
  induction q using Path.Homotopic.Quotient.ind with | mk p
  rw [map_mk, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact congrArg (mk x) (congrArg Path.Homotopic.Quotient.mk (Path.map_id p))

/-- **Functoriality**: the composite of induced maps is the map induced by the composite. -/
@[simp]
theorem map_map (g : C(Y, Z)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = z₀)
    (e : UniversalCover x₀) :
    map g hg (map f hf e) =
      map (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) e := by
  subst hf hg
  rcases e with ⟨x, q⟩
  induction q using Path.Homotopic.Quotient.ind with | mk p
  simp only [map_mk, Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_map]
  exact congrArg (mk (g (f x))) (congrArg Path.Homotopic.Quotient.mk (Path.map_map p _ _))

/-- If `g ∘ f` is the identity, then the map induced by `g` undoes the map induced by `f`. -/
theorem map_map_of_comp_eq_id (g : C(Y, X)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = x₀)
    (hgf : g.comp f = ContinuousMap.id X) (e : UniversalCover x₀) :
    map g hg (map f hf e) = e := by
  rw [map_map]
  -- The basepoint equation of the composite is a proposition, so only the map changes.
  have key : ∀ (k : C(X, X)) (hk : k x₀ = x₀), k = ContinuousMap.id X → map k hk e = e := by
    rintro k hk rfl
    exact DFunLike.congr_fun map_id e
  exact key _ _ hgf

/-- **Equivariance**: the map induced by `f` intertwines the action of `π₁(X, x₀)` on the universal
cover of `X` with the action of `π₁(Y, y₀)` on that of `Y`, through the homomorphism
`FundamentalGroup.mapOfEq f hf` induced by `f`. -/
@[simp]
theorem map_smul (f : C(X, Y)) (hf : f x₀ = y₀) (g : FundamentalGroup X x₀)
    (e : UniversalCover x₀) :
    map f hf (g • e) = FundamentalGroup.mapOfEq f hf g • map f hf e := by
  subst hf
  rcases e with ⟨x, q⟩
  rw [smul_mk, smul_mk, map_mk, map_mk, ← map_inv, FundamentalGroup.mapOfEq_apply]
  generalize g⁻¹ = g
  -- Both sides are classes of `f` applied to the concatenation of a loop and a path.
  rcases g with ⟨p⟩
  induction p using Path.Homotopic.Quotient.ind with | mk p
  induction q using Path.Homotopic.Quotient.ind with | mk q
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_map]
  exact congrArg (mk (f x)) (congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous))

/-! ### Quotients by subgroups of the fundamental group -/

namespace SubgroupQuotient

variable {H : Subgroup (FundamentalGroup X x₀)} {H' : Subgroup (FundamentalGroup Y y₀)}

/-- **The map of the covering spaces attached to subgroups**, induced by a based map
`f : X → Y` with `f x₀ = y₀` carrying the subgroup `H` of `π₁(X, x₀)` into the subgroup `H'` of
`π₁(Y, y₀)`: the map of universal covers induced by `f` descends to the quotients by `H` and
`H'`. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) (hH : H ≤ H'.comap (FundamentalGroup.mapOfEq f hf)) :
    C(SubgroupQuotient x₀ H, SubgroupQuotient y₀ H') where
  toFun := Quotient.map' (UniversalCover.map f hf) fun _ _ h ↦ by
    obtain ⟨g, rfl⟩ := h
    exact ⟨⟨_, hH g.property⟩, (map_smul f hf g.val _).symm⟩
  continuous_toFun := (UniversalCover.map f hf).continuous.quotient_map' _

/-- The induced map of subgroup quotients sends the class of a point of the universal cover to the
class of its image. -/
@[simp]
theorem map_mk (f : C(X, Y)) (hf : f x₀ = y₀)
    (hH : H ≤ H'.comap (FundamentalGroup.mapOfEq f hf)) (u : UniversalCover x₀) :
    map f hf hH (Quotient.mk'' u) = Quotient.mk'' (UniversalCover.map f hf u) :=
  (rfl)

/-- The induced map of subgroup quotients sends the distinguished point to the distinguished
point. -/
theorem map_basepoint (f : C(X, Y)) (hf : f x₀ = y₀)
    (hH : H ≤ H'.comap (FundamentalGroup.mapOfEq f hf)) :
    map f hf hH (basepoint x₀ H) = basepoint y₀ H' := by
  rw [basepoint_eq_mk, map_mk, map_mk_refl, basepoint_eq_mk]

/-- **The homeomorphism of the covering spaces attached to subgroups**, induced by a homeomorphism
`e : X ≃ₜ Y` with `e x₀ = y₀` carrying the subgroup `H` of `π₁(X, x₀)` onto the subgroup `H'` of
`π₁(Y, y₀)`. Its inverse is induced by `e.symm`. -/
def homeomorphOfEq (e : X ≃ₜ Y) (h : e x₀ = y₀)
    (hH : ∀ g, FundamentalGroup.mapOfEq (e : C(X, Y)) h g ∈ H' ↔ g ∈ H) :
    SubgroupQuotient x₀ H ≃ₜ SubgroupQuotient y₀ H' where
  toFun := map (e : C(X, Y)) h fun g hg ↦ (hH g).2 hg
  invFun := map (e.symm : C(Y, X)) (e.symm_apply_eq.mpr h.symm) fun g hg ↦ (hH _).1 <| by
    rwa [FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id _ _ _ h e.toContinuousMap_comp_symm]
  left_inv := Quotient.ind fun u ↦ congrArg Quotient.mk''
    (map_map_of_comp_eq_id _ _ h _ e.symm_comp_toContinuousMap u)
  right_inv := Quotient.ind fun u ↦ congrArg Quotient.mk''
    (map_map_of_comp_eq_id _ _ _ h e.toContinuousMap_comp_symm u)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- The homeomorphism of subgroup quotients sends the class of a point of the universal cover to
the class of its image. -/
@[simp]
theorem homeomorphOfEq_mk (e : X ≃ₜ Y) (h : e x₀ = y₀)
    (hH : ∀ g, FundamentalGroup.mapOfEq (e : C(X, Y)) h g ∈ H' ↔ g ∈ H) (u : UniversalCover x₀) :
    homeomorphOfEq e h hH (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map (e : C(X, Y)) h u) :=
  (rfl)

/-- The inverse of the homeomorphism of subgroup quotients is induced by `e.symm`. -/
@[simp]
theorem homeomorphOfEq_symm_mk (e : X ≃ₜ Y) (h : e x₀ = y₀)
    (hH : ∀ g, FundamentalGroup.mapOfEq (e : C(X, Y)) h g ∈ H' ↔ g ∈ H) (u : UniversalCover y₀) :
    (homeomorphOfEq e h hH).symm (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map (e.symm : C(Y, X)) (e.symm_apply_eq.mpr h.symm) u) :=
  (rfl)

/-- The homeomorphism of subgroup quotients matches the distinguished points. -/
theorem homeomorphOfEq_basepoint (e : X ≃ₜ Y) (h : e x₀ = y₀)
    (hH : ∀ g, FundamentalGroup.mapOfEq (e : C(X, Y)) h g ∈ H' ↔ g ∈ H) :
    homeomorphOfEq e h hH (basepoint x₀ H) = basepoint y₀ H' :=
  map_basepoint _ _ fun g hg ↦ (hH g).2 hg

end SubgroupQuotient

/-- **The induced map of subgroup quotients lies over the base map.** -/
@[simp]
theorem subgroupQuotientProj_map {H : Subgroup (FundamentalGroup X x₀)}
    {H' : Subgroup (FundamentalGroup Y y₀)} (f : C(X, Y)) (hf : f x₀ = y₀)
    (hH : H ≤ H'.comap (FundamentalGroup.mapOfEq f hf)) (q : SubgroupQuotient x₀ H) :
    subgroupQuotientProj y₀ H' (SubgroupQuotient.map f hf hH q) =
      f (subgroupQuotientProj x₀ H q) := by
  induction q using Quotient.ind
  rw [← Quotient.mk''_eq_mk, SubgroupQuotient.map_mk, subgroupQuotientProj_mk,
    subgroupQuotientProj_mk, proj_map]

/-- **The induced homeomorphism of subgroup quotients lies over the base homeomorphism.** -/
@[simp]
theorem subgroupQuotientProj_homeomorphOfEq {H : Subgroup (FundamentalGroup X x₀)}
    {H' : Subgroup (FundamentalGroup Y y₀)} (e : X ≃ₜ Y) (h : e x₀ = y₀)
    (hH : ∀ g, FundamentalGroup.mapOfEq (e : C(X, Y)) h g ∈ H' ↔ g ∈ H)
    (q : SubgroupQuotient x₀ H) :
    subgroupQuotientProj y₀ H' (SubgroupQuotient.homeomorphOfEq e h hH q) =
      e (subgroupQuotientProj x₀ H q) :=
  subgroupQuotientProj_map _ h (fun g hg ↦ (hH g).2 hg) q

end TauCeti.UniversalCover
