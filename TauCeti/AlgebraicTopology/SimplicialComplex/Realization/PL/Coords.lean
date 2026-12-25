/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.PL
public import TauCeti.Topology.PL.Map

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Maps of realizations that are PL in barycentric coordinates

A point of the realization of a complex on the vertex type `ι` has barycentric coordinates in the
ambient space `ι → ℝ`. A map `H : Realization K → Realization L` is *PL on `S` in barycentric
coordinates* (`TauCeti.AbstractSimplicialComplex.IsPLOnCoords H S`) when on the coordinate image
of `S` it agrees with an ambient map `(ι → ℝ) → (κ → ℝ)` that is `TauCeti.IsPLOn` there; this is
the convention of `PreAbstractSimplicialComplex.PLHomeomorphic`. A homeomorphism of realizations
is *bi-PL* (`TauCeti.AbstractSimplicialComplex.IsPLHomeomorph`) when it and its inverse are PL on
the whole realization. Both notions are closed under identity, composition and, for bi-PL
homeomorphisms, inverse, and a bi-PL homeomorphism witnesses `PLHomeomorphic`
(`TauCeti.AbstractSimplicialComplex.IsPLHomeomorph.plHomeomorphic`).

On a finite vertex type, the realization of a simplicial map is the restriction of a continuous
linear map of the ambient spaces, which pushes weights forward along the vertex map
(`Finsupp.lmapDomain` read through `Finsupp.linearEquivFunOnFinite`), so it is PL in barycentric
coordinates (`SimplicialMap.isPLOnCoords_realizationMap`). The realization of a simplicial
isomorphism is a bi-PL homeomorphism for arbitrary vertex types
(`SimplicialMap.isPLHomeomorph_realizationHomeomorph`), by the coordinate formulas of
`SimplicialMap.exists_isPiecewiseAffineOn_realizationHomeomorph`.

## Main declarations

* `TauCeti.AbstractSimplicialComplex.IsPLOnCoords`, `isPLOnCoords_iff`, `IsPLOnCoords.mono`,
  `isPLOnCoords_id`, `IsPLOnCoords.comp`.
* `TauCeti.AbstractSimplicialComplex.IsPLHomeomorph`, `isPLHomeomorph_iff`,
  `IsPLHomeomorph.refl`, `IsPLHomeomorph.symm`, `IsPLHomeomorph.trans`,
  `IsPLHomeomorph.plHomeomorphic`.
* `PreAbstractSimplicialComplex.SimplicialMap.isPLOnCoords_realizationMap`,
  `isPLHomeomorph_realizationHomeomorph`.

## References

* Y. Wei, *Framed combinatorial constructions of embedded manifolds*, transfer thesis (the
  bi-PL notions are adapted from the order-cell maps of realizations of truss bundles).
-/

public section

noncomputable section

open Set

namespace TauCeti.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

variable {ι κ μ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {M : AbstractSimplicialComplex μ}

/-- `H` is **PL on `S` in barycentric coordinates**: on the coordinate image of `S` it agrees with
an ambient map `(ι → ℝ) → (κ → ℝ)` that is PL there. -/
def IsPLOnCoords (H : Realization K → Realization L) (S : Set (Realization K)) : Prop :=
  ∃ f : (ι → ℝ) → (κ → ℝ), TauCeti.IsPLOn f ((fun x : Realization K => (x.val : ι → ℝ)) '' S) ∧
    ∀ x ∈ S, f x.val = (H x).val

/-- The defining characterization of `IsPLOnCoords`: an ambient map PL on the coordinate image of
`S` that agrees with `H` on `S`. -/
theorem isPLOnCoords_iff {H : Realization K → Realization L} {S : Set (Realization K)} :
    IsPLOnCoords H S ↔
      ∃ f : (ι → ℝ) → (κ → ℝ),
        TauCeti.IsPLOn f ((fun x : Realization K => (x.val : ι → ℝ)) '' S) ∧
          ∀ x ∈ S, f x.val = (H x).val :=
  Iff.rfl

/-- A map PL in barycentric coordinates on `S` is so on every subset of `S`. -/
theorem IsPLOnCoords.mono {H : Realization K → Realization L} {S S' : Set (Realization K)}
    (h : IsPLOnCoords H S) (hS : S' ⊆ S) : IsPLOnCoords H S' :=
  let ⟨f, hf, hfH⟩ := h
  ⟨f, hf.mono (image_mono hS), fun x hx => hfH x (hS hx)⟩

/-- The identity is PL in barycentric coordinates. -/
theorem isPLOnCoords_id (S : Set (Realization K)) : IsPLOnCoords id S :=
  ⟨id, TauCeti.isPLOn_id _, fun _ _ => rfl⟩

/-- Maps that are PL in barycentric coordinates compose. -/
theorem IsPLOnCoords.comp {G : Realization L → Realization M} {H : Realization K → Realization L}
    {S : Set (Realization K)} {T : Set (Realization L)} (hG : IsPLOnCoords G T)
    (hH : IsPLOnCoords H S) (hST : MapsTo H S T) : IsPLOnCoords (G ∘ H) S := by
  obtain ⟨g, hg, hgG⟩ := hG
  obtain ⟨f, hf, hfH⟩ := hH
  refine ⟨g ∘ f, hg.comp hf ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨H x, hST hx, (hfH x hx).symm⟩
  · simp only [Function.comp_apply, hfH x hx, hgG _ (hST hx)]

/-- A homeomorphism of realizations is **bi-PL** when it and its inverse are PL in barycentric
coordinates on the whole realization. -/
def IsPLHomeomorph (H : Realization K ≃ₜ Realization L) : Prop :=
  IsPLOnCoords H univ ∧ IsPLOnCoords H.symm univ

/-- The defining characterization of `IsPLHomeomorph`: both directions are PL in barycentric
coordinates on the whole realization. -/
theorem isPLHomeomorph_iff {H : Realization K ≃ₜ Realization L} :
    IsPLHomeomorph H ↔ IsPLOnCoords H univ ∧ IsPLOnCoords H.symm univ :=
  Iff.rfl

/-- The identity homeomorphism is bi-PL. -/
theorem IsPLHomeomorph.refl : IsPLHomeomorph (Homeomorph.refl (Realization K)) :=
  ⟨isPLOnCoords_id _, isPLOnCoords_id _⟩

/-- The inverse of a bi-PL homeomorphism is bi-PL. -/
theorem IsPLHomeomorph.symm {H : Realization K ≃ₜ Realization L} (h : IsPLHomeomorph H) :
    IsPLHomeomorph H.symm :=
  ⟨h.2, h.1⟩

/-- Bi-PL homeomorphisms compose. -/
theorem IsPLHomeomorph.trans {H : Realization K ≃ₜ Realization L}
    {G : Realization L ≃ₜ Realization M} (hH : IsPLHomeomorph H) (hG : IsPLHomeomorph G) :
    IsPLHomeomorph (H.trans G) :=
  ⟨hG.1.comp hH.1 (mapsTo_univ _ _), hH.2.comp hG.2 (mapsTo_univ _ _)⟩

/-- Complexes with a bi-PL homeomorphism between their realizations are PL homeomorphic. -/
theorem IsPLHomeomorph.plHomeomorphic {H : Realization K ≃ₜ Realization L}
    (h : IsPLHomeomorph H) :
    PreAbstractSimplicialComplex.PLHomeomorphic K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex := by
  obtain ⟨⟨f, hf, hfH⟩, ⟨g, hg, hgH⟩⟩ := h
  rw [image_univ] at hf hg
  exact .of_homeomorph_realization H f g hf hg (fun x => hfH x trivial) fun y => hgH y trivial

end TauCeti.AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open AbstractSimplicialComplex Realization TauCeti.AbstractSimplicialComplex

variable {α β : Type*} [DecidableEq β]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- On a finite vertex type, the realization of a simplicial map is PL in barycentric
coordinates: it is the restriction of the continuous linear map pushing weights forward along the
vertex map. -/
theorem isPLOnCoords_realizationMap [Finite α]
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (S : Set (Realization K)) : IsPLOnCoords f.realizationMap S := by
  let F : (α → ℝ) →ₗ[ℝ] (β → ℝ) := Finsupp.lcoeFun ∘ₗ Finsupp.lmapDomain ℝ ℝ f ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ α).symm.toLinearMap
  refine ⟨F, TauCeti.isPLOn_continuousAffineMap
    (LinearMap.toContinuousLinearMap F).toContinuousAffineMap _, fun x _ => ?_⟩
  simp [F, realizationMap_val]

/-- The realization of a simplicial isomorphism is a bi-PL homeomorphism. The vertex types need
not be finite. -/
theorem isPLHomeomorph_realizationHomeomorph [DecidableEq α]
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f = id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) :
    IsPLHomeomorph (f.realizationHomeomorph g hgf hfg) := by
  obtain ⟨F, G, hF, hG, hf, hg⟩ := exists_isPiecewiseAffineOn_realizationHomeomorph f g hgf hfg
  exact ⟨⟨F, by rw [image_univ]; exact hF.isPLOn, fun x _ => hf x⟩,
    ⟨G, by rw [image_univ]; exact hG.isPLOn, fun y _ => hg y⟩⟩

end PreAbstractSimplicialComplex.SimplicialMap
