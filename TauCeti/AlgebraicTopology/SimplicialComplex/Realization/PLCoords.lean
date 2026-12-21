/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.PL
public import TauCeti.Topology.PL.Map

/-!
# Maps of realizations that are PL in barycentric coordinates

A point of the realization of a complex on the vertex type `ι` has barycentric coordinates in the
ambient space `ι → ℝ`. A map `H : Realization K → Realization L` is *PL on `S` in barycentric
coordinates* (`Realization.IsPLOnCoords H S`) when on the coordinate image of `S` it agrees with
an ambient map `(ι → ℝ) → (κ → ℝ)` that is `TauCeti.IsPLOn` there; this is the convention of
`PreAbstractSimplicialComplex.PLHomeomorphic`. A homeomorphism of realizations is *bi-PL*
(`Realization.IsPLHomeomorph`) when it and its inverse are PL on the whole realization. Both
notions are closed under identity, composition and, for bi-PL homeomorphisms, inverse, and a
bi-PL homeomorphism witnesses `PLHomeomorphic` (`Realization.IsPLHomeomorph.plHomeomorphic`).

On a finite vertex type, the realization of a simplicial map is the restriction of a continuous
linear map of the ambient spaces, which pushes weights forward along the vertex map
(`SimplicialMap.pushCoords`), so it is PL in barycentric coordinates
(`SimplicialMap.isPLOnCoords_realizationMap`), and the realization of a simplicial isomorphism is
a bi-PL homeomorphism (`SimplicialMap.isPLHomeomorph_realizationHomeomorph`).

## Main declarations

* `AbstractSimplicialComplex.Realization.IsPLOnCoords`, `IsPLOnCoords.mono`, `isPLOnCoords_id`,
  `IsPLOnCoords.comp`.
* `AbstractSimplicialComplex.Realization.IsPLHomeomorph`, `IsPLHomeomorph.refl`,
  `IsPLHomeomorph.symm`, `IsPLHomeomorph.trans`, `IsPLHomeomorph.plHomeomorphic`.
* `PreAbstractSimplicialComplex.SimplicialMap.pushCoords`, `pushCoords_val`,
  `isPLOnCoords_realizationMap`, `isPLHomeomorph_realizationHomeomorph`.
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex.Realization

variable {ι κ μ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {M : AbstractSimplicialComplex μ}

/-- `H` is **PL on `S` in barycentric coordinates**: on the coordinate image of `S` it agrees with
an ambient map `(ι → ℝ) → (κ → ℝ)` that is PL there. -/
def IsPLOnCoords (H : Realization K → Realization L) (S : Set (Realization K)) : Prop :=
  ∃ f : (ι → ℝ) → (κ → ℝ), TauCeti.IsPLOn f ((fun x : Realization K => (x.val : ι → ℝ)) '' S) ∧
    ∀ x ∈ S, f x.val = (H x).val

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

end AbstractSimplicialComplex.Realization

namespace PreAbstractSimplicialComplex.SimplicialMap

open AbstractSimplicialComplex Realization

variable {α β : Type*} [DecidableEq β]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

section Fintype

variable [Fintype α]

/-- The **ambient coordinate map** of a simplicial map on a finite vertex type: push a weight
function forward along the vertex map, adding over fibres. -/
def pushCoords
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (α → ℝ) →L[ℝ] (β → ℝ) :=
  ∑ a, (ContinuousLinearMap.single ℝ (fun _ : β => ℝ) (f a)).comp (ContinuousLinearMap.proj a)

/-- The `b`-coordinate of the pushed weights is the total weight of the fibre over `b`. -/
theorem pushCoords_apply
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (w : α → ℝ) (b : β) : f.pushCoords w b = ∑ a, if f a = b then w a else 0 := by
  simp [pushCoords, Pi.single_apply, eq_comm (a := b)]

/-- On a finite vertex type, the realization of a simplicial map is the restriction of its
ambient coordinate map. -/
theorem pushCoords_val
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (x : Realization K) : f.pushCoords x.val = (f.realizationMap x).val := by
  funext b
  rw [pushCoords_apply, realizationMap_val, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
    ← Finset.sum_subset (Finset.subset_univ x.val.support) fun a _ ha => by
      simp [Finsupp.notMem_support_iff.mp ha]]
  exact Finset.sum_congr rfl fun a _ => by simp only [Finsupp.single_apply, eq_comm (a := b)]

end Fintype

/-- On a finite vertex type, the realization of a simplicial map is PL in barycentric
coordinates. -/
theorem isPLOnCoords_realizationMap [Finite α]
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (S : Set (Realization K)) : IsPLOnCoords f.realizationMap S :=
  have := Fintype.ofFinite α
  ⟨f.pushCoords, TauCeti.isPLOn_continuousAffineMap f.pushCoords.toContinuousAffineMap _,
    fun x _ => f.pushCoords_val x⟩

/-- On finite vertex types, the realization of a simplicial isomorphism is a bi-PL
homeomorphism. -/
theorem isPLHomeomorph_realizationHomeomorph [DecidableEq α] [Finite α] [Finite β]
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f = id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) :
    IsPLHomeomorph (f.realizationHomeomorph g hgf hfg) :=
  ⟨by simpa only [show ⇑(f.realizationHomeomorph g hgf hfg) = f.realizationMap from
      funext (realizationHomeomorph_apply f g hgf hfg)] using f.isPLOnCoords_realizationMap univ,
    by simpa only [show ⇑(f.realizationHomeomorph g hgf hfg).symm = g.realizationMap from
      funext (realizationHomeomorph_symm_apply f g hgf hfg)] using
        g.isPLOnCoords_realizationMap univ⟩

end PreAbstractSimplicialComplex.SimplicialMap
