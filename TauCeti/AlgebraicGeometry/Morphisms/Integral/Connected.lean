/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.RingTheory.KrullDimension.Zero

/-!
# Rigidity of morphisms into an integral scheme over a totally disconnected base

A scheme integral over a totally disconnected scheme, for instance over the spectrum of a field, is
totally disconnected (`AlgebraicGeometry.Scheme.Hom.totallyDisconnectedSpace_of_isIntegralHom`).
Therefore two morphisms over the base from a reduced scheme `X` into such a scheme are equal as soon
as they agree at one point of each connected component of `X`
(`TauCeti.AlgebraicGeometry.ext_of_isReduced_of_isIntegralHom`). It is enough that the fibre product
of the target with itself be totally disconnected
(`TauCeti.AlgebraicGeometry.ext_of_isReduced_of_totallyDisconnectedSpace_pullback`).

The analogous statement for unramified morphisms, over any base and with `X` possibly nonreduced, is
`TauCeti.AlgebraicGeometry.ext_of_preconnectedSpace_of_formallyUnramified`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- A scheme integral over a totally disconnected scheme is totally disconnected. -/
theorem AlgebraicGeometry.Scheme.Hom.totallyDisconnectedSpace_of_isIntegralHom {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIntegralHom f] [TotallyDisconnectedSpace Y] : TotallyDisconnectedSpace X := by
  refine ⟨fun C _ hC x hx y hy ↦ ?_⟩
  -- the fibre `F` over `f x` is the spectrum of a ring of dimension zero
  let F := f.fiber (f x)
  have : T1Space F := f.t1Space_fiber_of_isIntegralHom_fiberToSpecResidueField (f x)
  -- here and below, the underlying space of `Spec R` is the prime spectrum of `R`, by definition
  have : T1Space (PrimeSpectrum Γ(F, ⊤)) := F.isoSpec.hom.homeomorph.t1Space
  have : Ring.KrullDimLE 0 Γ(F, ⊤) := .mk₀ fun I hI ↦
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨I, hI⟩).mp isClosed_singleton
  have : TotallyDisconnectedSpace (Spec Γ(F, ⊤)) :=
    inferInstanceAs (TotallyDisconnectedSpace (PrimeSpectrum Γ(F, ⊤)))
  have : TotallyDisconnectedSpace F := F.isoSpec.inv.homeomorph.totallyDisconnectedSpace
  have hF : IsTotallyDisconnected (f ⁻¹' {f x}) :=
    f.range_fiberι (f x) ▸ (f.fiberι (f x)).isEmbedding.isTotallyDisconnected_range.mpr ‹_›
  -- a connected subset of `X` lies in one fibre
  exact hF C (fun z hz ↦ (hC.image f f.continuous.continuousOn).subsingleton
    (Set.mem_image_of_mem f hz) (Set.mem_image_of_mem f hx)) hC hx hy

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}} [IsReduced X] {ι : Type*} {W : ι → Scheme.{u}}

/-- **Rigidity over a totally disconnected fibre product.** Let `X` be reduced and `s : Y ⟶ Z` a
morphism such that `Y ×[Z] Y` is totally disconnected. Two morphisms `X ⟶ Y` over the same morphism
to `Z` are equal if they agree on a family of test schemes `q i : W i ⟶ X` whose images meet every
connected component of `X`. The main case is that of `s` integral and `Z` totally disconnected
(`ext_of_isReduced_of_isIntegralHom`). -/
theorem ext_of_isReduced_of_totallyDisconnectedSpace_pullback {f g : X ⟶ Y} (s : Y ⟶ Z)
    [TotallyDisconnectedSpace ↥(pullback s s)] (h : f ≫ s = g ≫ s) (q : ∀ i, W i ⟶ X)
    (hq : ∀ x : X, ∃ i, ∃ w : W i, q i w ∈ connectedComponent x)
    (hfg : ∀ i, q i ≫ f = q i ≫ g) : f = g := by
  -- `(f, g)` is constant on connected components, so its image lies in the diagonal
  let d : X ⟶ pullback s s := pullback.lift f g h
  obtain ⟨k, hk⟩ := d.exists_comp_eq_of_isImmersion_of_range_subset (pullback.diagonal s) <| by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, w, hw⟩ := hq x
    have hqd : q i ≫ d = (q i ≫ f) ≫ pullback.diagonal s := by
      ext1 <;> simp [d, hfg i]
    refine ⟨(q i ≫ f) w, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hqd, Scheme.Hom.comp_apply]
    exact d.continuous.image_eq_of_connectedComponent_eq _ _ (connectedComponent_eq hw).symm
  -- so `(f, g)` factors through the diagonal, as `X` is reduced
  have hf : k = f := by simpa [d] using congr($hk ≫ pullback.fst s s)
  have hg : k = g := by simpa [d] using congr($hk ≫ pullback.snd s s)
  exact hf.symm.trans hg

/-- **Morphisms from a reduced scheme into an integral scheme over a totally disconnected base are
determined at one point of each connected component.** Let `X` be reduced and `s : Y ⟶ Z` integral
with `Z` totally disconnected, for instance the spectrum of a field. Two morphisms `X ⟶ Y` over the
same morphism to `Z` are equal if they agree on a family of test schemes `q i : W i ⟶ X` whose
images meet every connected component of `X`. -/
theorem ext_of_isReduced_of_isIntegralHom {f g : X ⟶ Y} (s : Y ⟶ Z) [IsIntegralHom s]
    [TotallyDisconnectedSpace Z] (h : f ≫ s = g ≫ s) (q : ∀ i, W i ⟶ X)
    (hq : ∀ x : X, ∃ i, ∃ w : W i, q i w ∈ connectedComponent x)
    (hfg : ∀ i, q i ≫ f = q i ≫ g) : f = g :=
  have := (pullback.fst s s ≫ s).totallyDisconnectedSpace_of_isIntegralHom
  ext_of_isReduced_of_totallyDisconnectedSpace_pullback s h q hq hfg

end TauCeti.AlgebraicGeometry
