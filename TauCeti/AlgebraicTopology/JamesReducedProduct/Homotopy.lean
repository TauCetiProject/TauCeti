/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic
public import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Pointed homotopies and the James reduced product

A pointed homotopy induces a homotopy through continuous monoid homomorphisms of James
reduced products (`TauCeti.JamesReducedProduct.map_homotopicWith`). At time `t` we apply the
same time slice to every letter. Although letters can disappear as they hit the basepoint,
the resulting word varies continuously, and its length never exceeds the original length.

Consequently a change of pointed model by a pointed homotopy equivalence induces a homotopy
equivalence both on the entire reduced product and on each stage of the word filtration.
We use the compactly generated word topology of `TauCeti.JamesReducedProduct`; neither space
needs to be a CW complex.

## References

* I. M. James, *Reduced product spaces*, Annals of Mathematics 62 (1955), 170–197.
* The time-slice construction and names follow the proposal in TauCeti PR #56186.
-/

public section

noncomputable section

open scoped unitInterval
open ContinuousMap

universe u

namespace TauCeti.JamesReducedProduct

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

section Homotopy

variable {f g : C(X, Y)} (hf : f x₀ = y₀) (H : f.HomotopyRel g {x₀})

/-- The homotopy through continuous monoid homomorphisms induced by a pointed homotopy.
The second endpoint is based because the homotopy fixes the basepoint. -/
def mapHomotopy :
    (map f hf).toContinuousMap.HomotopyWith
      (map g (HomotopicRel.snd_apply_eq ⟨H⟩ hf)).toContinuousMap
      (· ∈ Set.range ContinuousMonoidHom.toContinuousMap) where
  toFun p := map (H.toHomotopy.curry p.1) (H.curry_apply_eq hf p.1) p.2
  continuous_toFun := by
    -- Move the interval to the right to test continuity on compact families of words.
    suffices h : Continuous fun p : JamesReducedProduct X x₀ × I ↦
        map (H.toHomotopy.curry p.2) (H.curry_apply_eq hf p.2) p.1 from
      h.comp continuous_swap
    refine continuous_prod_iff.2 fun n S v ↦ ?_
    simp only [map_mk]
    -- Evaluation of the curried homotopy is definitionally evaluation on a pair.
    exact continuous_mk (continuous_pi fun i ↦ H.continuous.comp
      (continuous_snd.prodMk ((continuous_apply i).comp (v.continuous.comp continuous_fst))))
  map_zero_left w := by simp
  map_one_left w := by simp
  prop' t := ⟨map (H.toHomotopy.curry t) (H.curry_apply_eq hf t), rfl⟩

@[simp]
theorem mapHomotopy_apply (p : I × JamesReducedProduct X x₀) :
    mapHomotopy hf H p =
      map (H.toHomotopy.curry p.1) (H.curry_apply_eq hf p.1) p.2 :=
  (rfl)

/-- Every time slice of the induced homotopy preserves each word-length bound. -/
theorem mapsTo_mapHomotopy_filtration (t : I) (r : ℕ) :
    Set.MapsTo (fun w ↦ mapHomotopy hf H (t, w)) (filtration X x₀ r) (filtration Y y₀ r) := by
  simp only [mapHomotopy_apply]
  exact mapsTo_map_filtration (H.toHomotopy.curry t) (H.curry_apply_eq hf t) r

/-- Pointed homotopic maps induce homotopic monoid maps of James reduced products. -/
theorem map_homotopicWith (h : f.HomotopicRel g {x₀}) :
    (map f hf).toContinuousMap.HomotopicWith
      (map g (h.snd_apply_eq hf)).toContinuousMap
      (· ∈ Set.range ContinuousMonoidHom.toContinuousMap) :=
  h.map (mapHomotopy hf)

/-- Pointed homotopic maps induce maps of James reduced products which are homotopic relative to the
empty word, since every time slice of the induced homotopy is a monoid homomorphism. -/
theorem homotopicRel_map (h : f.HomotopicRel g {x₀}) :
    (map f hf).toContinuousMap.HomotopicRel (map g (h.snd_apply_eq hf)).toContinuousMap {1} := by
  obtain ⟨H⟩ := h
  refine ⟨⟨(mapHomotopy hf H).toHomotopy, ?_⟩⟩
  rintro t _ rfl
  -- Both sides are values of a monoid homomorphism at `1`.
  exact (map_one (map (H.toHomotopy.curry t) (H.curry_apply_eq hf t))).trans
    (map_one (map f hf)).symm

/-- The restriction of the induced homotopy to `J_r`, relative to the empty word. -/
def filtrationMapHomotopy (r : ℕ) :
    (filtrationMap f hf r).HomotopyRel
      (filtrationMap g (HomotopicRel.snd_apply_eq ⟨H⟩ hf) r)
      {⟨1, one_mem_filtration r⟩} where
  toFun p := ⟨mapHomotopy hf H (p.1, p.2.val), mapsTo_mapHomotopy_filtration hf H _ _ p.2.prop⟩
  continuous_toFun := ((mapHomotopy hf H).continuous.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  map_zero_left w := Subtype.ext (by simp)
  map_one_left w := Subtype.ext (by simp)
  prop' t w hw := by
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact Subtype.ext (by simp)

@[simp]
theorem coe_filtrationMapHomotopy (r : ℕ) (p : I × filtration X x₀ r) :
    (filtrationMapHomotopy hf H r p : JamesReducedProduct Y y₀) =
      mapHomotopy hf H (p.1, p.2.val) :=
  (rfl)

end Homotopy

section Equivalence

variable {f : C(X, Y)} {g : C(Y, X)} (hf : f x₀ = y₀)
    (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x₀})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {y₀})

/-- A pointed homotopy left inverse induces a left inverse up to homotopy through
continuous monoid homomorphisms. -/
theorem map_comp_map_homotopicWith_id :
    ((map g (hgf.apply_eq_of_comp hf)).comp (map f hf)).toContinuousMap.HomotopicWith
      (ContinuousMap.id _) (· ∈ Set.range ContinuousMonoidHom.toContinuousMap) := by
  have h := map_homotopicWith (x₀ := x₀) (f := g.comp f) (hgf.apply_eq_of_comp rfl) hgf
  rw [map_comp g (hgf.apply_eq_of_comp hf) f hf, map_id] at h
  exact h

/-- A pointed homotopy equivalence induces a homotopy equivalence of James reduced products. -/
def mapHomotopyEquiv : JamesReducedProduct X x₀ ≃ₕ JamesReducedProduct Y y₀ :=
  have hg := hgf.apply_eq_of_comp hf
  { toFun := (map f hf).toContinuousMap
    invFun := (map g hg).toContinuousMap
    -- Forget the monoid condition. Composition of continuous monoid homomorphisms has
    -- composition of continuous maps as its underlying map by definition.
    left_inv := (map_comp_map_homotopicWith_id hf hgf).map HomotopyWith.toHomotopy
    right_inv := (map_comp_map_homotopicWith_id hg hfg).map HomotopyWith.toHomotopy }

@[simp]
theorem mapHomotopyEquiv_apply (w : JamesReducedProduct X x₀) :
    mapHomotopyEquiv hf hgf hfg w = map f hf w :=
  (rfl)

@[simp]
theorem mapHomotopyEquiv_symm_apply (w : JamesReducedProduct Y y₀) :
    (mapHomotopyEquiv hf hgf hfg).symm w = map g (hgf.apply_eq_of_comp hf) w :=
  (rfl)

/-- A pointed homotopy left inverse induces a pointed homotopy left inverse on each stage. -/
theorem filtrationMap_comp_filtrationMap_homotopicRel_id (r : ℕ) :
    ((filtrationMap g (hgf.apply_eq_of_comp hf) r).comp (filtrationMap f hf r)).HomotopicRel
      (ContinuousMap.id _) {⟨1, one_mem_filtration r⟩} := by
  rw [← filtrationMap_comp g (hgf.apply_eq_of_comp hf) f hf, ← filtrationMap_id]
  obtain ⟨H⟩ := hgf
  exact ⟨filtrationMapHomotopy _ H r⟩

/-- Each stage `J_r` depends only on the pointed homotopy type. Its comparison maps
are the restrictions of the maps on the full James reduced products. -/
def filtrationMapHomotopyEquiv (r : ℕ) : filtration X x₀ r ≃ₕ filtration Y y₀ r :=
  have hg := hgf.apply_eq_of_comp hf
  { toFun := filtrationMap f hf r
    invFun := filtrationMap g hg r
    left_inv := (filtrationMap_comp_filtrationMap_homotopicRel_id hf hgf r).homotopic
    right_inv := (filtrationMap_comp_filtrationMap_homotopicRel_id hg hfg r).homotopic }

@[simp]
theorem filtrationMapHomotopyEquiv_apply (r : ℕ) (w : filtration X x₀ r) :
    filtrationMapHomotopyEquiv hf hgf hfg r w = filtrationMap f hf r w :=
  (rfl)

@[simp]
theorem filtrationMapHomotopyEquiv_symm_apply (r : ℕ) (w : filtration Y y₀ r) :
    (filtrationMapHomotopyEquiv hf hgf hfg r).symm w =
      filtrationMap g (hgf.apply_eq_of_comp hf) r w :=
  (rfl)

end Equivalence

end TauCeti.JamesReducedProduct
