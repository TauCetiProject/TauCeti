/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Nonsingular
public import TauCeti.AlgebraicTopology.SimplicialSet.Subdivision.Nonsingular
public import TauCeti.Topology.ContinuousMap.Basic
public import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Iterated barycentric realization of nonsingular simplicial sets

Subdivision preserves nonsingular simplicial sets (`SSet.nonsingular_sd`), so the barycentric
homeomorphism `SSet.sdRealizationHomeomorph` can be iterated. For a nonsingular simplicial set `X`,
`SSet.sdIterRealizationHomeomorph X r : |sdIter r X| ≃ₜ |X|` composes the barycentric
homeomorphisms of the successive subdivisions, removing the newest subdivision first, in the
same order as the iterated last-vertex map `TauCeti.SSet.lastVertexIter r`.

The iterated homeomorphism commutes with monomorphisms of nonsingular simplicial sets
(`SSet.sdIterRealizationHomeomorph_naturality`). For an arbitrary map `f : Y ⟶ X` it carries the
image of the realization of the iterated subdivision of `f` onto the image of the realization of
`f` (`SSet.sdIterRealizationHomeomorph_image_range`). If a map `g : |X| → T` is constant on the
image of the realization of `f`, then the precompositions of `g` with the iterated barycentric
homeomorphism and with the realized iterated last-vertex map are homotopic, relative to the image
of the realization of the iterated subdivision of `f`
(`SSet.homotopicRel_comp_sdIterRealizationHomeomorph`).

Iterated last-vertex precomposition is therefore a bijection between homotopy classes of maps
constant on the image of the realization of `f`, relative to that image, and homotopy classes of
maps constant on the image of the realization of the `r`-fold subdivision of `f`, relative to it
(`SSet.lastVertexIterRelativeHomotopyClassEquiv`). Taking `f` to be the inclusion of a subcomplex
`A` compares classes relative to `|A|`, and `r = 1` is the comparison for a single subdivision.
This extends the pointed case (the same value on every facet) of the comparison for a standard
simplex and its boundary in
`TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Relative`.

## References

* J. F. Jardine, *Simplicial approximation*, Theory Appl. Categ. 12 (2004), 34–72.
-/

public noncomputable section

universe u v

open CategoryTheory
open scoped Simplicial
open TauCeti.SSet (sdIter lastVertexIter sdIter_zero_map mapsTo_toTop_map_lastVertexIter)

namespace SSet

/-- The iterated barycentric homeomorphism between the realization of an iterated subdivision
of a nonsingular simplicial set and its realization, removing the newest subdivision first. -/
def sdIterRealizationHomeomorph (X : SSet.{u}) [X.Nonsingular] (r : ℕ) :
    toTop.obj ((sdIter r).obj X) ≃ₜ toTop.obj X :=
  match r with
  | 0 => Homeomorph.refl _
  | r + 1 => ((sdIter r).obj X).sdRealizationHomeomorph.trans (sdIterRealizationHomeomorph X r)

variable (X : SSet.{u}) [X.Nonsingular]

@[simp]
lemma sdIterRealizationHomeomorph_zero_apply (z : toTop.obj ((sdIter 0).obj X)) :
    X.sdIterRealizationHomeomorph 0 z = z := (rfl)

@[simp]
lemma sdIterRealizationHomeomorph_succ_apply (r : ℕ)
    (z : toTop.obj ((sdIter (r + 1)).obj X)) :
    X.sdIterRealizationHomeomorph (r + 1) z =
      X.sdIterRealizationHomeomorph r (((sdIter r).obj X).sdRealizationHomeomorph z) := (rfl)

@[simp]
lemma sdIterRealizationHomeomorph_zero_symm_apply (z : toTop.obj X) :
    (X.sdIterRealizationHomeomorph 0).symm z = z := (rfl)

@[simp]
lemma sdIterRealizationHomeomorph_succ_symm_apply (r : ℕ) (z : toTop.obj X) :
    (X.sdIterRealizationHomeomorph (r + 1)).symm z =
      ((sdIter r).obj X).sdRealizationHomeomorph.symm
        ((X.sdIterRealizationHomeomorph r).symm z) := (rfl)

variable {X} {Y : SSet.{u}} (f : Y ⟶ X)

/-- The iterated barycentric homeomorphism commutes with monomorphisms of nonsingular simplicial
sets. -/
theorem sdIterRealizationHomeomorph_naturality [Y.Nonsingular] [Mono f] (r : ℕ)
    (z : toTop.obj ((sdIter r).obj Y)) :
    X.sdIterRealizationHomeomorph r (toTop.map ((sdIter r).map f) z) =
      toTop.map f (Y.sdIterRealizationHomeomorph r z) := by
  induction r with
  | zero =>
    rw [sdIterRealizationHomeomorph_zero_apply, sdIterRealizationHomeomorph_zero_apply,
      sdIter_zero_map]
    -- Only the type of `z` still mentions `sdIter 0`, which unfolds to `𝟭 SSet`.
    rfl
  | succ r ih =>
    rw [sdIterRealizationHomeomorph_succ_apply, sdIterRealizationHomeomorph_succ_apply, ← ih]
    exact congrArg _ (sdRealizationHomeomorph_naturality ((sdIter r).map f) z)

/-- A point lies in the image of the realization of an iterated subdivided map exactly when its
image under the iterated barycentric homeomorphism lies in the image of the realization of the
map. -/
theorem sdIterRealizationHomeomorph_preimage_range (r : ℕ) :
    X.sdIterRealizationHomeomorph r ⁻¹' Set.range (toTop.map f) =
      Set.range (toTop.map ((sdIter r).map f)) := by
  induction r with
  | zero =>
    rw [sdIter_zero_map]
    ext z
    rw [Set.mem_preimage, sdIterRealizationHomeomorph_zero_apply]
    -- Only the type of `z` still mentions `sdIter 0`, which unfolds to `𝟭 SSet`.
    rfl
  | succ r ih =>
    have h : X.sdIterRealizationHomeomorph (r + 1) ⁻¹' Set.range (toTop.map f) =
        ((sdIter r).obj X).sdRealizationHomeomorph ⁻¹'
          (X.sdIterRealizationHomeomorph r ⁻¹' Set.range (toTop.map f)) :=
      Set.ext fun z ↦ iff_of_eq (congrArg (· ∈ Set.range (toTop.map f))
        (X.sdIterRealizationHomeomorph_succ_apply r z))
    rw [h, ih]
    exact sdRealizationHomeomorph_preimage_range ((sdIter r).map f)

/-- The iterated barycentric homeomorphism carries the image of the realization of an iterated
subdivided map onto the image of the realization of the map. -/
theorem sdIterRealizationHomeomorph_image_range (r : ℕ) :
    X.sdIterRealizationHomeomorph r '' Set.range (toTop.map ((sdIter r).map f)) =
      Set.range (toTop.map f) := by
  rw [← sdIterRealizationHomeomorph_preimage_range f r, Homeomorph.image_preimage]

/-- Let `g` be constant on the image of the realization of a map `f` into a nonsingular simplicial
set. The precompositions of `g` with the iterated barycentric homeomorphism and with the realized
iterated last-vertex map are homotopic, relative to the image of the realization of the iterated
subdivision of `f`. -/
theorem homotopicRel_comp_sdIterRealizationHomeomorph {T : Type v} [TopologicalSpace T]
    {b : T} (g : C(toTop.obj X, T)) (hg : Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map f)))
    (r : ℕ) :
    (g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph r))).HomotopicRel
      (g.comp (toTop.map ((lastVertexIter r).app X)).hom)
      (Set.range (toTop.map ((sdIter r).map f))) := by
  induction r with
  | zero =>
    have h₁ : g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph 0)) = g := by
      ext z
      exact congrArg g (X.sdIterRealizationHomeomorph_zero_apply z)
    have h₂ : g.comp (toTop.map ((lastVertexIter 0).app X)).hom = g := by
      ext z
      rw [lastVertexIter_zero_app]
      -- The identity is typed through `sdIter 0` and `𝟭 SSet`, which only unfold to `X`.
      exact congrArg g (ConcreteCategory.congr_hom (toTop.map_id X) z)
    rw [h₁, h₂]
    exact .refl g
  | succ r ih =>
    let X' := (sdIter r).obj X
    have h₁ := ih.precomp (ContinuousMap.ofClass X'.sdRealizationHomeomorph)
    rw [ContinuousMap.coe_ofClass, sdRealizationHomeomorph_preimage_range] at h₁
    have h₂ := homotopicRel_comp_sdRealizationHomeomorph ((sdIter r).map f)
      (g.comp (toTop.map ((lastVertexIter r).app X)).hom)
      (hg.comp_right (mapsTo_toTop_map_lastVertexIter f r))
    have e₁ : g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph (r + 1))) =
        (g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph r))).comp
          (ContinuousMap.ofClass X'.sdRealizationHomeomorph) := by
      ext z
      exact congrArg g (X.sdIterRealizationHomeomorph_succ_apply r z)
    have e₂ : g.comp (toTop.map ((lastVertexIter (r + 1)).app X)).hom =
        (g.comp (toTop.map ((lastVertexIter r).app X)).hom).comp
          (toTop.map (TauCeti.SSet.lastVertex.app X')).hom := by
      ext z
      exact congrArg g (ConcreteCategory.congr_hom
        ((congrArg toTop.map (lastVertexIter_succ_app X r)).trans (toTop.map_comp _ _)) z)
    rw [e₁, e₂]
    exact h₁.trans h₂

variable {T : Type v} [TopologicalSpace T] (b : T) (r : ℕ)

/-- Precomposition with the realized iterated last-vertex map is a bijection between homotopy
classes of maps constant on the image of the realization of `f`, relative to that image, and
homotopy classes of maps constant on the image of the realization of the `r`-fold subdivision of
`f`, relative to it. The inverse precomposes with the inverse iterated barycentric
homeomorphism. -/
def lastVertexIterRelativeHomotopyClassEquiv :
    Quot (fun g h : {g : C(toTop.obj X, T) //
        Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map f))} ↦
      g.val.HomotopicRel h.val (Set.range (toTop.map f))) ≃
    Quot (fun F G : {F : C(toTop.obj ((sdIter r).obj X), T) //
        Set.EqOn F (fun _ ↦ b) (Set.range (toTop.map ((sdIter r).map f)))} ↦
      F.val.HomotopicRel G.val (Set.range (toTop.map ((sdIter r).map f)))) :=
  (X.sdIterRealizationHomeomorph r).homotopicRelQuotCongr
    (sdIterRealizationHomeomorph_preimage_range f r) fun g ↦
      (X.sdIterRealizationHomeomorph r).toContinuousMap.eqOn_const_iff_comp
        (sdIterRealizationHomeomorph_image_range f r) g b

/-- On representatives, the class bijection is precomposition with the realized iterated
last-vertex map. -/
@[simp]
theorem lastVertexIterRelativeHomotopyClassEquiv_mk (g : C(toTop.obj X, T))
    (hg : Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map f))) :
    lastVertexIterRelativeHomotopyClassEquiv f b r (Quot.mk _ ⟨g, hg⟩) =
      Quot.mk _ ⟨g.comp (toTop.map ((lastVertexIter r).app X)).hom,
        hg.comp_right (mapsTo_toTop_map_lastVertexIter f r)⟩ := by
  rw [lastVertexIterRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_mk]
  exact Quot.sound (homotopicRel_comp_sdIterRealizationHomeomorph f g hg r)

/-- The inverse class bijection precomposes an iterated subdivided representative with the
inverse iterated barycentric homeomorphism. -/
@[simp]
theorem lastVertexIterRelativeHomotopyClassEquiv_symm_mk
    (F : C(toTop.obj ((sdIter r).obj X), T))
    (hF : Set.EqOn F (fun _ ↦ b) (Set.range (toTop.map ((sdIter r).map f)))) :
    (lastVertexIterRelativeHomotopyClassEquiv f b r).symm (Quot.mk _ ⟨F, hF⟩) =
      Quot.mk _ ⟨F.comp (X.sdIterRealizationHomeomorph r).symm.toContinuousMap,
        ((X.sdIterRealizationHomeomorph r).symm.toContinuousMap.eqOn_const_iff_comp (by
          rw [Homeomorph.coe_toContinuousMap, Homeomorph.image_symm,
            sdIterRealizationHomeomorph_preimage_range]) F b).1 hF⟩ := by
  rw [lastVertexIterRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_symm_mk]

end SSet
