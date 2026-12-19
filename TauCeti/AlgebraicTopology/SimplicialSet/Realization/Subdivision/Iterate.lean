/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Nonsingular
public import TauCeti.AlgebraicTopology.SimplicialSet.Subdivision.Nonsingular

/-!
# Iterated barycentric realization of nonsingular simplicial sets

Subdivision preserves nonsingular simplicial sets and monomorphisms between them
(`SSet.nonsingular_sd`, `SSet.mono_sd_map`), so the barycentric homeomorphism
`SSet.sdRealizationHomeomorph` can be iterated. For a nonsingular simplicial set `X`,
`SSet.sdIterRealizationHomeomorph X r : |sdIter r X| ≃ₜ |X|` composes the barycentric
homeomorphisms of the successive subdivisions, removing the newest subdivision first, in the
same order as the iterated last-vertex map `TauCeti.SSet.lastVertexIter r`.

For a monomorphism `f : Y ⟶ X`, the iterated homeomorphism identifies the realization of the
iterated subdivision of `f` with the realization of `f`, and a map `g : |X| → T` that is constant
on the realization of `f` is homotopic, relative to the realization of the iterated subdivision
of `f`, to its precomposition with the realized iterated last-vertex map
(`SSet.homotopicRel_comp_sdIterRealizationHomeomorph`). For a subcomplex `A` of `X`, iterated
last-vertex precomposition is therefore a bijection between homotopy classes of maps constant on
`|A|`, relative to `|A|`, and homotopy classes of maps constant on the realization of the
`r`-fold subdivision of `A`, relative to it
(`SSet.Subcomplex.lastVertexIterRelativeHomotopyClassEquiv`). For the boundary of a standard
simplex this is the pointed comparison of maps with constant boundary values after any number
of subdivisions.

## References

* J. F. Jardine, *Simplicial approximation*, Theory Appl. Categ. 12 (2004), 34–72.
-/

public noncomputable section

universe u v

open CategoryTheory
open scoped Simplicial
open TauCeti.SSet (sdIter lastVertexIter)

namespace SSet

/-- The realized iterated last-vertex map sends the realization of an iterated subdivided map
into the realization of the map. -/
theorem mapsTo_toTop_map_lastVertexIter {X Y : SSet.{u}} (f : Y ⟶ X) (r : ℕ) :
    Set.MapsTo (toTop.map ((lastVertexIter r).app X))
      (Set.range (toTop.map ((sdIter r).map f))) (Set.range (toTop.map f)) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨toTop.map ((lastVertexIter r).app Y) w, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun φ ↦ toTop.map φ w) ((lastVertexIter r).naturality f).symm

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

variable {X} {Y : SSet.{u}} (f : Y ⟶ X) [Mono f]

/-- A point lies in the realization of an iterated subdivided monomorphism exactly when its
iterated barycentric image lies in the realization of the monomorphism. -/
theorem sdIterRealizationHomeomorph_preimage_range (r : ℕ) :
    X.sdIterRealizationHomeomorph r ⁻¹' Set.range (toTop.map f) =
      Set.range (toTop.map ((sdIter r).map f)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    -- The iterated homeomorphism removes the newest subdivision first.
    change ((sdIter r).obj X).sdRealizationHomeomorph ⁻¹'
      (X.sdIterRealizationHomeomorph r ⁻¹' Set.range (toTop.map f)) = _
    rw [ih]
    exact sdRealizationHomeomorph_preimage_range ((sdIter r).map f)

/-- The iterated barycentric homeomorphism carries the realization of an iterated subdivided
monomorphism onto the realization of the monomorphism. -/
theorem sdIterRealizationHomeomorph_image_range (r : ℕ) :
    X.sdIterRealizationHomeomorph r '' Set.range (toTop.map ((sdIter r).map f)) =
      Set.range (toTop.map f) := by
  rw [← sdIterRealizationHomeomorph_preimage_range f r, Homeomorph.image_preimage]

/-- A map that is constant on the realization of a monomorphism into a nonsingular simplicial
set does not change its homotopy class relative to the realization of the iterated subdivided
monomorphism when the iterated barycentric homeomorphism is replaced by the realized iterated
last-vertex map. -/
theorem homotopicRel_comp_sdIterRealizationHomeomorph {T : Type v} [TopologicalSpace T]
    {b : T} (g : C(toTop.obj X, T)) (hg : Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map f)))
    (r : ℕ) :
    (g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph r))).HomotopicRel
      (g.comp (toTop.map ((lastVertexIter r).app X)).hom)
      (Set.range (toTop.map ((sdIter r).map f))) := by
  induction r with
  | zero =>
    have h₁ : g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph 0)) = g := by
      ext
      rfl
    have h₂ : g.comp (toTop.map ((lastVertexIter 0).app X)).hom = g := by
      ext z
      simp only [ContinuousMap.comp_apply, lastVertexIter_zero_app]
      -- The identity is typed through `sdIter 0` and `𝟭 SSet`, which only unfold to `X`.
      erw [toTop.map_id]
      rfl
    rw [h₁, h₂]
    exact .refl g
  | succ r ih =>
    let X' := (sdIter r).obj X
    have h₁ := ih.precomp (ContinuousMap.ofClass X'.sdRealizationHomeomorph)
    rw [show (ContinuousMap.ofClass X'.sdRealizationHomeomorph) ⁻¹'
        Set.range (toTop.map ((sdIter r).map f)) = _ from
      sdRealizationHomeomorph_preimage_range ((sdIter r).map f)] at h₁
    have h₂ := homotopicRel_comp_sdRealizationHomeomorph ((sdIter r).map f)
      (g.comp (toTop.map ((lastVertexIter r).app X)).hom)
      (hg.comp_right (mapsTo_toTop_map_lastVertexIter f r))
    have e₁ : g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph (r + 1))) =
        (g.comp (ContinuousMap.ofClass (X.sdIterRealizationHomeomorph r))).comp
          (ContinuousMap.ofClass X'.sdRealizationHomeomorph) := (rfl)
    have e₂ : g.comp (toTop.map ((lastVertexIter (r + 1)).app X)).hom =
        (g.comp (toTop.map ((lastVertexIter r).app X)).hom).comp
          (toTop.map (TauCeti.SSet.lastVertex.app X')).hom := by
      ext z
      exact congrArg g (ConcreteCategory.congr_hom
        ((congrArg toTop.map (lastVertexIter_succ_app X r)).trans (toTop.map_comp _ _)) z)
    rw [e₁, e₂]
    exact h₁.trans h₂

end SSet

namespace SSet.Subcomplex

variable {X : SSet.{u}} (A : X.Subcomplex) [X.Nonsingular]
  {T : Type v} [TopologicalSpace T] (b : T) (r : ℕ)

/-- Precomposition with the realized iterated last-vertex map is a bijection between homotopy
classes of maps constant on the realization of a subcomplex, relative to that realization, and
homotopy classes of maps constant on the realization of the `r`-fold subdivided subcomplex,
relative to it. The inverse precomposes with the inverse iterated barycentric homeomorphism. -/
def lastVertexIterRelativeHomotopyClassEquiv :
    Quot (fun g h : {g : C(toTop.obj X, T) //
        Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map A.ι))} ↦
      g.val.HomotopicRel h.val (Set.range (toTop.map A.ι))) ≃
    Quot (fun F G : {F : C(toTop.obj ((sdIter r).obj X), T) //
        Set.EqOn F (fun _ ↦ b) (Set.range (toTop.map ((sdIter r).map A.ι)))} ↦
      F.val.HomotopicRel G.val (Set.range (toTop.map ((sdIter r).map A.ι)))) :=
  (X.sdIterRealizationHomeomorph r).homotopicRelQuotCongr
    (sdIterRealizationHomeomorph_preimage_range A.ι r) fun g ↦ by
      rw [← sdIterRealizationHomeomorph_image_range A.ι r, ← Set.eqOn_comp_right_iff]
      simp only [ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Function.comp_def]

/-- On representatives, the class bijection is precomposition with the realized iterated
last-vertex map. -/
@[simp]
theorem lastVertexIterRelativeHomotopyClassEquiv_mk (g : C(toTop.obj X, T))
    (hg : Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map A.ι))) :
    A.lastVertexIterRelativeHomotopyClassEquiv b r (Quot.mk _ ⟨g, hg⟩) =
      Quot.mk _ ⟨g.comp (toTop.map ((lastVertexIter r).app X)).hom,
        hg.comp_right (mapsTo_toTop_map_lastVertexIter A.ι r)⟩ := by
  rw [lastVertexIterRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_mk]
  exact Quot.sound (homotopicRel_comp_sdIterRealizationHomeomorph A.ι g hg r)

/-- The inverse class bijection precomposes an iterated subdivided representative with the
inverse iterated barycentric homeomorphism. -/
@[simp]
theorem lastVertexIterRelativeHomotopyClassEquiv_symm_mk
    (F : C(toTop.obj ((sdIter r).obj X), T))
    (hF : Set.EqOn F (fun _ ↦ b) (Set.range (toTop.map ((sdIter r).map A.ι)))) :
    (A.lastVertexIterRelativeHomotopyClassEquiv b r).symm (Quot.mk _ ⟨F, hF⟩) =
      Quot.mk _ ⟨F.comp (X.sdIterRealizationHomeomorph r).symm.toContinuousMap, by
        rw [← sdIterRealizationHomeomorph_image_range A.ι r, ← Set.eqOn_comp_right_iff]
        simpa only [ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Function.comp_def,
          Homeomorph.symm_apply_apply] using hF⟩ := by
  rw [lastVertexIterRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_symm_mk]

end SSet.Subcomplex
