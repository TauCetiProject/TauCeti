/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytification
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.FractionField
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated.AffineOverlap
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# The Berkovich analytification of a scheme over a seminormed ring

Let `k` be a seminormed commutative ring, for instance `ℤ` with its usual absolute value or a
field with the trivial absolute value, and let `X` be a scheme over `Spec k`. The Berkovich
analytification `(X / k)^an` (`TauCeti.SchemeAnalytification X`) is the set of pairs `(x, |·|)` of
a point `x` of `X` and a multiplicative seminorm `|·|` on the residue field `κ(x)`, necessarily an
absolute value, whose restriction to `k` is dominated by the norm of `k`. It carries the coarsest
topology for which, for every open `U` of `X` and every section `f` over `U`, the points over `U`
form an open set on which `(x, |·|) ↦ |f(x)|` is continuous.

This is the space obtained by gluing the affine analytifications
`TauCeti.AffineAnalytification` along principal open sets. Gluing is not performed as a
construction; instead the global space is defined directly, and the affine pieces are shown to be
open charts of it:

* `TauCeti.SchemeAnalytification.specHomeomorph`: for a `k`-algebra `A`, the analytification of
  `Spec A` is homeomorphic to `TauCeti.AffineAnalytification k A`, compatibly with the structure
  maps to the Berkovich spectrum `M(k)` and to `Spec A`. Points of the analytification of the scheme
  `Spec A` are pairs of a prime `𝔭` and an absolute value on `κ(𝔭)`, those of
  `TauCeti.AffineAnalytification k A` are multiplicative seminorms on `A`; the bijection sends
  `(𝔭, |·|)` to `a ↦ |a(𝔭)|`, and back a seminorm to its kernel and the absolute value it induces
  on the residue field. It is natural in `A`
  (`TauCeti.SchemeAnalytification.specHomeomorph_map_specMap`).
* `TauCeti.SchemeAnalytification.mapOfCommSq`: a morphism `W → X` from a scheme over `Spec K` to a
  scheme over `Spec k`, lying over `Spec φ` for a bounded ring homomorphism `φ : k → K`, induces a
  continuous map `(W / K)^an → (X / k)^an`.
* `TauCeti.SchemeAnalytification.map`: in particular, a morphism of schemes over `Spec k` induces a
  continuous map of analytifications, functorially. For an open immersion it is an open embedding
  (`TauCeti.SchemeAnalytification.isOpenEmbedding_map`) onto the points over its image
  (`TauCeti.SchemeAnalytification.range_map`).
* `TauCeti.SchemeAnalytification.affineChart`: an open immersion `Spec A → X` over `k` gives an open
  embedding of `TauCeti.AffineAnalytification k A` into `(X / k)^an`, so `(X / k)^an` is covered by
  the open affine charts attached to an affine open cover of `X`
  (`TauCeti.SchemeAnalytification.isOpenEmbedding_affineChart`,
  `TauCeti.SchemeAnalytification.range_affineChart`).
* `TauCeti.SchemeAnalytification.toSpectrum`, `TauCeti.SchemeAnalytification.continuous_point`: the
  continuous structure maps `(X / k)^an → M(k)` and `(X / k)^an → X`.
* `TauCeti.SchemeAnalytification.fiberHomeomorph`: the fibre of `(X / k)^an → M(k)` over a point
  `v` is homeomorphic to the analytification over the completed residue field `ℋ(v)` of the base
  change `X ×_{Spec k} Spec ℋ(v)`, through the map induced by the projection to `X`. It is natural
  in `X` (`TauCeti.SchemeAnalytification.fiberHomeomorph_map`), and on the charts
  `Spec (ℋ(v) ⊗[k] A)` of the base change it is the affine identification
  `TauCeti.AffineAnalytification.fiberHomeomorph`
  (`TauCeti.SchemeAnalytification.fiberHomeomorph_affineChart`). Over a normed field such as
  `ℋ(v)`, every point restricts to the norm of the field
  (`TauCeti.SchemeAnalytification.seminorm_algebraMap_eq`).

The charts give the topological properties of the global space:

* `TauCeti.SchemeAnalytification.instT2Space`: if `X` is separated over `Spec k`, then
  `(X / k)^an` is Hausdorff. Two affine charts `Spec A` and `Spec B` meet in the chart of an
  affine scheme `Spec C` with `A ⊗[k] B → C` surjective
  (`AlgebraicGeometry.exists_surjective_productMap_of_isSeparated`), and restriction
  `(Spec C / k)^an → (Spec A / k)^an × (Spec B / k)^an` is then a proper map
  (`TauCeti.AffineAnalytification.isProperMap_comap_prodMk_comap`), so an ultrafilter converging
  in both charts converges in the chart of `Spec C`. Separatedness is needed: for the affine line
  with a doubled origin, the two copies of a point over the origin cannot be separated.
* `TauCeti.SchemeAnalytification.instLocallyCompactSpace`,
  `TauCeti.SchemeAnalytification.instSigmaCompactSpace`: if `X` is locally of finite type over
  `Spec k`, then `(X / k)^an` is locally compact, and σ-compact when `X` is moreover
  quasi-compact.

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §3.4.
* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.1.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite Set Topology Limits

namespace TauCeti

variable {k : Type u} [SeminormedCommRing k]

/-- The Berkovich analytification `(X / k)^an` of a scheme `X` over `Spec k`, for a seminormed
commutative ring `k`: the pairs of a point `x` of `X` and a multiplicative seminorm on the
residue field `κ(x)` whose restriction to `k` is dominated by the norm of `k`. The map `k → κ(x)`
is the `algebraMap` of `AlgebraicGeometry.Scheme.residueFieldBaseAlgebra`. The topology is
`TauCeti.SchemeAnalytification.instTopologicalSpace`. -/
structure SchemeAnalytification (X : Over (Spec (CommRingCat.of k))) where
  /-- The point of `X` under a point of the analytification. -/
  point : X.left
  /-- The multiplicative seminorm on the residue field at `point`. -/
  seminorm : MulRingSeminorm (X.left.residueField point)
  /-- On `k`, a point of the analytification is dominated by the norm. -/
  seminorm_algebraMap_le : ∀ c : k, seminorm (algebraMap k (X.left.residueField point) c) ≤ ‖c‖

namespace SchemeAnalytification

variable {X Y Z : Over (Spec (CommRingCat.of k))}

/-- Two points of the analytification are equal when they lie over the same point of `X` and
their seminorms agree, through the identification of the residue fields. -/
theorem ext {y z : SchemeAnalytification X} (h : y.point = z.point)
    (h' : ∀ a, y.seminorm a = z.seminorm ((X.left.residueFieldCongr h).hom a)) : y = z := by
  obtain ⟨x, p, hp⟩ := y
  obtain ⟨x', p', hp'⟩ := z
  obtain rfl : x = x' := h
  obtain rfl : p = p' := MulRingSeminorm.ext fun a ↦ by simpa using h' a
  rfl

/-- Two points of the analytification over the same point of `X` are equal exactly when their
seminorms are. -/
theorem mk_eq_mk_iff {x : X.left} {p p' : MulRingSeminorm (X.left.residueField x)} {hp hp'} :
    (⟨x, p, hp⟩ : SchemeAnalytification X) = ⟨x, p', hp'⟩ ↔ p = p' := by
  simp

/-- At a point `y = (x, |·|)` of the analytification, the absolute value `|a(x)|_y` of an element
`a` of the local ring `𝒪_{X,x}` vanishes exactly when `a` is not a unit. -/
theorem seminorm_residue_eq_zero_iff (y : SchemeAnalytification X)
    (a : X.left.presheaf.stalk y.point) :
    y.seminorm (X.left.residue y.point a) = 0 ↔ ¬IsUnit a := by
  constructor
  · intro h ha
    exact ((ha.map (X.left.residue y.point).hom).map y.seminorm.toMonoidWithZeroHom).ne_zero h
  · intro ha
    have : X.left.residue y.point a = 0 := by
      by_contra h
      exact ha ((IsLocalRing.residue_ne_zero_iff_isUnit a).mp h)
    rw [this, map_zero]

/-- The value `|f(x)|` of a section `f` over an open `U` at a point `y = (x, |·|)` of the
analytification lying over `U`. -/
noncomputable abbrev evalAt (U : X.left.Opens) (f : Γ(X.left, U)) (y : SchemeAnalytification X)
    (h : y.point ∈ U) : ℝ :=
  y.seminorm (X.left.evaluation U y.point h f)

/-- The topology on the analytification: the coarsest one for which, for every open `U` of `X`,
every section `f` over `U` and every open `W ⊆ ℝ`, the set of points `(x, |·|)` with `x ∈ U` and
`|f(x)| ∈ W` is open. -/
instance instTopologicalSpace : TopologicalSpace (SchemeAnalytification X) :=
  .generateFrom {s | ∃ (U : X.left.Opens) (f : Γ(X.left, U)) (W : Set ℝ), IsOpen W ∧
    s = {y | ∃ h : y.point ∈ U, evalAt U f y h ∈ W}}

/-- For an open `U` of `X`, a section `f` over `U` and an open `W ⊆ ℝ`, the points over `U` at which
`|f|` takes values in `W` form an open set. -/
theorem isOpen_setOf_evalAt_mem (U : X.left.Opens) (f : Γ(X.left, U)) {W : Set ℝ}
    (hW : IsOpen W) : IsOpen {y : SchemeAnalytification X | ∃ h, evalAt U f y h ∈ W} :=
  .basic _ ⟨U, f, W, hW, rfl⟩

/-- A map into the analytification is continuous exactly when the preimages of the generating
open sets `TauCeti.SchemeAnalytification.isOpen_setOf_evalAt_mem` are open. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {g : T → SchemeAnalytification X} :
    Continuous g ↔ ∀ (U : X.left.Opens) (f : Γ(X.left, U)) (W : Set ℝ), IsOpen W →
      IsOpen (g ⁻¹' {y | ∃ h, evalAt U f y h ∈ W}) := by
  rw [continuous_generateFrom_iff]
  constructor
  · exact fun H U f W hW ↦ H _ ⟨U, f, W, hW, rfl⟩
  · rintro H _ ⟨U, f, W, hW, rfl⟩
    exact H U f W hW

/-- The points of the analytification lying over an open set of `X` form an open set. -/
theorem isOpen_setOf_point_mem (U : X.left.Opens) :
    IsOpen {y : SchemeAnalytification X | y.point ∈ U} := by
  simpa using isOpen_setOf_evalAt_mem U 1 isOpen_univ

/-- The projection `(X / k)^an → X` is continuous. -/
@[fun_prop, continuity]
theorem continuous_point : Continuous (point : SchemeAnalytification X → X.left) :=
  continuous_def.mpr fun U hU ↦ isOpen_setOf_point_mem ⟨U, hU⟩

/-- On the points over an open `U`, the function `(x, |·|) ↦ |f(x)|` is continuous for every
section `f` over `U`. -/
theorem continuous_evalAt (U : X.left.Opens) (f : Γ(X.left, U)) :
    Continuous fun y : {y : SchemeAnalytification X // y.point ∈ U} ↦
      evalAt U f y.val y.property := by
  refine continuous_def.mpr fun W hW ↦ ?_
  refine ⟨_, isOpen_setOf_evalAt_mem U f hW, ?_⟩
  ext ⟨y, hy⟩
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hy, h⟩⟩

/-- For a global section `f`, the function `(x, |·|) ↦ |f(x)|` is continuous. -/
theorem continuous_evalAt_top (f : Γ(X.left, ⊤)) :
    Continuous fun y : SchemeAnalytification X ↦ evalAt ⊤ f y trivial :=
  (continuous_evalAt ⊤ f).comp (continuous_id.subtype_mk fun _ ↦ trivial)

/-- Continuity on the points over an open `U` is local on `U`: a function on these points is
continuous when every point of the analytification over `U` lies over an open `V ≤ U` on whose
points the function is continuous. -/
theorem continuous_of_forall_exists_le {T : Type*} [TopologicalSpace T] {U : X.left.Opens}
    {g : {y : SchemeAnalytification X // y.point ∈ U} → T}
    (h : ∀ y : {y : SchemeAnalytification X // y.point ∈ U}, ∃ (V : X.left.Opens) (hVU : V ≤ U),
      y.val.point ∈ V ∧ Continuous fun z : {z : SchemeAnalytification X // z.point ∈ V} ↦
        g ⟨z.val, hVU z.property⟩) :
    Continuous g := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  obtain ⟨V, hVU, hy, hg⟩ := h y
  have hS : IsOpen {z : {y : SchemeAnalytification X // y.point ∈ U} | z.val.point ∈ V} :=
    (isOpen_setOf_point_mem V).preimage continuous_subtypeVal
  refine ContinuousOn.continuousAt ?_ (hS.mem_nhds hy)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hg.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk fun z ↦ z.property)

/-! ### The structure map to the Berkovich spectrum of the base -/

/-- The structure map `(X / k)^an → M(k)`, restricting a point `(x, |·|)` to `k` along
`k → κ(x)`. -/
noncomputable def toSpectrum : C(SchemeAnalytification X, Spectrum k) where
  toFun y := ⟨y.seminorm.comp (algebraMap k (X.left.residueField y.point)), fun c ↦ by
    simpa only [MulRingSeminorm.comp_apply] using y.seminorm_algebraMap_le c⟩
  continuous_toFun := Spectrum.continuous_iff.mpr fun c ↦ by
    refine (continuous_evalAt_top (Scheme.Modules.baseRingToGlobalSections k X.left c)).congr
      fun y ↦ ?_
    rw [Spectrum.coe_mk, MulRingSeminorm.comp_apply, Scheme.algebraMap_residueField_apply]

@[simp]
theorem toSpectrum_apply (y : SchemeAnalytification X) (c : k) :
    toSpectrum y c = y.seminorm (algebraMap k (X.left.residueField y.point) c) := by
  rw [toSpectrum, ContinuousMap.coe_mk, Spectrum.coe_mk, MulRingSeminorm.comp_apply]

/-! ### Functoriality -/

section MapOfCommSq

variable {K : Type u} [SeminormedCommRing K] {W : Over (Spec (CommRingCat.of K))}
  (φ : k →+* K) (hφ : φ.IsBounded)

/-- The continuous map `(W / K)^an → (X / k)^an` induced by a morphism `g : W → X` lying over
`Spec φ : Spec K → Spec k`, for a bounded ring homomorphism `φ : k →+* K`: a point `(w, |·|)` goes
to `(g w, |·| ∘ g^♯)`, where `g^♯ : κ(g w) → κ(w)` is the map of residue fields. For `K = k` and
`φ` the identity this is `TauCeti.SchemeAnalytification.map`. -/
-- The body is exposed: the seminorm of `mapOfCommSq φ hφ g hg w` lives on the residue field at
-- its point, which consumers must identify definitionally with the residue field at `g w.point`.
@[expose] noncomputable def mapOfCommSq (g : W.left ⟶ X.left)
    (hg : CommSq g W.hom X.hom (Spec.map (CommRingCat.ofHom φ))) :
    C(SchemeAnalytification W, SchemeAnalytification X) where
  toFun w :=
    ⟨g w.point, w.seminorm.comp (ConcreteCategory.hom (g.residueFieldMap w.point)), fun c ↦ by
      rw [MulRingSeminorm.comp_apply,
        g.residueFieldMap_algebraMap_of_comp_eq (R := k) (S := K) hg.w]
      simpa only [Spectrum.comap_apply, toSpectrum_apply] using
        (Spectrum.comap φ hφ (toSpectrum w)).apply_le_norm c⟩
  continuous_toFun := continuous_iff.mpr fun V f U hU ↦ by
    convert isOpen_setOf_evalAt_mem (g ⁻¹ᵁ V) (g.app V f) hU using 1
    ext w
    -- `g w ∈ V` and `w ∈ g ⁻¹ᵁ V` are the same proposition.
    refine ⟨fun ⟨h, hf⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hf⟩ ↦ ⟨g.mem_preimage.mp h, ?_⟩⟩
    · dsimp only [evalAt] at hf ⊢
      rwa [MulRingSeminorm.comp_apply, Scheme.evaluation_naturality_apply] at hf
    · dsimp only [evalAt] at hf ⊢
      rwa [MulRingSeminorm.comp_apply, Scheme.evaluation_naturality_apply]

variable (g : W.left ⟶ X.left) (hg : CommSq g W.hom X.hom (Spec.map (CommRingCat.ofHom φ)))

/-- The point of `X` under `mapOfCommSq φ hφ g hg w` is the image under `g` of the point under
`w`. -/
@[simp]
theorem mapOfCommSq_point (w : SchemeAnalytification W) :
    (mapOfCommSq φ hφ g hg w).point = g w.point :=
  (rfl)

/-- The seminorm of `mapOfCommSq φ hφ g hg w` is that of `w` composed with the map of residue
fields. -/
@[simp]
theorem mapOfCommSq_seminorm_apply (w : SchemeAnalytification W)
    (a : X.left.residueField (mapOfCommSq φ hφ g hg w).point) :
    (mapOfCommSq φ hφ g hg w).seminorm a = w.seminorm (g.residueFieldMap w.point a) :=
  MulRingSeminorm.comp_apply _ _ _

/-- The structure map to `M(k)` after `TauCeti.SchemeAnalytification.mapOfCommSq` is the structure
map to `M(K)` followed by `TauCeti.Spectrum.comap φ`. -/
@[simp]
theorem toSpectrum_mapOfCommSq (w : SchemeAnalytification W) :
    toSpectrum (mapOfCommSq φ hφ g hg w) = Spectrum.comap φ hφ (toSpectrum w) :=
  Spectrum.ext fun c ↦ by
    rw [Spectrum.comap_apply, toSpectrum_apply, toSpectrum_apply, mapOfCommSq_seminorm_apply]
    exact congrArg w.seminorm
      (g.residueFieldMap_algebraMap_of_comp_eq (R := k) (S := K) hg.w w.point c)

/-- **Composition of changes of base.** For bounded ring homomorphisms `φ : k →+* K` and
`ψ : K →+* L`, the map induced by `g` over `Spec φ` after the map induced by `h` over `Spec ψ` is
the map induced by `h ≫ g` over `Spec (ψ.comp φ)`. -/
theorem mapOfCommSq_mapOfCommSq {L : Type u} [SeminormedCommRing L]
    {V : Over (Spec (CommRingCat.of L))} (ψ : K →+* L) (hψ : ψ.IsBounded) (h : V.left ⟶ W.left)
    (hh : CommSq h V.hom W.hom (Spec.map (CommRingCat.ofHom ψ))) (w : SchemeAnalytification V) :
    mapOfCommSq φ hφ g hg (mapOfCommSq ψ hψ h hh w) =
      mapOfCommSq (ψ.comp φ) (hψ.comp hφ) (h ≫ g)
        ⟨by rw [CommRingCat.ofHom_comp, Spec.map_comp, (hh.horiz_comp hg).w]⟩ w := by
  refine ext rfl fun a ↦ ?_
  simp only [mapOfCommSq_seminorm_apply, Scheme.residueFieldMap_comp]
  -- The remaining `residueFieldCongr` is taken along an equation of definitionally equal points.
  rfl

end MapOfCommSq

/-- The continuous map `(X / k)^an → (Y / k)^an` induced by a morphism `g : X ⟶ Y` of schemes over
`Spec k`: a point `(x, |·|)` goes to `(g x, |·| ∘ g^♯)`, where `g^♯ : κ(g x) → κ(x)` is the map of
residue fields. It is `TauCeti.SchemeAnalytification.mapOfCommSq` for the identity of `k`. -/
-- The body is exposed: the seminorm of `map g y` lives on the residue field at `(map g y).point`,
-- which consumers must identify definitionally with the residue field at `g.left y.point`.
@[expose] noncomputable def map (g : X ⟶ Y) :
    C(SchemeAnalytification X, SchemeAnalytification Y) :=
  mapOfCommSq (RingHom.id k) RingHom.isBounded_id g.left
    ⟨by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, Over.w]⟩

/-- The map induced by a morphism over `Spec k` is `TauCeti.SchemeAnalytification.mapOfCommSq` for
the identity of `k`. Not a simp lemma: `map` is the simpler form. -/
theorem map_eq_mapOfCommSq (g : X ⟶ Y) :
    map g = mapOfCommSq (RingHom.id k) RingHom.isBounded_id g.left
      ⟨by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, Over.w]⟩ :=
  (rfl)

/-- The point of `X` under `map g y` is the image under `g` of the point under `y`. -/
@[simp]
theorem map_point (g : X ⟶ Y) (y : SchemeAnalytification X) :
    (map g y).point = g.left y.point :=
  (rfl)

/-- The seminorm of `map g y` is that of `y` composed with the map of residue fields. -/
@[simp]
theorem map_seminorm_apply (g : X ⟶ Y) (y : SchemeAnalytification X)
    (a : Y.left.residueField (map g y).point) :
    (map g y).seminorm a = y.seminorm (g.left.residueFieldMap y.point a) :=
  MulRingSeminorm.comp_apply _ _ _

/-- The identity induces the identity of the analytification. -/
@[simp]
theorem map_id : map (𝟙 X) = ContinuousMap.id _ := by
  ext y : 1
  refine ext rfl fun a ↦ ?_
  simp only [map_seminorm_apply, Over.id_left, Scheme.residueFieldMap_id]
  -- The remaining `residueFieldCongr` is taken along an equation of definitionally equal points.
  rfl

/-- The analytification of a composite is the composite of the analytifications. -/
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = (map g).comp (map f) := by
  ext y : 1
  simp only [ContinuousMap.comp_apply, map_eq_mapOfCommSq, mapOfCommSq_mapOfCommSq,
    RingHom.comp_id, Over.comp_left]

/-- A morphism over `Spec k` commutes with the structure maps to `M(k)`. -/
@[simp]
theorem toSpectrum_map (g : X ⟶ Y) (y : SchemeAnalytification X) :
    toSpectrum (map g y) = toSpectrum y := by
  rw [map_eq_mapOfCommSq, toSpectrum_mapOfCommSq, Spectrum.comap_id, ContinuousMap.id_apply]

section MapOfCommSq

variable {K : Type u} [SeminormedCommRing K] {W W' : Over (Spec (CommRingCat.of K))}
  (φ : k →+* K) (hφ : φ.IsBounded) (g : W.left ⟶ X.left)
  (hg : CommSq g W.hom X.hom (Spec.map (CommRingCat.ofHom φ)))

/-- `TauCeti.SchemeAnalytification.mapOfCommSq` after the map induced by a morphism over `Spec K`
is `TauCeti.SchemeAnalytification.mapOfCommSq` of the composite. -/
theorem mapOfCommSq_map (h : W' ⟶ W) (w : SchemeAnalytification W') :
    mapOfCommSq φ hφ g hg (map h w) =
      mapOfCommSq φ hφ (h.left ≫ g) ⟨by rw [Category.assoc, hg.w, ← Category.assoc, Over.w]⟩ w := by
  simp only [map_eq_mapOfCommSq, mapOfCommSq_mapOfCommSq, RingHom.id_comp]

/-- The map induced by a morphism over `Spec k` after `TauCeti.SchemeAnalytification.mapOfCommSq`
is `TauCeti.SchemeAnalytification.mapOfCommSq` of the composite. -/
theorem map_mapOfCommSq (h : X ⟶ Y) (w : SchemeAnalytification W) :
    map h (mapOfCommSq φ hφ g hg w) =
      mapOfCommSq φ hφ (g ≫ h.left) ⟨by rw [Category.assoc, Over.w, hg.w]⟩ w := by
  simp only [map_eq_mapOfCommSq, mapOfCommSq_mapOfCommSq, RingHom.comp_id]

end MapOfCommSq

section NormedField

variable {K : Type u} [NormedField K] {W : Over (Spec (CommRingCat.of K))}

/-- Over a normed field `K`, every point of the analytification restricts to the norm of `K`: its
image in `M(K)` is the norm point (`TauCeti.Spectrum.eq_normPoint`). Not a simp lemma: `simp`
rewrites the image of `c` in the residue field into the value of a global section. -/
theorem seminorm_algebraMap_eq (w : SchemeAnalytification W) (c : K) :
    w.seminorm (algebraMap K (W.left.residueField w.point) c) = ‖c‖ :=
  (toSpectrum_apply w c).symm.trans (Spectrum.eq_normPoint_iff.mp (toSpectrum w).eq_normPoint c)

end NormedField

/-! ### Open immersions -/

section OpenImmersion

variable (g : X ⟶ Y) [IsOpenImmersion g.left]

/-- The image of the map induced by an open immersion consists of the points over its image. -/
theorem range_map : range (map g) = {y | y.point ∈ range g.left} := by
  refine Subset.antisymm (range_subset_iff.mpr fun y ↦ ⟨y.point, rfl⟩) ?_
  rintro ⟨_, p, hp⟩ ⟨x, rfl⟩
  let e := asIso (g.left.residueFieldMap x)
  refine ⟨⟨x, p.comp (ConcreteCategory.hom e.inv), fun c ↦ ?_⟩, mk_eq_mk_iff.mpr ?_⟩
  · rw [MulRingSeminorm.comp_apply, ← g.left.residueFieldMap_algebraMap k x c,
      ← asIso_hom (g.left.residueFieldMap x), Iso.hom_inv_id_apply]
    exact hp c
  · ext a
    rw [MulRingSeminorm.comp_apply, MulRingSeminorm.comp_apply]
    exact congrArg p (e.hom_inv_id_apply a)

/-- The map induced by an open immersion of schemes over `Spec k` is injective. -/
theorem map_injective : Function.Injective (map g) := by
  rintro ⟨x, p, hp⟩ ⟨x', p', hp'⟩ h
  obtain rfl : x = x' := g.left.isOpenEmbedding.injective (congrArg point h)
  refine mk_eq_mk_iff.mpr (MulRingSeminorm.ext fun a ↦ ?_)
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (g.left.residueFieldMap x)).2 a
  -- Both points of `h` lie over `g x`, so `h` is an equality of seminorms on `κ(g x)`.
  exact (map_seminorm_apply g ⟨x, p, hp⟩ b).symm.trans <|
    (DFunLike.congr_fun (mk_eq_mk_iff.mp h) b).trans (map_seminorm_apply g ⟨x, p', hp'⟩ b)

/-- A generating open set of `(X / k)^an` is the preimage of a generating open set of `(Y / k)^an`
under the map induced by an open immersion `g`: the one defined by the image of the open set and
the section corresponding to the given one. -/
private theorem preimage_map_setOf_evalAt_mem (U : X.left.Opens) (f : Γ(X.left, U)) (W : Set ℝ) :
    map g ⁻¹' {y | ∃ h, evalAt (g.left ''ᵁ U) ((g.left.appIso U).inv f) y h ∈ W} =
      {y | ∃ h, evalAt U f y h ∈ W} := by
  ext y
  have hmem : g.left y.point ∈ g.left ''ᵁ U ↔ y.point ∈ U :=
    g.left.isOpenEmbedding.injective.mem_set_image
  have heval (h : y.point ∈ U) (hg : (map g y).point ∈ g.left ''ᵁ U) :
      evalAt (g.left ''ᵁ U) ((g.left.appIso U).inv f) (map g y) hg = evalAt U f y h :=
    (map_seminorm_apply g y _).trans <|
      congrArg y.seminorm (g.left.residueFieldMap_evaluation_appIso_inv f y.point h hg)
  exact ⟨fun ⟨h, hf⟩ ↦ ⟨hmem.mp h, (heval _ h).subst hf⟩,
    fun ⟨h, hf⟩ ↦ ⟨hmem.mpr h, (heval h _).symm.subst hf⟩⟩

/-- The map induced by an open immersion of schemes over `Spec k` is an open embedding. -/
theorem isOpenEmbedding_map : IsOpenEmbedding (map g) := by
  refine ⟨⟨⟨le_antisymm (continuous_iff_le_induced.mp (map g).continuous) ?_⟩,
    map_injective g⟩, ?_⟩
  · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro _ ⟨U, f, W, hW, rfl⟩
    exact isOpen_induced_iff.mpr ⟨_, isOpen_setOf_evalAt_mem _ _ hW,
      preimage_map_setOf_evalAt_mem g U f W⟩
  · rw [range_map]
    exact isOpen_setOf_point_mem g.left.opensRange

end OpenImmersion

/-! ### The analytification of an affine scheme -/

section Spec

variable {A : Type u} [CommRing A] [Algebra k A]

/-- The point `a ↦ |a(𝔭)|` of `TauCeti.AffineAnalytification k A` attached to a point `(𝔭, |·|)` of
the analytification of the scheme `Spec A`. -/
private noncomputable def toAffine
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))) :
    AffineAnalytification k A :=
  ⟨y.seminorm.comp ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec (CommRingCat.of A)).Γevaluation y.point).hom, fun c ↦ by
    rw [MulRingSeminorm.comp_apply]
    exact (congrArg y.seminorm
      (Scheme.Spec.algebraMap_residueField_apply k (.of A) y.point c)).symm.trans_le
        (y.seminorm_algebraMap_le c)⟩

private theorem toAffine_apply
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))))
    (a : A) : toAffine y a = y.seminorm ((Spec (CommRingCat.of A)).Γevaluation y.point
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) :=
  MulRingSeminorm.comp_apply _ _ _

/-- The absolute value induced by a multiplicative seminorm `z` on `A` on the residue field of
`Spec A` at the point `𝔭` given by the kernel of `z`. -/
private noncomputable def residueSeminorm (z : AffineAnalytification k A)
    (𝔭 : Spec (CommRingCat.of A)) (h𝔭 : ∀ a : A, a ∈ 𝔭.asIdeal ↔ z a = 0) :
    MulRingSeminorm ((Spec (CommRingCat.of A)).residueField 𝔭) :=
  z.toMulRingSeminorm.extendToField
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Spec (CommRingCat.of A)).Γevaluation 𝔭).hom
    (fun a ↦ (Scheme.Spec.Γevaluation_eq_zero_iff.trans (h𝔭 a)).symm)
    (Scheme.Spec.exists_Γevaluation_eq_div 𝔭)

private theorem residueSeminorm_Γevaluation (z : AffineAnalytification k A)
    (𝔭 : Spec (CommRingCat.of A)) (h𝔭 : ∀ a : A, a ∈ 𝔭.asIdeal ↔ z a = 0) (a : A) :
    residueSeminorm z 𝔭 h𝔭 ((Spec (CommRingCat.of A)).Γevaluation 𝔭
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = z a :=
  z.toMulRingSeminorm.extendToField_apply
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Spec (CommRingCat.of A)).Γevaluation 𝔭).hom _ _ a

/-- The point of the analytification of the scheme `Spec A` attached to a multiplicative seminorm
`z` on `A`: the prime `𝔭 = ker z` with the absolute value induced by `z` on the residue field at
`𝔭`. -/
private noncomputable def ofAffine (z : AffineAnalytification k A) :
    SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) where
  point := AffineAnalytification.toPrimeSpectrum z
  seminorm := residueSeminorm z _ (AffineAnalytification.mem_toPrimeSpectrum_asIdeal z)
  seminorm_algebraMap_le c :=
    (congrArg (residueSeminorm z _ _)
      (Scheme.Spec.algebraMap_residueField_apply k (.of A) _ c)).trans_le <|
      (residueSeminorm_Γevaluation z _ _ _).trans_le (z.apply_algebraMap_le c)

private theorem ofAffine_seminorm_Γevaluation (z : AffineAnalytification k A) (a : A) :
    (ofAffine z).seminorm ((Spec (CommRingCat.of A)).Γevaluation (ofAffine z).point
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = z a :=
  residueSeminorm_Γevaluation z _ (AffineAnalytification.mem_toPrimeSpectrum_asIdeal z) a

private theorem toAffine_ofAffine (z : AffineAnalytification k A) : toAffine (ofAffine z) = z :=
  AffineAnalytification.ext fun a ↦ by rw [toAffine_apply, ofAffine_seminorm_Γevaluation]

private theorem toAffine_injective : Function.Injective (toAffine (k := k) (A := A)) := by
  rintro ⟨x, p, hp⟩ ⟨x', p', hp'⟩ h
  have hfun (a : A) :
      p ((Spec (CommRingCat.of A)).Γevaluation x ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
        p' ((Spec (CommRingCat.of A)).Γevaluation x'
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) := by
    simpa only [toAffine_apply] using congrArg (fun z : AffineAnalytification k A ↦ z a) h
  obtain rfl : x = x' := PrimeSpectrum.ext <| Ideal.ext fun a ↦
    Scheme.Spec.Γevaluation_eq_zero_iff.symm.trans <| (map_eq_zero p).symm.trans <|
      (Eq.congr_left (hfun a)).trans <| (map_eq_zero p').trans Scheme.Spec.Γevaluation_eq_zero_iff
  exact mk_eq_mk_iff.mpr (MulRingSeminorm.ext_of_forall_eq_div
    (e := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec (CommRingCat.of A)).Γevaluation x).hom) (Scheme.Spec.exists_Γevaluation_eq_div x) hfun)

private theorem continuous_toAffine : Continuous (toAffine (k := k) (A := A)) :=
  AffineAnalytification.continuous_iff.mpr fun a ↦
    (continuous_evalAt_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)).congr fun y ↦
      (toAffine_apply y a).symm

/-- If a section `f` satisfies `f(y) h(y) ^ n = a(y)` at a point `y` with `h(y) ≠ 0`, then `|f(y)|`
is the quotient of the values of `toAffine y` at `a` and `h ^ n`. -/
private theorem evalAt_eq_toAffine_div {V : (Spec (CommRingCat.of A)).Opens}
    {f : Γ(Spec (CommRingCat.of A), V)} {a h : A} {n : ℕ}
    {y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))}
    (hy : y.point ∈ V) (h0 : toAffine y h ≠ 0)
    (hf : (Spec (CommRingCat.of A)).evaluation V y.point hy f *
      (Spec (CommRingCat.of A)).Γevaluation y.point
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv h) ^ n =
      (Spec (CommRingCat.of A)).Γevaluation y.point
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) :
    evalAt V f y hy = toAffine y a / toAffine y h ^ n := by
  refine eq_div_of_mul_eq (pow_ne_zero n h0) ?_
  rw [toAffine_apply, toAffine_apply, ← map_pow, ← map_mul]
  exact congrArg y.seminorm hf

/-- The image under `toAffine` of a generating open set of the analytification of the scheme
`Spec A` is open: near each of its points the section is a fraction `a / h ^ n`, and the condition
`|a| / |h| ^ n ∈ W` with `|h| ≠ 0` is open for pointwise convergence. -/
private theorem isOpen_image_toAffine (V : (Spec (CommRingCat.of A)).Opens)
    (f : Γ(Spec (CommRingCat.of A), V)) {W : Set ℝ} (hW : IsOpen W) :
    IsOpen (toAffine (k := k) '' {y | ∃ h, evalAt V f y h ∈ W}) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨y, ⟨hyV, hyW⟩, rfl⟩
  obtain ⟨h, a, n, hh, hf⟩ := Scheme.Spec.exists_evaluation_mul_pow_eq f hyV
  refine ⟨{z | z h ≠ 0} ∩ (fun z : AffineAnalytification k A ↦ z a / z h ^ n) ⁻¹' W, ?_, ?_, ?_⟩
  · rintro z ⟨hz0, hzW⟩
    obtain ⟨hzV, hz⟩ := hf (ofAffine z).point
      (fun hmem ↦ hz0 ((AffineAnalytification.mem_toPrimeSpectrum_asIdeal z h).mp hmem))
    refine ⟨ofAffine z, ⟨hzV, ?_⟩, toAffine_ofAffine z⟩
    rwa [evalAt_eq_toAffine_div hzV (by rwa [toAffine_ofAffine]) hz, toAffine_ofAffine]
  · exact ((AffineAnalytification.continuous_eval a).continuousOn.div
      ((AffineAnalytification.continuous_eval h).pow n).continuousOn
      fun z hz ↦ pow_ne_zero n hz).isOpen_inter_preimage
      (isOpen_ne_fun (AffineAnalytification.continuous_eval h) continuous_const) hW
  · obtain ⟨_, hy⟩ := hf y.point hh
    have hy0 : toAffine y h ≠ 0 := by
      rw [toAffine_apply]
      exact (map_ne_zero y.seminorm).mpr (Scheme.Spec.Γevaluation_eq_zero_iff.not.mpr hh)
    exact ⟨hy0, by rwa [evalAt_eq_toAffine_div hyV hy0 hy] at hyW⟩

private theorem isInducing_toAffine : IsInducing (toAffine (k := k) (A := A)) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp continuous_toAffine) ?_⟩
  refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
  rintro _ ⟨V, f, W, hW, rfl⟩
  exact isOpen_induced_iff.mpr
    ⟨_, isOpen_image_toAffine V f hW, preimage_image_eq _ toAffine_injective⟩

variable (A) in
/-- **The analytification of an affine scheme.** For a `k`-algebra `A`, the analytification of the
scheme `Spec A` over `Spec k` is homeomorphic to `TauCeti.AffineAnalytification k A`, the space of
multiplicative seminorms on `A` bounded on `k` with the topology of pointwise convergence. A point
`(𝔭, |·|)` goes to the seminorm `a ↦ |a(𝔭)|` (`TauCeti.SchemeAnalytification.specHomeomorph_apply`);
conversely a seminorm goes to its kernel (`TauCeti.SchemeAnalytification.point_specHomeomorph_symm`)
together with the absolute value it induces on the residue field there
(`TauCeti.SchemeAnalytification.seminorm_specHomeomorph_symm`). -/
noncomputable def specHomeomorph :
    SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ≃ₜ
      AffineAnalytification k A :=
  Equiv.toHomeomorphOfIsInducing
    { toFun := toAffine
      invFun := ofAffine
      left_inv := fun y ↦ toAffine_injective (toAffine_ofAffine (toAffine y))
      right_inv := toAffine_ofAffine }
    isInducing_toAffine

@[simp]
theorem specHomeomorph_apply
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))) (a : A) :
    specHomeomorph A y a = y.seminorm ((Spec (CommRingCat.of A)).Γevaluation y.point
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) :=
  toAffine_apply y a

@[simp]
theorem point_specHomeomorph_symm (z : AffineAnalytification k A) :
    ((specHomeomorph A).symm z).point = AffineAnalytification.toPrimeSpectrum z :=
  (rfl)

/-- The absolute value on the residue field at the kernel of `z` attached to `z` takes the value
`z a` at the image of `a`. Not a simp lemma: `CategoryTheory.Over.mk_left` rewrites the type of the
seminorm on the left-hand side. -/
theorem seminorm_specHomeomorph_symm (z : AffineAnalytification k A) (a : A) :
    ((specHomeomorph A).symm z).seminorm
      ((Spec (CommRingCat.of A)).Γevaluation ((specHomeomorph A).symm z).point
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = z a := by
  rw [← specHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The kernel of the seminorm `a ↦ |a(𝔭)|` is the prime `𝔭`. -/
@[simp]
theorem toPrimeSpectrum_specHomeomorph
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))) :
    AffineAnalytification.toPrimeSpectrum (specHomeomorph A y) = y.point := by
  rw [← point_specHomeomorph_symm, Homeomorph.symm_apply_apply]

/-- `TauCeti.SchemeAnalytification.specHomeomorph` commutes with the structure maps to `M(k)`. -/
@[simp]
theorem toSpectrum_specHomeomorph
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))) :
    AffineAnalytification.toSpectrum (specHomeomorph A y) = toSpectrum y :=
  Spectrum.ext fun c ↦ by
    rw [AffineAnalytification.toSpectrum_apply, toSpectrum_apply]
    exact (toAffine_apply y _).trans
      (congrArg y.seminorm (Scheme.Spec.algebraMap_residueField_apply k (.of A) y.point c)).symm

/-- `TauCeti.SchemeAnalytification.specHomeomorph` is natural along a change of base: for a bounded
ring homomorphism `φ : k →+* K` and a ring homomorphism `q : A →+* B` from a `k`-algebra to a
`K`-algebra lying over `φ`, the map of analytifications induced by `Spec q : Spec B → Spec A`
corresponds to composition of seminorms with `q`. -/
theorem specHomeomorph_mapOfCommSq_specMap {K B : Type u} [SeminormedCommRing K] [CommRing B]
    [Algebra K B] (φ : k →+* K) (hφ : φ.IsBounded) (q : A →+* B)
    (hq : CommSq (Spec.map (CommRingCat.ofHom q))
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K B)))).hom
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))).hom
      (Spec.map (CommRingCat.ofHom φ)))
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K B))))) (a : A) :
    specHomeomorph A (mapOfCommSq φ hφ (Spec.map (CommRingCat.ofHom q)) hq y) a =
      specHomeomorph B y (q a) := by
  rw [specHomeomorph_apply, specHomeomorph_apply, mapOfCommSq_seminorm_apply]
  exact congrArg y.seminorm <|
    (Scheme.Γevaluation_naturality_apply (Spec.map (CommRingCat.ofHom q)) y.point _).trans
      (congrArg _ (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)) a).symm)

variable {B : Type u} [CommRing B] [Algebra k B] in
/-- `TauCeti.SchemeAnalytification.specHomeomorph` is natural: for a `k`-algebra homomorphism
`q : A →ₐ[k] B`, the map of analytifications induced by `Spec q : Spec B → Spec A` corresponds to
`TauCeti.AffineAnalytification.comap q`, composition of seminorms with `q`. -/
theorem specHomeomorph_map_specMap (q : A →ₐ[k] B)
    (hq : Spec.map (CommRingCat.ofHom (q : A →+* B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))))) :
    specHomeomorph A (map (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))))
      (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))
      (Spec.map (CommRingCat.ofHom (q : A →+* B))) hq) y) =
      AffineAnalytification.comap q (specHomeomorph B y) :=
  AffineAnalytification.ext fun a ↦ by
    simp only [map_eq_mapOfCommSq, Over.homMk_left, specHomeomorph_mapOfCommSq_specMap,
      AffineAnalytification.comap_apply, RingHom.coe_coe]

end Spec

/-! ### Affine charts -/

section Chart

variable {A : Type u} [CommRing A] [Algebra k A] (ι : Spec (CommRingCat.of A) ⟶ X.left)
  (hι : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The affine chart `TauCeti.AffineAnalytification k A → (X / k)^an` attached to a morphism
`ι : Spec A ⟶ X` over `Spec k`: the map induced by `ι`, with the analytification of the scheme
`Spec A` realized as `TauCeti.AffineAnalytification k A`
(`TauCeti.SchemeAnalytification.affineChart_apply`). For an open immersion `ι` it is an open
embedding onto the points over the image of `ι`
(`TauCeti.SchemeAnalytification.isOpenEmbedding_affineChart`,
`TauCeti.SchemeAnalytification.range_affineChart`). -/
noncomputable def affineChart : C(AffineAnalytification k A, SchemeAnalytification X) :=
  (map (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι)).comp
    (specHomeomorph A).symm.toContinuousMap

/-- The affine chart of `ι` is the inverse of `TauCeti.SchemeAnalytification.specHomeomorph`
followed by the map induced by `ι`. With `TauCeti.SchemeAnalytification.map_seminorm_apply` and
`TauCeti.SchemeAnalytification.seminorm_specHomeomorph_symm` this computes its seminorms. -/
theorem affineChart_apply (z : AffineAnalytification k A) :
    affineChart ι hι z =
      map (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι)
        ((specHomeomorph A).symm z) :=
  (rfl)

@[simp]
theorem point_affineChart (z : AffineAnalytification k A) :
    (affineChart ι hι z).point = ι (AffineAnalytification.toPrimeSpectrum z) :=
  (rfl)

@[simp]
theorem toSpectrum_affineChart (z : AffineAnalytification k A) :
    toSpectrum (affineChart ι hι z) = AffineAnalytification.toSpectrum z := by
  rw [affineChart_apply, toSpectrum_map, ← toSpectrum_specHomeomorph, Homeomorph.apply_symm_apply]

variable {B : Type u} [CommRing B] [Algebra k B] in
/-- The affine chart of `Spec B → Spec A → X`, for a `k`-algebra homomorphism `q : A →ₐ[k] B`, is
the affine chart of `ι : Spec A → X` composed with `TauCeti.AffineAnalytification.comap q`. -/
theorem affineChart_specMap_comp (q : A →ₐ[k] B)
    (hqι : (Spec.map (CommRingCat.ofHom (q : A →+* B)) ≫ ι) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (z : AffineAnalytification k B) :
    affineChart (Spec.map (CommRingCat.ofHom (q : A →+* B)) ≫ ι) hqι z =
      affineChart ι hι (AffineAnalytification.comap q z) := by
  have hq : Spec.map (CommRingCat.ofHom (q : A →+* B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) =
        Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, q.comp_algebraMap]
  have hhom : Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))))
      (Spec.map (CommRingCat.ofHom (q : A →+* B)) ≫ ι) hqι =
        Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))))
          (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))
          (Spec.map (CommRingCat.ofHom (q : A →+* B))) hq ≫
        Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι := by
    ext
    simp
  rw [affineChart_apply, affineChart_apply, hhom, map_comp, ContinuousMap.comp_apply]
  congr 1
  apply (specHomeomorph A).injective
  rw [specHomeomorph_map_specMap, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

variable [IsOpenImmersion ι]

/-- As a morphism over `Spec k`, an open immersion `ι` is still an open immersion. -/
private theorem isOpenImmersion_homMk_left : IsOpenImmersion
    (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι).left := by
  have h : (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι).left =
      ι := Over.homMk_left _ _
  rwa [h]

/-- The affine chart attached to an open immersion is an open embedding. -/
theorem isOpenEmbedding_affineChart : IsOpenEmbedding (affineChart ι hι) :=
  have := isOpenImmersion_homMk_left ι hι
  (isOpenEmbedding_map _).comp (specHomeomorph A).symm.isOpenEmbedding

/-- The image of the affine chart attached to an open immersion `ι` consists of the points over the
image of `ι`. -/
theorem range_affineChart : range (affineChart ι hι) = {y | y.point ∈ range ι} := by
  have := isOpenImmersion_homMk_left ι hι
  rw [affineChart, ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, range_comp,
    Homeomorph.range_coe, image_univ, range_map]
  exact congrArg (fun f : Spec (CommRingCat.of A) ⟶ X.left ↦ point ⁻¹' range f)
    (Over.homMk_left _ _)

/-- The image of the affine chart attached to an affine open `W` of `X` consists of the points over
`W`. -/
theorem range_affineChart_fromSpec {W : X.left.Opens} (hW : IsAffineOpen W)
    [Algebra k Γ(X.left, W)]
    (hi : hW.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, W)))) :
    range (affineChart hW.fromSpec hi) = {y | y.point ∈ W} := by
  simp only [range_affineChart, hW.range_fromSpec, SetLike.mem_coe]

end Chart

/-! ### Hausdorffness and local compactness -/

section Separated

open Filter

variable {A : Type u} [CommRing A] [Algebra k A]

/-- Affine charts along equal morphisms are equal. -/
private theorem affineChart_congr {ι ι' : Spec (CommRingCat.of A) ⟶ X.left} (h : ι = ι')
    (hι : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hι' : ι' ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    affineChart ι hι = affineChart ι' hι' := by
  subst h
  rfl

/-- If a filter converges, along the affine chart of `Spec C → Spec A → X`, to a point in the
affine chart of `ι : Spec A → X`, then its restriction along `q : A →ₐ[k] C` converges to the
corresponding point of `(Spec A / k)^an`. -/
private theorem tendsto_comap_of_tendsto_affineChart {C : Type u} [CommRing C] [Algebra k C]
    (ι : Spec (CommRingCat.of A) ⟶ X.left) [IsOpenImmersion ι]
    (hι : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) (q : A →ₐ[k] C)
    (hqι : (Spec.map (CommRingCat.ofHom (q : A →+* C)) ≫ ι) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k C)))
    {l : Filter (AffineAnalytification k C)} {y : AffineAnalytification k A}
    (h : Tendsto (affineChart _ hqι) l (𝓝 (affineChart ι hι y))) :
    Tendsto (AffineAnalytification.comap q) l (𝓝 y) := by
  rw [(isOpenEmbedding_affineChart ι hι).isEmbedding.tendsto_nhds_iff]
  have : affineChart ι hι ∘ AffineAnalytification.comap q = affineChart _ hqι :=
    funext fun w => (affineChart_specMap_comp ι hι q hqι w).symm
  rwa [this]

/-- **The analytification of a scheme separated over `Spec k` is Hausdorff.** -/
instance instT2Space [IsSeparated X.hom] : T2Space (SchemeAnalytification X) := by
  refine t2_iff_ultrafilter.mpr fun {y z} 𝒰 hy hz => ?_
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y.point)
  obtain ⟨A, _, _, ιA, _, hA, hrA⟩ := hU.exists_isOpenImmersion_range_eq X.hom
  obtain ⟨V, hV, hzV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z.point)
  obtain ⟨B, _, _, ιB, _, hB, hrB⟩ := hV.exists_isOpenImmersion_range_eq X.hom
  obtain ⟨C, _, _, qA, qB, hq, _, hAB, hrange⟩ :=
    exists_surjective_productMap_of_isSeparated X.hom ιA hA ιB hB
  have hψA : (Spec.map (CommRingCat.ofHom (qA : A →+* C)) ≫ ιA) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k C)) := by
    rw [Category.assoc, hA, ← Spec.map_comp, ← CommRingCat.ofHom_comp, qA.comp_algebraMap]
  have hψB : (Spec.map (CommRingCat.ofHom (qB : B →+* C)) ≫ ιB) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k C)) := by
    rw [Category.assoc, hB, ← Spec.map_comp, ← CommRingCat.ofHom_comp, qB.comp_algebraMap]
  -- The chart of `Spec C`, the intersection of the two charts.
  set ψ := affineChart _ hψA
  have hψ := isOpenEmbedding_affineChart _ hψA
  obtain ⟨yA, rfl⟩ : y ∈ range (affineChart ιA hA) := by rw [range_affineChart, hrA]; exact hyU
  obtain ⟨zB, rfl⟩ : z ∈ range (affineChart ιB hB) := by rw [range_affineChart, hrB]; exact hzV
  have hmem : range ψ ∈ 𝒰 := by
    have hrψ : range ψ = range (affineChart ιA hA) ∩ range (affineChart ιB hB) := by
      simp only [ψ, range_affineChart, hrange, mem_inter_iff, ofPred_and]
    rw [hrψ]
    exact inter_mem
      (hy ((isOpenEmbedding_affineChart ιA hA).isOpen_range.mem_nhds (mem_range_self yA)))
      (hz ((isOpenEmbedding_affineChart ιB hB).isOpen_range.mem_nhds (mem_range_self zB)))
  -- Pull the ultrafilter back to the chart `ψ` and restrict it to `A` and to `B`.
  set 𝒰' := 𝒰.comap hψ.injective hmem
  have hmap : Filter.map ψ (𝒰' : Filter (AffineAnalytification k C)) = 𝒰 :=
    Filter.map_comap_of_mem hmem
  have htA := tendsto_comap_of_tendsto_affineChart ιA hA qA hψA (by rwa [Tendsto, hmap])
  have htB := tendsto_comap_of_tendsto_affineChart ιB hB qB hψB
    (by rwa [affineChart_congr hAB.symm hψB hψA, Tendsto, hmap])
  obtain ⟨w, hw, -⟩ := (isProperMap_iff_ultrafilter.mp
    (AffineAnalytification.isProperMap_comap_prodMk_comap qA qB hq)).2 (htA.prodMk_nhds htB)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  rw [← affineChart_specMap_comp ιA hA qA hψA, ← affineChart_specMap_comp ιB hB qB hψB]
  exact DFunLike.congr_fun (affineChart_congr hAB hψA hψB) w

end Separated

section FiniteType

open Filter

variable [LocallyOfFiniteType X.hom]

/-- Every point of `X` lies in the image of an open immersion `ι : Spec A → X` over `Spec k` with
`A` of finite type over `k`. -/
private theorem exists_isOpenImmersion_mem_range (x : X.left) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
      (ι : Spec (CommRingCat.of A) ⟶ X.left) (_ : IsOpenImmersion ι)
      (_ : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))), x ∈ range ι := by
  obtain ⟨A, g, _, y, φ, hφ, rfl, hA⟩ := X.hom.exists_isOpenImmersion_finiteType x
  let : Algebra k A := φ.hom.toAlgebra
  exact ⟨A, _, _, RingHom.finiteType_algebraMap.mp hA, g, inferInstance, hφ.symm,
    mem_range_self y⟩

/-- **The analytification of a scheme locally of finite type over `k` is locally compact.** It is
covered by the open affine charts of finitely generated `k`-algebras, which are locally compact
(`TauCeti.AffineAnalytification.instWeaklyLocallyCompactSpace`). -/
instance instLocallyCompactSpace : LocallyCompactSpace (SchemeAnalytification X) := by
  refine TauCeti.locallyCompactSpace_of_forall_exists_mem_nhds fun y => ?_
  obtain ⟨A, _, _, _, ι, _, hι, hy⟩ := exists_isOpenImmersion_mem_range y.point
  have he := isOpenEmbedding_affineChart ι hι
  exact ⟨range (affineChart ι hι), he.isOpen_range.mem_nhds (by rw [range_affineChart]; exact hy),
    he.isEmbedding.toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace⟩

/-- The analytification of a quasi-compact scheme locally of finite type over `k`, for instance of
a scheme of finite type over `k`, is σ-compact: it is covered by finitely many affine charts of
finitely generated `k`-algebras, which are σ-compact
(`TauCeti.AffineAnalytification.instSigmaCompactSpace`). -/
instance instSigmaCompactSpace [CompactSpace X.left] :
    SigmaCompactSpace (SchemeAnalytification X) := by
  choose A _ _ _ ι _ hι hx using exists_isOpenImmersion_mem_range (X := X)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => range (ι x))
    (fun x => (ι x).isOpenEmbedding.isOpen_range) fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  refine isSigmaCompact_univ_iff.mp ?_
  convert isSigmaCompact_biUnion t.countable_toSet
    fun x _ => isSigmaCompact_range (affineChart (ι x) (hι x)).continuous
  refine (eq_univ_of_forall fun y => ?_).symm
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht (mem_univ y.point))
  exact mem_iUnion₂.mpr ⟨x, hxt, by rw [range_affineChart]; exact hyx⟩

end FiniteType

section Fiber

/-! ### The fibres of the structure map -/

open scoped MulRingSeminorm TensorProduct

variable {X : Over (Spec (CommRingCat.of k))} (v : Spectrum k)

variable (X) in
/-- The map from the analytification of the base change `X ×_{Spec k} Spec ℋ(v)` over the
completed residue field `ℋ(v)` to `(X / k)^an`, induced by the projection to `X`. -/
private noncomputable abbrev fromBaseChange :
    C(SchemeAnalytification ((Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X), SchemeAnalytification X) :=
  mapOfCommSq (algebraMap k v.toMulRingSeminorm.ResidueField) v.isBounded_residueMap
    (pullback.fst X.hom _) ⟨pullback.condition⟩

/-- The image of `TauCeti.SchemeAnalytification.fromBaseChange` lies over `v`. -/
private theorem toSpectrum_fromBaseChange (y : SchemeAnalytification ((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X)) :
    toSpectrum (fromBaseChange X v y) = v := by
  rw [toSpectrum_mapOfCommSq, (toSpectrum y).eq_normPoint]
  exact v.comap_residueMap_normPoint

section Chart

variable {A : Type u} [CommRing A] [Algebra k A] (ι : Spec (CommRingCat.of A) ⟶ X.left)
  (hι : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The affine chart `Spec (ℋ(v) ⊗[k] A) → X ×_{Spec k} Spec ℋ(v)` of the base change attached to
`ι : Spec A → X`: the tensor-product chart of `ι` and the identity of `Spec ℋ(v)`. -/
private noncomputable abbrev baseChangeChart :
    Spec (CommRingCat.of (v.toMulRingSeminorm.ResidueField ⊗[k] A)) ⟶
      ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X).left :=
  AlgebraicGeometry.tensorProductChart (iA := 𝟙 _) (iC := 𝟙 _)
    (IsPullback.of_hasPullback X.hom (Spec.map (CommRingCat.ofHom
      (algebraMap k v.toMulRingSeminorm.ResidueField)))).flip
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hι])

private theorem baseChangeChart_comp_hom :
    baseChangeChart v ι hι ≫ ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X).hom =
      Spec.map (CommRingCat.ofHom (algebraMap v.toMulRingSeminorm.ResidueField
        (v.toMulRingSeminorm.ResidueField ⊗[k] A))) :=
  (AlgebraicGeometry.tensorProductChart_fst _ _ _).trans (Category.comp_id _)

/-- On `Spec (ℋ(v) ⊗[k] A)`, the map induced by `Spec (A → ℋ(v) ⊗[k] A)` is the inverse of the
affine fibre homeomorphism `TauCeti.AffineAnalytification.fiberHomeomorph`. -/
private theorem mapOfCommSq_specMap_includeRight
    (w : AffineAnalytification v.toMulRingSeminorm.ResidueField
      (v.toMulRingSeminorm.ResidueField ⊗[k] A)) :
    mapOfCommSq (algebraMap k v.toMulRingSeminorm.ResidueField) v.isBounded_residueMap _
        (CommRingCat.isPushout_tensorProduct k v.toMulRingSeminorm.ResidueField A |>
          isPullback_SpecMap_of_isPushout _ _ _ _).flip.toCommSq ((specHomeomorph _).symm w) =
      (specHomeomorph A).symm ((AffineAnalytification.fiberHomeomorph v).symm w).val := by
  refine (specHomeomorph A).injective (AffineAnalytification.ext fun a ↦ ?_)
  rw [specHomeomorph_mapOfCommSq_specMap, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    AffineAnalytification.fiberHomeomorph_symm_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply]

/-- On an affine chart `j : Spec (ℋ(v) ⊗[k] A) → X ×_{Spec k} Spec ℋ(v)` lying over
`ι : Spec A → X`, the map to `(X / k)^an` is the affine chart of `ι` after the inverse of the affine
fibre homeomorphism. -/
private theorem fromBaseChange_affineChart
    (j : Spec (CommRingCat.of (v.toMulRingSeminorm.ResidueField ⊗[k] A)) ⟶
      ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X).left)
    (hj : j ≫ ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X).hom =
      Spec.map (CommRingCat.ofHom (algebraMap v.toMulRingSeminorm.ResidueField
        (v.toMulRingSeminorm.ResidueField ⊗[k] A))))
    (hjι : j ≫ pullback.fst X.hom _ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight :
        A →ₐ[k] v.toMulRingSeminorm.ResidueField ⊗[k] A).toRingHom) ≫ ι)
    (w : AffineAnalytification v.toMulRingSeminorm.ResidueField
      (v.toMulRingSeminorm.ResidueField ⊗[k] A)) :
    fromBaseChange X v (affineChart j hj w) =
      affineChart ι hι ((AffineAnalytification.fiberHomeomorph v).symm w).val := by
  rw [affineChart_apply, affineChart_apply, mapOfCommSq_map,
    ← mapOfCommSq_specMap_includeRight v w, map_mapOfCommSq]
  simp only [Over.homMk_left, hjι]

/-- A point of the base change lies in the affine chart of the base change of `ι` exactly when its
image in `X` lies in the image of `ι`. -/
private theorem mem_range_affineChart_baseChangeChart_iff [IsOpenImmersion ι]
    (y : SchemeAnalytification ((Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X)) :
    y ∈ range (affineChart (baseChangeChart v ι hι) (baseChangeChart_comp_hom v ι hι)) ↔
      (fromBaseChange X v y).point ∈ range ι := by
  rw [range_affineChart, AlgebraicGeometry.range_tensorProductChart, mapOfCommSq_point]
  -- Every point of `Spec ℋ(v)` is in the image of the identity, and the other condition says that
  -- the projection of `y.point` to `X` lies in the image of `ι`.
  exact and_iff_right ⟨_, rfl⟩

end Chart

private theorem fromBaseChange_injective : Function.Injective (fromBaseChange X v) := by
  intro y₁ y₂ h
  obtain ⟨A, _, _, ι, _, hι, hx⟩ :=
    X.hom.exists_isOpenImmersion_mem_range (fromBaseChange X v y₁).point
  obtain ⟨w₁, rfl⟩ := (mem_range_affineChart_baseChangeChart_iff v ι hι y₁).mpr hx
  obtain ⟨w₂, rfl⟩ := (mem_range_affineChart_baseChangeChart_iff v ι hι y₂).mpr (h ▸ hx)
  rw [fromBaseChange_affineChart v ι hι _ _ (AlgebraicGeometry.tensorProductChart_snd _ _ _),
    fromBaseChange_affineChart v ι hι _ _ (AlgebraicGeometry.tensorProductChart_snd _ _ _)] at h
  rw [(AffineAnalytification.fiberHomeomorph v).symm.injective
    (Subtype.ext ((isOpenEmbedding_affineChart ι hι).injective h))]

private theorem exists_fromBaseChange_eq {y : SchemeAnalytification X} (hy : toSpectrum y = v) :
    ∃ y', fromBaseChange X v y' = y := by
  obtain ⟨A, _, _, ι, _, hι, hx⟩ := X.hom.exists_isOpenImmersion_mem_range y.point
  obtain ⟨z, rfl⟩ : y ∈ range (affineChart ι hι) := by rw [range_affineChart]; exact hx
  have hz : AffineAnalytification.toSpectrum z = v := (toSpectrum_affineChart ι hι z).symm.trans hy
  exact ⟨affineChart (baseChangeChart v ι hι) (baseChangeChart_comp_hom v ι hι)
    (AffineAnalytification.fiberHomeomorph v ⟨z, hz⟩), by
      rw [fromBaseChange_affineChart v ι hι _ _ (AlgebraicGeometry.tensorProductChart_snd _ _ _),
        Homeomorph.symm_apply_apply]⟩

private theorem isOpenMap_fromBaseChange :
    IsOpenMap fun y ↦ (⟨fromBaseChange X v y, toSpectrum_fromBaseChange v y⟩ :
      {y : SchemeAnalytification X // toSpectrum y = v}) := by
  refine isOpenMap_iff_nhds_le.mpr fun y ↦ ?_
  obtain ⟨A, _, _, ι, _, hι, hx⟩ :=
    X.hom.exists_isOpenImmersion_mem_range (fromBaseChange X v y).point
  have hK := isOpenEmbedding_affineChart (baseChangeChart v ι hι) (baseChangeChart_comp_hom v ι hι)
  obtain ⟨w, rfl⟩ := (mem_range_affineChart_baseChangeChart_iff v ι hι y).mpr hx
  have he : IsOpenEmbedding
      fun z : {z : AffineAnalytification k A // AffineAnalytification.toSpectrum z = v} ↦
        (⟨affineChart ι hι z, (toSpectrum_affineChart ι hι z).trans z.property⟩ :
          {y : SchemeAnalytification X // toSpectrum y = v}) :=
    ((isOpenEmbedding_affineChart ι hι).restrictPreimage {y | toSpectrum y = v}).comp
      ((Homeomorph.refl _).subtype fun z ↦ by simp).isOpenEmbedding
  -- Near `y`, the map is the inverse affine fibre homeomorphism followed by the chart of `ι`.
  have hcomp : (fun y ↦ (⟨fromBaseChange X v y, toSpectrum_fromBaseChange v y⟩ :
      {y : SchemeAnalytification X // toSpectrum y = v})) ∘
        affineChart (baseChangeChart v ι hι) (baseChangeChart_comp_hom v ι hι) =
      (fun z ↦ ⟨affineChart ι hι z, (toSpectrum_affineChart ι hι z).trans z.property⟩) ∘
        (AffineAnalytification.fiberHomeomorph v).symm :=
    funext fun w ↦ Subtype.ext (fromBaseChange_affineChart v ι hι _ _
      (AlgebraicGeometry.tensorProductChart_snd _ _ _) w)
  rw [← hK.map_nhds_eq, Filter.map_map, hcomp, ← Filter.map_map, Homeomorph.map_nhds_eq,
    he.map_nhds_eq]
  exact (congrArg 𝓝 (congrFun hcomp w)).le

variable (X) in
/-- **The fibre of the analytification over a point of the base.** For a point `v` of `M(k)` with
completed residue field `ℋ(v)`, the points of `(X / k)^an` lying over `v` form a subspace
homeomorphic to the analytification over `ℋ(v)` of the base change `X ×_{Spec k} Spec ℋ(v)`. The
inverse sends a point to its image under the projection to `X`
(`TauCeti.SchemeAnalytification.coe_fiberHomeomorph_symm`).

This globalizes `TauCeti.AffineAnalytification.fiberHomeomorph`, which identifies the points of
`(Spec A / k)^an` over `v` with those of `(Spec (ℋ(v) ⊗[k] A) / ℋ(v))^an`. -/
noncomputable def fiberHomeomorph :
    {y : SchemeAnalytification X // toSpectrum y = v} ≃ₜ
      SchemeAnalytification ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X) :=
  ((Equiv.ofBijective _ ⟨fun _ _ h ↦ fromBaseChange_injective v (congrArg Subtype.val h),
      fun y ↦ (exists_fromBaseChange_eq v y.property).imp fun _ h ↦ Subtype.ext h⟩)
    |>.toHomeomorphOfContinuousOpen ((fromBaseChange X v).continuous.subtype_mk _)
      (isOpenMap_fromBaseChange v)).symm

/-- The inverse of `TauCeti.SchemeAnalytification.fiberHomeomorph` is the map induced by the
projection `X ×_{Spec k} Spec ℋ(v) → X`, which lies over `Spec ℋ(v) → Spec k`. -/
@[simp]
theorem coe_fiberHomeomorph_symm (y : SchemeAnalytification ((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X)) :
    ((fiberHomeomorph X v).symm y : SchemeAnalytification X) =
      mapOfCommSq (algebraMap k v.toMulRingSeminorm.ResidueField) v.isBounded_residueMap
        (pullback.fst X.hom _) ⟨pullback.condition⟩ y :=
  (rfl)

/-- **Naturality of the fibre identification.** For a morphism `g : X ⟶ Y` over `Spec k`, the map of
fibres over `v` induced by `TauCeti.SchemeAnalytification.map g` corresponds to the map of
analytifications over `ℋ(v)` induced by the base change of `g`. -/
theorem fiberHomeomorph_map {Y : Over (Spec (CommRingCat.of k))} (g : X ⟶ Y)
    (y : {y : SchemeAnalytification X // toSpectrum y = v}) :
    fiberHomeomorph Y v ⟨map g y, (toSpectrum_map g y).trans y.property⟩ =
      map ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).map g) (fiberHomeomorph X v y) := by
  obtain ⟨y, rfl⟩ := (fiberHomeomorph X v).symm.surjective y
  refine (fiberHomeomorph Y v).symm.injective (Subtype.ext ?_)
  rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  rw [Subtype.coe_mk, coe_fiberHomeomorph_symm,
    coe_fiberHomeomorph_symm, mapOfCommSq_map, map_mapOfCommSq]
  simp only [Over.pullback_map_left, pullback.lift_fst]

/-- **The fibre identification on affine charts.** Let `ι : Spec A → X` be a morphism over `Spec k`
and let `j : Spec (ℋ(v) ⊗[k] A) → X ×_{Spec k} Spec ℋ(v)` be its base change: the morphism over
`Spec ℋ(v)` whose projection to `X` is `Spec (A → ℋ(v) ⊗[k] A)` followed by `ι`. Then
`TauCeti.SchemeAnalytification.fiberHomeomorph` sends the affine chart of `ι` at `z` to the affine
chart of `j` at the image of `z` under `TauCeti.AffineAnalytification.fiberHomeomorph`. -/
theorem fiberHomeomorph_affineChart {A : Type u} [CommRing A] [Algebra k A]
    (ι : Spec (CommRingCat.of A) ⟶ X.left)
    (hι : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (j : Spec (CommRingCat.of (v.toMulRingSeminorm.ResidueField ⊗[k] A)) ⟶
      ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X).left)
    (hj : j ≫ ((Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap k v.toMulRingSeminorm.ResidueField)))).obj X).hom =
      Spec.map (CommRingCat.ofHom (algebraMap v.toMulRingSeminorm.ResidueField
        (v.toMulRingSeminorm.ResidueField ⊗[k] A))))
    (hjι : j ≫ pullback.fst X.hom _ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight :
        A →ₐ[k] v.toMulRingSeminorm.ResidueField ⊗[k] A).toRingHom) ≫ ι)
    (z : {z : AffineAnalytification k A // AffineAnalytification.toSpectrum z = v}) :
    fiberHomeomorph X v
        ⟨affineChart ι hι z, (toSpectrum_affineChart ι hι z).trans z.property⟩ =
      affineChart j hj (AffineAnalytification.fiberHomeomorph v z) := by
  refine (fiberHomeomorph X v).symm.injective (Subtype.ext ?_)
  rw [Homeomorph.symm_apply_apply, coe_fiberHomeomorph_symm,
    fromBaseChange_affineChart v ι hι j hj hjι, Homeomorph.symm_apply_apply]

end Fiber

end SchemeAnalytification

end TauCeti
