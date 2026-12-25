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
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.FractionField
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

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
  on the residue field.
* `TauCeti.SchemeAnalytification.map`: a morphism of schemes over `Spec k` induces a continuous map
  of analytifications, functorially. For an open immersion it is an open embedding
  (`TauCeti.SchemeAnalytification.isOpenEmbedding_map`) onto the points over its image
  (`TauCeti.SchemeAnalytification.range_map`).
* `TauCeti.SchemeAnalytification.affineChart`: an open immersion `Spec A → X` over `k` gives an open
  embedding of `TauCeti.AffineAnalytification k A` into `(X / k)^an`, so `(X / k)^an` is covered by
  the open affine charts attached to an affine open cover of `X`
  (`TauCeti.SchemeAnalytification.isOpenEmbedding_affineChart`,
  `TauCeti.SchemeAnalytification.range_affineChart`).
* `TauCeti.SchemeAnalytification.toSpectrum`, `TauCeti.SchemeAnalytification.continuous_point`: the
  continuous structure maps `(X / k)^an → M(k)` and `(X / k)^an → X`.

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §3.4.
* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.1.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite Set Topology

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

/-! ### The structure map to the Berkovich spectrum of the base -/

/-- The image of `c : k` in `κ(x)` is the value at `x` of the global function `c` on `X`. -/
private theorem algebraMap_residueField_apply (x : X.left) (c : k) :
    algebraMap k (X.left.residueField x) c =
      X.left.Γevaluation x (Scheme.Modules.baseRingToGlobalSections k X.left c) := by
  rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
    Scheme.residue_baseRingToStalk]

/-- The structure map `(X / k)^an → M(k)`, restricting a point `(x, |·|)` to `k` along
`k → κ(x)`. -/
noncomputable def toSpectrum : C(SchemeAnalytification X, Spectrum k) where
  toFun y := ⟨y.seminorm.comp (algebraMap k (X.left.residueField y.point)), fun c ↦ by
    simpa only [MulRingSeminorm.comp_apply] using y.seminorm_algebraMap_le c⟩
  continuous_toFun := Spectrum.continuous_iff.mpr fun c ↦ by
    refine (continuous_evalAt_top (Scheme.Modules.baseRingToGlobalSections k X.left c)).congr
      fun y ↦ ?_
    rw [Spectrum.coe_mk, MulRingSeminorm.comp_apply, algebraMap_residueField_apply]

@[simp]
theorem toSpectrum_apply (y : SchemeAnalytification X) (c : k) :
    toSpectrum y c = y.seminorm (algebraMap k (X.left.residueField y.point) c) := by
  rw [toSpectrum, ContinuousMap.coe_mk, Spectrum.coe_mk, MulRingSeminorm.comp_apply]

/-! ### Functoriality -/

/-- The continuous map `(X / k)^an → (Y / k)^an` induced by a morphism `g : X ⟶ Y` of schemes over
`Spec k`: a point `(x, |·|)` goes to `(g x, |·| ∘ g^♯)`, where `g^♯ : κ(g x) → κ(x)` is the map of
residue fields. -/
-- The body is exposed: the seminorm of `map g y` lives on the residue field at `(map g y).point`,
-- which consumers must identify definitionally with the residue field at `g.left y.point`.
@[expose] noncomputable def map (g : X ⟶ Y) :
    C(SchemeAnalytification X, SchemeAnalytification Y) where
  toFun y :=
    ⟨g.left y.point, y.seminorm.comp (ConcreteCategory.hom (g.left.residueFieldMap y.point)),
      fun c ↦ by
        rw [MulRingSeminorm.comp_apply]
        exact (congrArg y.seminorm (g.left.residueFieldMap_algebraMap k y.point c)).trans_le
          (y.seminorm_algebraMap_le c)⟩
  continuous_toFun := continuous_iff.mpr fun V f W hW ↦ by
    convert isOpen_setOf_evalAt_mem (g.left ⁻¹ᵁ V) (g.left.app V f) hW using 1
    ext y
    -- `g x ∈ V` and `x ∈ g ⁻¹ᵁ V` are the same proposition.
    refine ⟨fun ⟨h, hf⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hf⟩ ↦ ⟨g.left.mem_preimage.mp h, ?_⟩⟩
    · dsimp only [evalAt] at hf ⊢
      rwa [MulRingSeminorm.comp_apply, Scheme.evaluation_naturality_apply] at hf
    · dsimp only [evalAt] at hf ⊢
      rwa [MulRingSeminorm.comp_apply, Scheme.evaluation_naturality_apply]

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
  refine ext rfl fun a ↦ ?_
  simp only [map_seminorm_apply, ContinuousMap.comp_apply, Over.comp_left,
    Scheme.residueFieldMap_comp]
  -- The remaining `residueFieldCongr` is taken along an equation of definitionally equal points.
  rfl

/-- A morphism over `Spec k` commutes with the structure maps to `M(k)`. -/
@[simp]
theorem toSpectrum_map (g : X ⟶ Y) (y : SchemeAnalytification X) :
    toSpectrum (map g y) = toSpectrum y :=
  Spectrum.ext fun c ↦ by
    simp only [toSpectrum_apply, map_seminorm_apply]
    exact congrArg y.seminorm (g.left.residueFieldMap_algebraMap k y.point c)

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
  simp only [map, ContinuousMap.coe_mk, mk.injEq, heq_eq_eq, true_and] at h
  simpa only [MulRingSeminorm.comp_apply] using DFunLike.congr_fun h b

/-- A generating open set of `(X / k)^an` is the preimage of a generating open set of `(Y / k)^an`
under the map induced by an open immersion `g`: the one defined by the image of the open set and
the section corresponding to the given one. -/
private theorem preimage_map_setOf_evalAt_mem (U : X.left.Opens) (f : Γ(X.left, U)) (W : Set ℝ) :
    map g ⁻¹' {y | ∃ h, evalAt (g.left ''ᵁ U) ((g.left.appIso U).inv f) y h ∈ W} =
      {y | ∃ h, evalAt U f y h ∈ W} := by
  ext y
  have hmem : g.left y.point ∈ g.left ''ᵁ U ↔ y.point ∈ U :=
    g.left.isOpenEmbedding.injective.mem_set_image
  refine ⟨fun ⟨h, hf⟩ ↦ ⟨hmem.mp h, ?_⟩, fun ⟨h, hf⟩ ↦ ⟨hmem.mpr h, ?_⟩⟩
  · have := g.left.residueFieldMap_evaluation_appIso_inv f y.point (hmem.mp h) h
    dsimp only [evalAt, map, ContinuousMap.coe_mk] at hf ⊢
    rwa [MulRingSeminorm.comp_apply, this] at hf
  · have := g.left.residueFieldMap_evaluation_appIso_inv f y.point h (hmem.mpr h)
    dsimp only [evalAt, map, ContinuousMap.coe_mk] at hf ⊢
    rwa [MulRingSeminorm.comp_apply, this]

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

/-- The structure map from `k` to the residue fields of `Spec A` is evaluation of `algebraMap`. -/
private theorem algebraMap_residueField_spec
    (𝔭 : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))).left) (c : k) :
    algebraMap k
        ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))).left.residueField 𝔭) c =
      (Spec (CommRingCat.of A)).Γevaluation 𝔭
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap k A c)) :=
  (algebraMap_residueField_apply 𝔭 c).trans <|
    (congrArg _ (TauCeti.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_Spec_apply k
      (CommRingCat.of A) c)).trans (Scheme.Spec.evaluation_algebraMap ⊤ 𝔭 trivial _)

/-- The point `a ↦ |a(𝔭)|` of `TauCeti.AffineAnalytification k A` attached to a point `(𝔭, |·|)` of
the analytification of the scheme `Spec A`. -/
private noncomputable def toAffine
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))) :
    AffineAnalytification k A :=
  ⟨y.seminorm.comp ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec (CommRingCat.of A)).Γevaluation y.point).hom, fun c ↦ by
    rw [MulRingSeminorm.comp_apply]
    exact (congrArg y.seminorm (algebraMap_residueField_spec y.point c)).symm.trans_le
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
    (congrArg (residueSeminorm z _ _) (algebraMap_residueField_spec _ c)).trans_le <|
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
    have := congrArg (ofAffine z).seminorm hz
    rw [map_mul, map_pow, ofAffine_seminorm_Γevaluation, ofAffine_seminorm_Γevaluation] at this
    have hzW' : z a / z h ^ n ∈ W := hzW
    convert hzW' using 1
    exact eq_div_of_mul_eq (pow_ne_zero n hz0) this
  · exact ((AffineAnalytification.continuous_eval a).continuousOn.div
      ((AffineAnalytification.continuous_eval h).pow n).continuousOn
      fun z hz ↦ pow_ne_zero n hz).isOpen_inter_preimage
      (isOpen_ne_fun (AffineAnalytification.continuous_eval h) continuous_const) hW
  · obtain ⟨_, hy⟩ := hf y.point hh
    have hy0 : toAffine y h ≠ 0 := by
      rw [toAffine_apply]
      exact (map_ne_zero y.seminorm).mpr (Scheme.Spec.Γevaluation_eq_zero_iff.not.mpr hh)
    have := congrArg y.seminorm hy
    rw [map_mul, map_pow, ← toAffine_apply, ← toAffine_apply] at this
    have hW' : toAffine y a / toAffine y h ^ n ∈ W := by
      convert hyW using 1
      exact (eq_div_of_mul_eq (pow_ne_zero n hy0) this).symm
    exact ⟨hy0, hW'⟩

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
      (congrArg y.seminorm (algebraMap_residueField_spec y.point c)).symm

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

end Chart

end SchemeAnalytification

end TauCeti
