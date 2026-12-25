/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytification
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.FractionField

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
  maps to the Berkovich spectrum `M(k)` and to `Spec A`. Points of `(Spec A / k)^an` are pairs of a
  prime `𝔭` and an absolute value on `κ(𝔭)`, those of `TauCeti.AffineAnalytification k A` are
  multiplicative seminorms on `A`; the bijection sends `(𝔭, |·|)` to `a ↦ |a(𝔭)|`, and back a
  seminorm to its kernel and the absolute value it induces on the residue field.
* `TauCeti.SchemeAnalytification.map`: a morphism of schemes over `Spec k` induces a continuous map
  of analytifications, functorially. For an open immersion it is an open embedding
  (`TauCeti.SchemeAnalytification.isOpenEmbedding_map`) onto the points over its image
  (`TauCeti.SchemeAnalytification.range_map`).
* `TauCeti.SchemeAnalytification.affineChart`: an open immersion `Spec A → X` over `k` gives an open
  embedding `(Spec A / k)^an → (X / k)^an`, so `(X / k)^an` is covered by the open affine charts
  `TauCeti.AffineAnalytification k A` attached to an affine open cover of `X`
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

/-- The ring homomorphism `k → κ(x)` from the base to the residue field of a point `x` of a scheme
`X` over `Spec k`: a constant `c`, as a global function on `X`, evaluated at `x`. -/
noncomputable def SchemeAnalytification.toResidueField (X : Over (Spec (CommRingCat.of k)))
    (x : X.left) : k →+* X.left.residueField x :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫ X.left.Γevaluation x).hom

/-- The Berkovich analytification `(X / k)^an` of a scheme `X` over `Spec k`, for a seminormed
commutative ring `k`: the pairs of a point `x` of `X` and a multiplicative seminorm on the
residue field `κ(x)` whose restriction to `k` is dominated by the norm of `k`. Its topology is
`TauCeti.SchemeAnalytification.instTopologicalSpace`. -/
structure SchemeAnalytification (X : Over (Spec (CommRingCat.of k))) where
  /-- The point of `X` under a point of the analytification. -/
  point : X.left
  /-- The multiplicative seminorm on the residue field at `point`. -/
  seminorm : MulRingSeminorm (X.left.residueField point)
  /-- On `k`, a point of the analytification is dominated by the norm. -/
  seminorm_toResidueField_le' :
    ∀ c : k, seminorm (SchemeAnalytification.toResidueField X point c) ≤ ‖c‖

namespace SchemeAnalytification

/-- `toResidueField X x c` is the value at `x` of the global function `c` on `X`. -/
theorem toResidueField_apply (X : Over (Spec (CommRingCat.of k))) (x : X.left) (c : k) :
    toResidueField X x c =
      X.left.Γevaluation x (X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) :=
  (rfl)

variable {X Y Z : Over (Spec (CommRingCat.of k))}

/-- On `k`, a point of the analytification is dominated by the norm. -/
theorem seminorm_toResidueField_le (y : SchemeAnalytification X) (c : k) :
    y.seminorm (toResidueField X y.point c) ≤ ‖c‖ :=
  y.seminorm_toResidueField_le' c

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
    Continuous fun y : SchemeAnalytification X ↦ evalAt ⊤ f y trivial := by
  refine continuous_def.mpr fun W hW ↦ ?_
  convert isOpen_setOf_evalAt_mem ⊤ f hW using 1
  ext y
  exact ⟨fun h ↦ ⟨trivial, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-! ### The structure map to the Berkovich spectrum of the base -/

/-- The structure map `(X / k)^an → M(k)`, restricting a point `(x, |·|)` to `k` along
`k → κ(x)`. -/
noncomputable def toSpectrum : C(SchemeAnalytification X, Spectrum k) where
  toFun y := ⟨y.seminorm.comp (toResidueField X y.point), fun c ↦ by
    simpa using y.seminorm_toResidueField_le c⟩
  continuous_toFun := Spectrum.continuous_iff.mpr fun c ↦ by
    simpa [toResidueField_apply] using
      continuous_evalAt_top (X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))

@[simp]
theorem toSpectrum_apply (y : SchemeAnalytification X) (c : k) :
    toSpectrum y c = y.seminorm (toResidueField X y.point c) := by
  simp [toSpectrum]

/-! ### Functoriality -/

/-- The residue field map of a morphism over `Spec k` is compatible with the maps from `k`. -/
@[simp]
theorem residueFieldMap_toResidueField (g : X ⟶ Y) (x : X.left) (c : k) :
    g.left.residueFieldMap x (toResidueField Y (g.left x) c) = toResidueField X x c := by
  rw [toResidueField_apply, toResidueField_apply, Scheme.Γevaluation_naturality_apply,
    ← Over.w g, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The continuous map `(X / k)^an → (Y / k)^an` induced by a morphism `g : X ⟶ Y` of schemes over
`Spec k`: a point `(x, |·|)` goes to `(g x, |·| ∘ g^♯)`, where `g^♯ : κ(g x) → κ(x)` is the map of
residue fields. -/
-- The body is exposed: the seminorm of `map g y` lives on the residue field at `(map g y).point`,
-- which consumers must identify definitionally with the residue field at `g.left y.point`.
@[expose] noncomputable def map (g : X ⟶ Y) :
    C(SchemeAnalytification X, SchemeAnalytification Y) where
  toFun y :=
    ⟨g.left y.point, y.seminorm.comp (ConcreteCategory.hom (g.left.residueFieldMap y.point)),
      fun c ↦ by simpa using y.seminorm_toResidueField_le c⟩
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
    exact congrArg y.seminorm (residueFieldMap_toResidueField g y.point c)

/-! ### Open immersions -/

section OpenImmersion

variable (g : X ⟶ Y) [IsOpenImmersion g.left]

/-- The image of the map induced by an open immersion consists of the points over its image. -/
theorem range_map : range (map g) = {y | y.point ∈ range g.left} := by
  refine Subset.antisymm (range_subset_iff.mpr fun y ↦ ⟨y.point, rfl⟩) ?_
  rintro ⟨_, p, hp⟩ ⟨x, rfl⟩
  let e := asIso (g.left.residueFieldMap x)
  refine ⟨⟨x, p.comp (ConcreteCategory.hom e.inv), fun c ↦ ?_⟩, mk_eq_mk_iff.mpr ?_⟩
  · rw [MulRingSeminorm.comp_apply, ← residueFieldMap_toResidueField g x c,
      show g.left.residueFieldMap x = e.hom from rfl, Iso.hom_inv_id_apply]
    exact hp c
  · ext a
    rw [MulRingSeminorm.comp_apply, MulRingSeminorm.comp_apply]
    exact congrArg p (e.hom_inv_id_apply a)

/-- The map induced by an open immersion of schemes over `Spec k` is injective. -/
theorem injective_map : Function.Injective (map g) := by
  rintro ⟨x, p, hp⟩ ⟨x', p', hp'⟩ h
  obtain rfl : x = x' := g.left.isOpenEmbedding.injective (congrArg point h)
  refine mk_eq_mk_iff.mpr (MulRingSeminorm.ext fun a ↦ ?_)
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (g.left.residueFieldMap x)).2 a
  simp only [map, ContinuousMap.coe_mk, mk.injEq, heq_eq_eq, true_and] at h
  simpa only [MulRingSeminorm.comp_apply] using DFunLike.congr_fun h b

/-- The section over `g ''ᵁ U` corresponding to a section `f` over `U` along an open immersion `g`
has the same values as `f`, through the maps of residue fields. -/
private theorem residueFieldMap_evaluation_appIso_inv {U : X.left.Opens} (f : Γ(X.left, U))
    (x : X.left) (hx : x ∈ U) (hgx : g.left x ∈ g.left ''ᵁ U) :
    g.left.residueFieldMap x (Y.left.evaluation _ _ hgx ((g.left.appIso U).inv f)) =
      X.left.evaluation U x hx f := by
  rw [Scheme.evaluation_naturality_apply, Scheme.Hom.appIso_inv_app_apply]
  exact Scheme.evaluation_res_apply _ _ x hgx f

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
  · have := residueFieldMap_evaluation_appIso_inv g f y.point (hmem.mp h) h
    dsimp only [evalAt, map, ContinuousMap.coe_mk] at hf ⊢
    rwa [MulRingSeminorm.comp_apply, this] at hf
  · have := residueFieldMap_evaluation_appIso_inv g f y.point h (hmem.mpr h)
    dsimp only [evalAt, map, ContinuousMap.coe_mk] at hf ⊢
    rwa [MulRingSeminorm.comp_apply, this]

/-- The map induced by an open immersion of schemes over `Spec k` is an open embedding. -/
theorem isOpenEmbedding_map : IsOpenEmbedding (map g) := by
  refine ⟨⟨⟨le_antisymm (continuous_iff_le_induced.mp (map g).continuous) ?_⟩,
    injective_map g⟩, ?_⟩
  · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro _ ⟨U, f, W, hW, rfl⟩
    exact isOpen_induced_iff.mpr ⟨_, isOpen_setOf_evalAt_mem _ _ hW,
      preimage_map_setOf_evalAt_mem g U f W⟩
  · rw [range_map]
    exact isOpen_setOf_point_mem g.left.opensRange

end OpenImmersion

/-! ### The analytification of an affine scheme -/

section SpecLocal

/-! The evaluation of the coordinate ring of an affine scheme at its points, and the description of
its sections as local fractions. These are stated for `R : CommRingCat`, the form in which
Mathlib's `Spec` exposes the localizations of its sections. -/

variable {R : CommRingCat.{u}}

/-- The evaluation `a ↦ a(𝔭)` of `R` at a point `𝔭` of `Spec R`. -/
private noncomputable def specEval (𝔭 : Spec R) : R →+* (Spec R).residueField 𝔭 :=
  ((Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation 𝔭).hom

private theorem specEval_apply (𝔭 : Spec R) (a : R) :
    specEval 𝔭 a = (Spec R).evaluation ⊤ 𝔭 trivial ((Scheme.ΓSpecIso R).inv a) :=
  rfl

/-- An element of `R` vanishes at `𝔭` exactly when it lies in `𝔭`. -/
private theorem specEval_eq_zero_iff {𝔭 : Spec R} {a : R} :
    specEval 𝔭 a = 0 ↔ a ∈ 𝔭.asIdeal := by
  rw [specEval_apply,
    Scheme.evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) (x := 𝔭) (hx := trivial),
    basicOpen_eq_of_affine]
  exact (PrimeSpectrum.mem_basicOpen a 𝔭).not.trans not_not

/-- The value at `𝔮` of the image in the sections over an open `U` of an element of `R`. -/
private theorem evaluation_algebraMap (U : (Spec R).Opens) (𝔮 : Spec R) (h𝔮 : 𝔮 ∈ U) (a : R) :
    (Spec R).evaluation U 𝔮 h𝔮 (algebraMap R Γ(Spec R, U) a) = specEval 𝔮 a := by
  rw [IsAffineOpen.algebraMap_Spec_obj, CommRingCat.comp_apply, Scheme.evaluation_res_apply]
  rfl

/-- **Sections of `Spec R` are locally fractions.** Near a point `𝔭` of an open `V`, a section `f`
over `V` is a fraction `a / h ^ n` of elements of `R`: there is `h ∉ 𝔭` such that every point `𝔮`
of `D(h)` lies in `V` and satisfies `f(𝔮) h(𝔮) ^ n = a(𝔮)`. -/
private theorem exists_evaluation_mul_pow_eq {V : (Spec R).Opens} (f : Γ(Spec R, V)) {𝔭 : Spec R}
    (h𝔭 : 𝔭 ∈ V) :
    ∃ (h a : R) (n : ℕ), h ∉ 𝔭.asIdeal ∧ ∀ 𝔮 : Spec R, h ∉ 𝔮.asIdeal →
      ∃ h𝔮 : 𝔮 ∈ V, (Spec R).evaluation V 𝔮 h𝔮 f * specEval 𝔮 h ^ n = specEval 𝔮 a := by
  obtain ⟨_, ⟨h, rfl⟩, h𝔭h, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h𝔭 V.isOpen
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen h
  have hDV : D ≤ V := hle
  obtain ⟨n, a, hg⟩ := IsLocalization.Away.surj h ((Spec R).presheaf.map (homOfLE hDV).op f)
  refine ⟨h, a, n, h𝔭h, fun 𝔮 h𝔮h ↦ ?_⟩
  have h𝔮D : 𝔮 ∈ D := (PrimeSpectrum.mem_basicOpen h 𝔮).mpr h𝔮h
  refine ⟨hDV h𝔮D, ?_⟩
  have := congrArg ((Spec R).evaluation D 𝔮 h𝔮D) hg
  rwa [map_mul, map_pow, Scheme.evaluation_res_apply, evaluation_algebraMap,
    evaluation_algebraMap] at this

/-- The residue field of `Spec R` at `𝔭` consists of the quotients `a(𝔭) / b(𝔭)`. -/
private theorem exists_specEval_eq_div (𝔭 : Spec R) (z : (Spec R).residueField 𝔭) :
    ∃ a b, z = specEval 𝔭 a / specEval 𝔭 b := by
  have hz : z ∈ Subfield.closure (Set.range (specEval 𝔭)) :=
    (Scheme.Spec.closure_range_Γevaluation_eq_top R 𝔭).symm ▸ Subfield.mem_top z
  obtain ⟨_, ha, _, hb, rfl⟩ := Subfield.mem_closure_iff.mp hz
  rw [← RingHom.coe_range, Subring.closure_eq] at ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a, b, rfl⟩

end SpecLocal

section Spec

variable {A : Type u} [CommRing A] [Algebra k A]

/-- The structure map from `k` to the residue fields of `Spec A` is evaluation of `algebraMap`. -/
private theorem toResidueField_spec
    (𝔭 : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))).left) (c : k) :
    toResidueField (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) 𝔭 c =
      specEval (R := CommRingCat.of A) 𝔭 (algebraMap k A c) := by
  have := congrArg (fun g ↦ g c)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A)))
  rw [toResidueField_apply, specEval_apply]
  exact congrArg _ this.symm

/-- The point `a ↦ |a(𝔭)|` of `(Spec A / k)^an` attached to a point `(𝔭, |·|)`. -/
private noncomputable def toAffine
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))))) :
    AffineAnalytification k A :=
  ⟨y.seminorm.comp (specEval y.point), fun c ↦ by
    rw [MulRingSeminorm.comp_apply]
    exact (congrArg y.seminorm (toResidueField_spec y.point c)).symm.trans_le
      (y.seminorm_toResidueField_le c)⟩

private theorem toAffine_apply
    (y : SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))))
    (a : A) : toAffine y a = y.seminorm (specEval y.point a) :=
  MulRingSeminorm.comp_apply _ _ _

/-- The kernel of a point of `(Spec A / k)^an`, as a point of the scheme `Spec A`. -/
private noncomputable def kerPoint (z : AffineAnalytification k A) : Spec (CommRingCat.of A) :=
  AffineAnalytification.toPrimeSpectrum z

private theorem specEval_kerPoint_eq_zero_iff (z : AffineAnalytification k A) (a : A) :
    specEval (kerPoint z) a = 0 ↔ z a = 0 :=
  specEval_eq_zero_iff.trans (AffineAnalytification.mem_toPrimeSpectrum_asIdeal z a)

/-- The point of `(Spec A / k)^an` attached to a multiplicative seminorm `z` on `A`: the prime
`𝔭 = ker z` with the absolute value induced by `z` on the residue field at `𝔭`. -/
private noncomputable def ofAffine (z : AffineAnalytification k A) :
    SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) where
  point := kerPoint z
  seminorm := z.toMulRingSeminorm.extendToField (specEval (kerPoint z))
    (fun a ↦ (specEval_kerPoint_eq_zero_iff z a).symm) (exists_specEval_eq_div _)
  seminorm_toResidueField_le' c := by
    refine (congrArg _ (toResidueField_spec (kerPoint z) c)).trans_le ?_
    rw [MulRingSeminorm.extendToField_apply]
    exact z.apply_algebraMap_le c

private theorem ofAffine_seminorm_specEval (z : AffineAnalytification k A) (a : A) :
    (ofAffine z).seminorm (specEval (ofAffine z).point a) = z a :=
  z.toMulRingSeminorm.extendToField_apply (specEval (kerPoint z)) _ _ a

private theorem toAffine_ofAffine (z : AffineAnalytification k A) : toAffine (ofAffine z) = z :=
  AffineAnalytification.ext fun a ↦ by rw [toAffine_apply, ofAffine_seminorm_specEval]

private theorem injective_toAffine : Function.Injective (toAffine (k := k) (A := A)) := by
  rintro ⟨x, p, hp⟩ ⟨x', p', hp'⟩ h
  have hfun (a : A) : p (specEval x a) = p' (specEval x' a) := by
    simpa only [toAffine_apply] using congrArg (fun z : AffineAnalytification k A ↦ z a) h
  obtain rfl : x = x' := PrimeSpectrum.ext <| Ideal.ext fun a ↦ by
    rw [← specEval_eq_zero_iff, ← specEval_eq_zero_iff, ← map_eq_zero p, ← map_eq_zero p', hfun]
  exact mk_eq_mk_iff.mpr (MulRingSeminorm.ext_of_forall_eq_div (exists_specEval_eq_div x) hfun)

private theorem continuous_toAffine : Continuous (toAffine (k := k) (A := A)) :=
  AffineAnalytification.continuous_iff.mpr fun a ↦
    (continuous_evalAt_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)).congr fun y ↦
      (toAffine_apply y a).symm

/-- The image under `toAffine` of a generating open set of `(Spec A / k)^an` is open: near each of
its points the section is a fraction `a / h ^ n`, and the condition `|a| / |h| ^ n ∈ W` with
`|h| ≠ 0` is open for pointwise convergence. -/
private theorem isOpen_image_toAffine (V : (Spec (CommRingCat.of A)).Opens)
    (f : Γ(Spec (CommRingCat.of A), V)) {W : Set ℝ} (hW : IsOpen W) :
    IsOpen (toAffine (k := k) '' {y | ∃ h, evalAt V f y h ∈ W}) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨y, ⟨hyV, hyW⟩, rfl⟩
  obtain ⟨h, a, n, hh, hf⟩ := exists_evaluation_mul_pow_eq f hyV
  refine ⟨{z | z h ≠ 0} ∩ (fun z : AffineAnalytification k A ↦ z a / z h ^ n) ⁻¹' W, ?_, ?_, ?_⟩
  · rintro z ⟨hz0, hzW⟩
    obtain ⟨hzV, hz⟩ := hf (ofAffine z).point
      (fun hmem ↦ hz0 ((AffineAnalytification.mem_toPrimeSpectrum_asIdeal z h).mp hmem))
    refine ⟨ofAffine z, ⟨hzV, ?_⟩, toAffine_ofAffine z⟩
    have := congrArg (ofAffine z).seminorm hz
    rw [map_mul, map_pow, ofAffine_seminorm_specEval, ofAffine_seminorm_specEval] at this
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
      exact (map_ne_zero y.seminorm).mpr (specEval_eq_zero_iff.not.mpr hh)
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
    ⟨_, isOpen_image_toAffine V f hW, preimage_image_eq _ injective_toAffine⟩

variable (A) in
/-- **The analytification of an affine scheme.** For a `k`-algebra `A`, the analytification of the
scheme `Spec A` over `Spec k` is homeomorphic to `TauCeti.AffineAnalytification k A`, the space of
multiplicative seminorms on `A` bounded on `k` with the topology of pointwise convergence. A point
`(𝔭, |·|)` goes to the seminorm `a ↦ |a(𝔭)|` (`TauCeti.SchemeAnalytification.specHomeomorph_apply`);
conversely a seminorm goes to its kernel together with the absolute value it induces on the residue
field there (`TauCeti.SchemeAnalytification.point_specHomeomorph_symm`). -/
noncomputable def specHomeomorph :
    SchemeAnalytification (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ≃ₜ
      AffineAnalytification k A :=
  Equiv.toHomeomorphOfIsInducing
    { toFun := toAffine
      invFun := ofAffine
      left_inv := fun y ↦ injective_toAffine (toAffine_ofAffine (toAffine y))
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
    exact (toAffine_apply y _).trans (congrArg y.seminorm (toResidueField_spec y.point c)).symm

end Spec

/-! ### Affine charts -/

section Chart

variable {A : Type u} [CommRing A] [Algebra k A] (ι : Spec (CommRingCat.of A) ⟶ X.left)
  (hι : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The affine chart `(Spec A / k)^an → (X / k)^an` attached to a morphism `ι : Spec A ⟶ X` over
`Spec k`, with `(Spec A / k)^an` realized as `TauCeti.AffineAnalytification k A`. For an open
immersion `ι` it is an open embedding onto the points over the image of `ι`
(`TauCeti.SchemeAnalytification.isOpenEmbedding_affineChart`,
`TauCeti.SchemeAnalytification.range_affineChart`). -/
noncomputable def affineChart : C(AffineAnalytification k A, SchemeAnalytification X) :=
  (map (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι)).comp
    (specHomeomorph A).symm.toContinuousMap

@[simp]
theorem point_affineChart (z : AffineAnalytification k A) :
    (affineChart ι hι z).point = ι (AffineAnalytification.toPrimeSpectrum z) :=
  (rfl)

@[simp]
theorem toSpectrum_affineChart (z : AffineAnalytification k A) :
    toSpectrum (affineChart ι hι z) = AffineAnalytification.toSpectrum z := by
  rw [affineChart, ContinuousMap.comp_apply, toSpectrum_map, ← toSpectrum_specHomeomorph,
    Homeomorph.coe_toContinuousMap, Homeomorph.apply_symm_apply]

variable [IsOpenImmersion ι]

/-- The affine chart attached to an open immersion is an open embedding. -/
theorem isOpenEmbedding_affineChart : IsOpenEmbedding (affineChart ι hι) :=
  have : IsOpenImmersion
      (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι).left := ‹_›
  (isOpenEmbedding_map _).comp (specHomeomorph A).symm.isOpenEmbedding

/-- The image of the affine chart attached to an open immersion `ι` consists of the points over the
image of `ι`. -/
theorem range_affineChart : range (affineChart ι hι) = {y | y.point ∈ range ι} := by
  have : IsOpenImmersion
      (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ι hι).left := ‹_›
  rw [affineChart, ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, range_comp,
    Homeomorph.range_coe, image_univ, range_map]
  rfl

end Chart

end SchemeAnalytification

end TauCeti
