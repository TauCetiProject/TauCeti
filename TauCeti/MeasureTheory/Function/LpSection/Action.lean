/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.StrongContinuity
public import TauCeti.RepresentationTheory.Compact.GFiniteDensity
public import TauCeti.RepresentationTheory.Continuous.LpKoopman

/-!
# The `Lᵖ`-section representation of a group acting on a vector bundle

Let a group `G` act on a space `M`, and on a vector bundle `E → M` by linear isometries of the
fibres covering this action: an element `g` maps the fibre over `x` isometrically onto the fibre
over `g • x`. Such an action (`TauCeti.IsometricBundleAction`) is recorded through the maps
`Φ g y : E (g⁻¹ • y) →ₗᵢ[𝕜] E y`, from the fibre over `g⁻¹ • y` to the fibre over `y`, so that `g`
moves a section `s` of `E` to the section `y ↦ Φ g y (s (g⁻¹ • y))`. The fibre maps are asked to be
continuous in charts (`TauCeti.IsContinuousBundleMap`), which makes moved sections measurable.

If the action of `G` on `M` preserves a measure `μ`, moving sections is a representation of `G` on
the space `Lᵖ(E, μ)` of `Lᵖ` sections, by linear isometries
(`TauCeti.IsometricBundleAction.lpSectionRep`):

`(π g f)(y) = Φ g y (f (g⁻¹ • y))` for almost every `y`
(`TauCeti.IsometricBundleAction.coeFn_lpSectionRep`).

For `p = 2`, with fibre inner products preserved by the action (an invariant Hermitian metric), it
is a unitary representation (`TauCeti.IsometricBundleAction.isUnitary_lpSectionRep`). When `G` is a
topological group acting continuously on a smooth bundle over a compact manifold, preserving a
finite measure, it is strongly continuous for `p < ∞`
(`TauCeti.IsometricBundleAction.continuous_lpSectionRep_apply`), by the strong continuity of
transport along continuous families of bundle maps
(`TauCeti.LpSection.continuous_compBundleMapₗᵢ_apply`). Then, for a compact group, the `G`-finite
sections, whose orbits span finite-dimensional subspaces, are dense in `L²(E, μ)`
(`TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_lpSectionRep`). This is the unitary action
of a compact group on the `L²` sections of an equivariant bundle used by Atiyah and Singer to define
equivariant indices.

On the trivial bundle `M × F`, a representation `σ` of `G` on `F` by linear isometric
equivalences gives the action `g • (x, v) = (g • x, σ g v)`
(`TauCeti.IsometricBundleAction.trivial`). For the trivial representation, the `Lᵖ`-section
representation is the `Lᵖ` pullback (Koopman) representation `f ↦ f ∘ (g⁻¹ • ·)`
(`TauCeti.IsometricBundleAction.trivialEquiv_lpSectionRep_trivial_one`).

## Main definitions

* `TauCeti.IsometricBundleAction`: an action of a group on a vector bundle by fibrewise linear
  isometries covering an action on the base, continuous in charts.
* `TauCeti.IsometricBundleAction.trivial`: the action on a trivial bundle through a representation
  on its fibre.
* `TauCeti.IsometricBundleAction.lpSectionRep`: the representation on `Lᵖ` sections.

## Main results

* `TauCeti.IsometricBundleAction.coeFn_lpSectionRep`: the action on representatives.
* `TauCeti.IsometricBundleAction.norm_lpSectionRep_apply`: each `π g` is an isometry, and
  `TauCeti.IsometricBundleAction.isUnitary_lpSectionRep`: for `p = 2` the representation is
  unitary.
* `TauCeti.IsometricBundleAction.mem_invariants_lpSectionRep_iff`: the invariant vectors are the
  classes of almost everywhere invariant sections.
* `TauCeti.IsometricBundleAction.continuous_lpSectionRep` and
  `TauCeti.IsometricBundleAction.continuous_lpSectionRep_apply`: joint and strong continuity.
* `TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_lpSectionRep`: density of the `G`-finite
  sections for a compact group.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §2
  and §6 (the action of a compact group on the sections of an equivariant bundle).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped ENNReal Manifold ContDiff

namespace TauCeti

variable {𝕜 M F : Type*} [RCLike 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [Group G] [MulAction G M]

variable (𝕜 F E G) in
/-- An action of a group `G` on a vector bundle `E → M` by linear isometries of the fibres,
covering an action of `G` on `M`. It is recorded through the maps
`toFun g y : E (g⁻¹ • y) →ₗᵢ[𝕜] E y` from the fibre over `g⁻¹ • y` to the fibre over `y`, so that
`g` moves a section `s` to `y ↦ toFun g y (s (g⁻¹ • y))`, and these maps are continuous in charts.
The identity and composition laws are stated for the moved sections, which avoids identifying the
fibres over the equal points `1⁻¹ • y` and `y`, or `(g * h)⁻¹ • y` and `h⁻¹ • g⁻¹ • y`. -/
@[ext]
structure IsometricBundleAction where
  /-- The action of `g` from the fibre over `g⁻¹ • y` to the fibre over `y`. -/
  toFun (g : G) (y : M) : E (g⁻¹ • y) →ₗᵢ[𝕜] E y
  map_one' (s : ∀ x, E x) (y : M) : toFun 1 y (s (1⁻¹ • y)) = s y
  map_mul' (g h : G) (s : ∀ x, E x) (y : M) :
    toFun (g * h) y (s ((g * h)⁻¹ • y)) = toFun g y (toFun h (g⁻¹ • y) (s (h⁻¹ • g⁻¹ • y)))
  isContinuousBundleMap' (g : G) :
    IsContinuousBundleMap 𝕜 F F (g⁻¹ • ·) fun y ↦ (toFun g y).toContinuousLinearMap

namespace IsometricBundleAction

instance : CoeFun (IsometricBundleAction 𝕜 F E G)
    fun _ ↦ ∀ (g : G) (y : M), E (g⁻¹ • y) →ₗᵢ[𝕜] E y :=
  ⟨toFun⟩

variable (Φ : IsometricBundleAction 𝕜 F E G)

/-- The identity moves every section to itself. -/
theorem map_one (s : ∀ x, E x) (y : M) : Φ 1 y (s (1⁻¹ • y)) = s y :=
  Φ.map_one' s y

/-- Moving a section by `g * h` is moving it by `h` and then by `g`. -/
theorem map_mul (g h : G) (s : ∀ x, E x) (y : M) :
    Φ (g * h) y (s ((g * h)⁻¹ • y)) = Φ g y (Φ h (g⁻¹ • y) (s (h⁻¹ • g⁻¹ • y))) :=
  Φ.map_mul' g h s y

/-- The fibre maps of every element are continuous in charts. -/
theorem isContinuousBundleMap (g : G) :
    IsContinuousBundleMap 𝕜 F F (g⁻¹ • ·) fun y ↦ (Φ g y).toContinuousLinearMap :=
  Φ.isContinuousBundleMap' g

section Trivial

variable (M) in
/-- **The action on a trivial bundle through a representation on the fibre.** A representation `σ`
of `G` on `F` by linear isometric equivalences and an action of `G` on `M` give the action
`g • (x, v) = (g • x, σ g v)` on the trivial bundle `M × F`. -/
def trivial (σ : G →* F ≃ₗᵢ[𝕜] F) : IsometricBundleAction 𝕜 F (Trivial M F) G where
  toFun g _ := (σ g).toLinearIsometry
  map_one' s y := by
    -- The fibres of the trivial bundle are all `F`, so `s` can be evaluated at equal points.
    have hs : (s ((1 : G)⁻¹ • y) : F) = s y := by rw [inv_one, one_smul]
    rw [hs, _root_.map_one, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_one, id_eq]
  map_mul' g h s y := by
    have hs : (s ((g * h)⁻¹ • y) : F) = s (h⁻¹ • g⁻¹ • y) := by rw [mul_inv_rev, mul_smul]
    simp only [hs, _root_.map_mul, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_mul, Function.comp_apply]
  isContinuousBundleMap' g := (isContinuousBundleMap_trivial_iff 𝕜 F F _).2 fun v ↦
    (continuous_const (y := σ g v)).congr fun _ ↦ by simp

@[simp]
theorem trivial_apply (σ : G →* F ≃ₗᵢ[𝕜] F) (g : G) (y : M) (v : F) :
    trivial M σ g y v = σ g v :=
  (rfl)

end Trivial

/-! ### The representation on `Lᵖ` sections -/

section LpSection

variable [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [ContinuousFiberNorm F E] {μ : Measure M} (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The `Lᵖ`-section representation.** A measure-preserving action of `G` on `(M, μ)`, lifted to
an isometric action `Φ` on the vector bundle `E`, acts on `Lᵖ(E, μ)` by moving sections:
`(π g f)(y) = Φ g y (f (g⁻¹ • y))`. Each `π g` is the transport of `Lᵖ` sections along the bundle
map `Φ g` covering `y ↦ g⁻¹ • y` (`TauCeti.LpSection.compBundleMapₗᵢ`). -/
def lpSectionRep : ContRepresentation 𝕜 G (LpSection 𝕜 F E p μ) :=
  .ofMonoidHom
    { toFun g := (LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g)
          (Φ.isContinuousBundleMap g)).toContinuousLinearMap
      map_one' := by
        refine ContinuousLinearMap.ext fun f ↦ LpSection.ext _ _ ?_
        filter_upwards [LpSection.coeFn_compBundleMapₗᵢ (hμ 1⁻¹) (Φ.isContinuousBundleMap 1) f]
          with y hy
        rw [LinearIsometry.coe_toContinuousLinearMap, hy, one_apply_eq_self]
        exact Φ.map_one f y
      map_mul' g h := by
        refine ContinuousLinearMap.ext fun f ↦ LpSection.ext _ _ ?_
        filter_upwards [
          LpSection.coeFn_compBundleMapₗᵢ (hμ (g * h)⁻¹) (Φ.isContinuousBundleMap (g * h)) f,
          LpSection.coeFn_compBundleMapₗᵢ (hμ g⁻¹) (Φ.isContinuousBundleMap g)
            (LpSection.compBundleMapₗᵢ p (hμ h⁻¹) (Φ h) (Φ.isContinuousBundleMap h) f),
          (hμ g⁻¹).quasiMeasurePreserving.ae
            (LpSection.coeFn_compBundleMapₗᵢ (hμ h⁻¹) (Φ.isContinuousBundleMap h) f)]
          with y h₁ h₂ h₃
        simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap]
        rw [h₁, h₂, h₃]
        exact Φ.map_mul g h f y }

variable {p}

/-- `π g` is the transport of `Lᵖ` sections along the bundle map `Φ g`. -/
theorem lpSectionRep_apply (g : G) (f : LpSection 𝕜 F E p μ) :
    Φ.lpSectionRep hμ p g f =
      LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g) (Φ.isContinuousBundleMap g) f :=
  (rfl)

/-- `(π g f)(y) = Φ g y (f (g⁻¹ • y))` for almost every `y`. -/
theorem coeFn_lpSectionRep (g : G) (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂μ, Φ.lpSectionRep hμ p g f y = Φ g y (f (g⁻¹ • y)) :=
  LpSection.coeFn_compBundleMapₗᵢ (hμ g⁻¹) (Φ.isContinuousBundleMap g) f

/-- Each `π g` is an isometry. -/
@[simp]
theorem norm_lpSectionRep_apply (g : G) (f : LpSection 𝕜 F E p μ) :
    ‖Φ.lpSectionRep hμ p g f‖ = ‖f‖ :=
  (LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g) (Φ.isContinuousBundleMap g)).norm_map f

/-- **The invariant sections.** A class `f ∈ Lᵖ(E, μ)` is fixed by every `π g` exactly when, for
every `g`, the moved section `y ↦ Φ g y (f (g⁻¹ • y))` agrees with `f` almost everywhere. -/
theorem mem_invariants_lpSectionRep_iff {f : LpSection 𝕜 F E p μ} :
    f ∈ (Φ.lpSectionRep hμ p).invariants ↔ ∀ g : G, ∀ᵐ y ∂μ, Φ g y (f (g⁻¹ • y)) = f y := by
  rw [ContRepresentation.mem_invariants]
  refine forall_congr' fun g ↦ ?_
  rw [LpSection.ext_iff]
  exact ⟨fun h ↦ (Φ.coeFn_lpSectionRep hμ g f).mp (h.mono fun y h₁ h₂ ↦ h₂ ▸ h₁),
    fun h ↦ (Φ.coeFn_lpSectionRep hμ g f).mp (h.mono fun y h₁ h₂ ↦ h₂.trans h₁)⟩

/-- **Unitarity.** For an action preserving the fibre inner products, an invariant Hermitian (or,
over `ℝ`, Riemannian) metric, the `L²`-section representation is unitary. -/
theorem isUnitary_lpSectionRep {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] (Φ : IsometricBundleAction 𝕜 F E G) :
    (Φ.lpSectionRep hμ 2).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 (Φ.norm_lpSectionRep_apply hμ)

/-- On a bundle of finite rank with an invariant Hermitian metric, the adjoint of `π g` on
`L²(E, μ)` is `π g⁻¹`. -/
@[simp]
theorem star_lpSectionRep {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
    (Φ : IsometricBundleAction 𝕜 F E G) (g : G) :
    star (Φ.lpSectionRep hμ 2 g) = Φ.lpSectionRep hμ 2 g⁻¹ :=
  (Φ.isUnitary_lpSectionRep hμ).star_eq_inv g

/-- **The trivial bundle with the trivial fibre representation.** For the trivial bundle `M × F`
with `G` acting on the base only, the `Lᵖ`-section representation is the `Lᵖ` pullback (Koopman)
representation `f ↦ f ∘ (g⁻¹ • ·)`, under the identification of `Lᵖ` sections of `M × F` with
`Lp F p μ`. -/
theorem trivialEquiv_lpSectionRep_trivial_one (g : G) (f : LpSection 𝕜 F (Trivial M F) p μ) :
    LpSection.trivialEquiv 𝕜 p μ ((trivial M (1 : G →* F ≃ₗᵢ[𝕜] F)).lpSectionRep hμ p g f) =
      lpKoopman 𝕜 F p μ hμ g (LpSection.trivialEquiv 𝕜 p μ f) := by
  refine Lp.ext ?_
  filter_upwards [LpSection.coeFn_trivialEquiv ((trivial M 1).lpSectionRep hμ p g f),
    (trivial M 1).coeFn_lpSectionRep hμ g f,
    coeFn_lpKoopman (𝕜 := 𝕜) (hμ := hμ) g (LpSection.trivialEquiv 𝕜 p μ f),
    (hμ g⁻¹).quasiMeasurePreserving.ae (LpSection.coeFn_trivialEquiv f)] with y h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, trivial_apply, MonoidHom.one_apply]
  exact h₄.symm

end LpSection

/-! ### Strong continuity -/

section Continuity

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [ChartedSpace HM M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [NormedSpace ℝ F] [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (E x)] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F E]
  {μ : Measure M} [IsFiniteMeasure μ] (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace G] (Φ : IsometricBundleAction 𝕜 F E G)

include I in
/-- **Joint continuity of the `Lᵖ`-section representation.** Let `G` act on a smooth bundle `E`
over a compact manifold, preserving a finite measure, and suppose the action is continuous on
continuous sections: moving a continuous section `s` gives a continuous family of vectors
`(g, y) ↦ Φ g y (s (g⁻¹ • y))`. Then for `p < ∞` the action `(f, g) ↦ π g f` on `Lᵖ(E, μ)` is
jointly continuous. -/
theorem continuous_lpSectionRep (hp : p ≠ ⊤)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    Continuous fun q : LpSection 𝕜 F E p μ × G ↦ Φ.lpSectionRep hμ p q.2 q.1 :=
  LpSection.continuous_compBundleMapₗᵢ I (fun g ↦ hμ g⁻¹) Φ.isContinuousBundleMap hp hcont

include I in
/-- **Strong continuity of the `Lᵖ`-section representation.** Under the hypotheses of
`TauCeti.IsometricBundleAction.continuous_lpSectionRep`, every orbit `g ↦ π g f` is continuous. -/
theorem continuous_lpSectionRep_apply (hp : p ≠ ⊤)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2))))
    (f : LpSection 𝕜 F E p μ) : Continuous fun g ↦ Φ.lpSectionRep hμ p g f :=
  (Φ.continuous_lpSectionRep I hμ hp hcont).comp (continuous_const.prodMk continuous_id)

include I in
/-- **Density of the `G`-finite sections.** For a compact group acting continuously on a smooth
bundle of finite rank over a compact manifold, preserving a finite measure and a Hermitian metric,
the sections whose orbits span finite-dimensional subspaces are dense in `L²(E, μ)`. -/
theorem dense_gFiniteSubmodule_lpSectionRep {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [∀ x, Module ℝ (E x)] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F E] [IsTopologicalGroup G]
    [CompactSpace G] (Φ : IsometricBundleAction 𝕜 F E G)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    Dense ((Φ.lpSectionRep hμ 2).toRepresentation.gFiniteSubmodule :
      Set (LpSection 𝕜 F E 2 μ)) :=
  ContRepresentation.dense_gFiniteSubmodule _
    (Φ.continuous_lpSectionRep_apply I hμ (by norm_num) hcont)

end Continuity

end IsometricBundleAction

end TauCeti
