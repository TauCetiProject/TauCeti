/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.StrongContinuity
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
public import TauCeti.RepresentationTheory.Compact.GFiniteDensity
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
public import TauCeti.Topology.VectorBundle.IsometricAction

/-!
# The `Lᵖ`-section representation of a group acting on a vector bundle

Let a group `G` act on a space `M`, and on a vector bundle `E → M` by linear isometries of the
fibres covering this action (`TauCeti.IsometricBundleAction`), so that `g` moves a section `s` of
`E` to the section `y ↦ Φ g y (s (g⁻¹ • y))`. The fibre maps are continuous in charts
(`TauCeti.IsContinuousBundleMap`), which makes moved sections measurable
(`TauCeti.IsometricBundleAction.aestronglyMeasurableBundleMap`).

If the action of `G` on `M` preserves a measure `μ`, moving sections is a representation of `G` on
the space `Lᵖ(E, μ)` of `Lᵖ` sections, by linear isometries
(`TauCeti.IsometricBundleAction.lpSectionRepresentation`):

`(π g f)(y) = Φ g y (f (g⁻¹ • y))` for almost every `y`
(`TauCeti.IsometricBundleAction.coeFn_lpSectionRepresentation`).

For `p = 2`, with fibre inner products preserved by the action (an invariant Hermitian metric), it
is a unitary representation
(`TauCeti.IsometricBundleAction.isUnitary_lpSectionRepresentation`). When `G` is a topological
group acting continuously on a smooth bundle over a compact manifold, preserving a finite measure,
it is strongly continuous for `p < ∞`
(`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_apply`), by the strong
continuity of transport along continuous families of bundle maps
(`TauCeti.LpSection.continuous_compBundleMapₗᵢ_apply`). Then, for a compact group, the `G`-finite
sections, whose orbits span finite-dimensional subspaces, are dense in `Lᵖ(E, μ)` for `p < ∞`
(`TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_lpSectionRepresentation`) whenever
`Lᵖ(E, μ)` is complete, as it is for finite-rank bundles with inner-product fibres
(`TauCeti.LpSection.instCompleteSpace`). For `p = 2` this is the
unitary action of a compact group on the `L²` sections of an equivariant bundle used by Atiyah and
Singer to define equivariant indices.

On the trivial bundle `M × F`, with the action `TauCeti.IsometricBundleAction.trivial` through
the trivial representation on the fibre, the `Lᵖ`-section representation is the `Lᵖ` pullback
(Koopman) representation `f ↦ f ∘ (g⁻¹ • ·)`
(`TauCeti.IsometricBundleAction.trivialEquiv_lpSectionRepresentation_trivial_one`).

An operator `P : Γ(E) → Γ(E')` on smooth sections commutes with the actions when it sends moved
sections to moved sections. Since the actions preserve the `L²` pairing of smooth sections, a
formal adjoint `P'` of such a `P`, for an invariant measure positive on open sets and invariant
Hermitian metrics, commutes with the actions as well
(`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`). So does an operator `N = P B` on smooth
sections, for `B` an equivariant partially defined operator on `L²(E, μ)`
(`TauCeti.IsometricBundleAction.apply_eq_of_exists_mem_graph`).

## Main definitions

* `TauCeti.IsometricBundleAction.lpSectionRepresentation`: the representation on `Lᵖ` sections.

## Main results

* `TauCeti.IsometricBundleAction.coeFn_lpSectionRepresentation`: the action on representatives.
* `TauCeti.IsometricBundleAction.lpSectionRepresentation_apply_toLp`: the action on the classes of
  smooth sections whose moved sections are smooth, and
  `TauCeti.IsometricBundleAction.toLp_eq_lpSectionRepresentation_toLp_iff`: which smooth sections
  have the moved class.
* `TauCeti.IsometricBundleAction.norm_lpSectionRepresentation_apply`: each `π g` is an isometry,
  and `TauCeti.IsometricBundleAction.isUnitary_lpSectionRepresentation`: for `p = 2` the
  representation is unitary.
* `TauCeti.IsometricBundleAction.mem_invariants_lpSectionRepresentation_iff`: the invariant vectors
  are the classes of almost everywhere invariant sections.
* `TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation` and
  `TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_apply`: joint and strong
  continuity.
* `TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_lpSectionRepresentation`: density of the
  `G`-finite sections for a compact group.
* `TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`: the formal adjoint of an equivariant
  operator on smooth sections is equivariant.
* `TauCeti.IsometricBundleAction.id_add_comp_apply_eq_of_forall_integral_inner_eq`: if `P` is
  equivariant, so is `1 + P' P`.
* `TauCeti.IsometricBundleAction.apply_eq_of_exists_mem_graph`: an operator `P B` on smooth
  sections, with `P` and `B` equivariant, is equivariant.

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

namespace IsometricBundleAction

variable (Φ : IsometricBundleAction 𝕜 F E G)

/-! ### The representation on `Lᵖ` sections -/

section LpSection

variable [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [ContinuousFiberNorm F E] {μ : Measure M} (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [ContinuousFiberNorm F E] in
include hμ in
/-- The bundle map `Φ g` of an isometric action, covering `y ↦ g⁻¹ • y`, is a.e.-strongly measurable
when the action on the base is measure preserving. -/
theorem aestronglyMeasurableBundleMap (g : G) :
    AEStronglyMeasurableBundleMap 𝕜 F F (g⁻¹ • ·) μ fun y ↦ (Φ g y).toContinuousLinearMap :=
  (Φ.isContinuousBundleMap g).aestronglyMeasurableBundleMap (hμ g⁻¹).aemeasurable

/-- **The `Lᵖ`-section representation.** A measure-preserving action of `G` on `(M, μ)`, lifted to
an isometric action `Φ` on the vector bundle `E`, acts on `Lᵖ(E, μ)` by moving sections:
`(π g f)(y) = Φ g y (f (g⁻¹ • y))`. Each `π g` is the transport of `Lᵖ` sections along the bundle
map `Φ g` covering `y ↦ g⁻¹ • y` (`TauCeti.LpSection.compBundleMapₗᵢ`). -/
def lpSectionRepresentation : ContRepresentation 𝕜 G (LpSection 𝕜 F E p μ) :=
  .ofMonoidHom
    { toFun g := (LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g)
          (Φ.aestronglyMeasurableBundleMap hμ g)).toContinuousLinearMap
      map_one' := by
        refine ContinuousLinearMap.ext fun f ↦ LpSection.ext _ _ ?_
        filter_upwards [LpSection.coeFn_compBundleMapₗᵢ (hμ 1⁻¹)
          (Φ.aestronglyMeasurableBundleMap hμ 1) f] with y hy
        rw [LinearIsometry.coe_toContinuousLinearMap, hy, one_apply_eq_self]
        exact Φ.map_one f y
      map_mul' g h := by
        refine ContinuousLinearMap.ext fun f ↦ LpSection.ext _ _ ?_
        filter_upwards [
          LpSection.coeFn_compBundleMapₗᵢ (hμ (g * h)⁻¹)
            (Φ.aestronglyMeasurableBundleMap hμ (g * h)) f,
          LpSection.coeFn_compBundleMapₗᵢ (hμ g⁻¹) (Φ.aestronglyMeasurableBundleMap hμ g)
            (LpSection.compBundleMapₗᵢ p (hμ h⁻¹) (Φ h) (Φ.aestronglyMeasurableBundleMap hμ h) f),
          (hμ g⁻¹).quasiMeasurePreserving.ae
            (LpSection.coeFn_compBundleMapₗᵢ (hμ h⁻¹) (Φ.aestronglyMeasurableBundleMap hμ h) f)]
          with y h₁ h₂ h₃
        simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap]
        rw [h₁, h₂, h₃]
        exact Φ.map_mul g h f y }

variable {p}

/-- `π g` is the transport of `Lᵖ` sections along the bundle map `Φ g`. -/
theorem lpSectionRepresentation_apply (g : G) (f : LpSection 𝕜 F E p μ) :
    Φ.lpSectionRepresentation hμ p g f =
      LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g) (Φ.aestronglyMeasurableBundleMap hμ g) f :=
  (rfl)

/-- `(π g f)(y) = Φ g y (f (g⁻¹ • y))` for almost every `y`. -/
theorem coeFn_lpSectionRepresentation (g : G) (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂μ, Φ.lpSectionRepresentation hμ p g f y = Φ g y (f (g⁻¹ • y)) :=
  LpSection.coeFn_compBundleMapₗᵢ (hμ g⁻¹) (Φ.aestronglyMeasurableBundleMap hμ g) f

/-- Each `π g` is an isometry. -/
@[simp]
theorem norm_lpSectionRepresentation_apply (g : G) (f : LpSection 𝕜 F E p μ) :
    ‖Φ.lpSectionRepresentation hμ p g f‖ = ‖f‖ :=
  (LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g) (Φ.aestronglyMeasurableBundleMap hμ g)).norm_map f

/-- **The invariant sections.** A class `f ∈ Lᵖ(E, μ)` is fixed by every `π g` exactly when, for
every `g`, the moved section `y ↦ Φ g y (f (g⁻¹ • y))` agrees with `f` almost everywhere. -/
theorem mem_invariants_lpSectionRepresentation_iff {f : LpSection 𝕜 F E p μ} :
    f ∈ (Φ.lpSectionRepresentation hμ p).invariants ↔
      ∀ g : G, ∀ᵐ y ∂μ, Φ g y (f (g⁻¹ • y)) = f y := by
  rw [ContRepresentation.mem_invariants]
  refine forall_congr' fun g ↦ ?_
  rw [LpSection.ext_iff]
  exact ⟨fun h ↦ (Φ.coeFn_lpSectionRepresentation hμ g f).mp (h.mono fun y h₁ h₂ ↦ h₂ ▸ h₁),
    fun h ↦ (Φ.coeFn_lpSectionRepresentation hμ g f).mp (h.mono fun y h₁ h₂ ↦ h₂.trans h₁)⟩

/-- **Unitarity.** For an action preserving the fibre inner products, an invariant Hermitian (or,
over `ℝ`, Riemannian) metric, the `L²`-section representation is unitary. -/
theorem isUnitary_lpSectionRepresentation {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] (Φ : IsometricBundleAction 𝕜 F E G) :
    (Φ.lpSectionRepresentation hμ 2).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 (Φ.norm_lpSectionRepresentation_apply hμ)

/-- On a bundle of finite rank with an invariant Hermitian metric, the adjoint of `π g` on
`L²(E, μ)` is `π g⁻¹`. -/
@[simp]
theorem star_lpSectionRepresentation {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
    (Φ : IsometricBundleAction 𝕜 F E G) (g : G) :
    star (Φ.lpSectionRepresentation hμ 2 g) = Φ.lpSectionRepresentation hμ 2 g⁻¹ :=
  (Φ.isUnitary_lpSectionRepresentation hμ).star_eq_inv g

/-- **The trivial bundle with the trivial fibre representation.** For the trivial bundle `M × F`
with `G` acting on the base only, the `Lᵖ`-section representation is the `Lᵖ` pullback (Koopman)
representation `f ↦ f ∘ (g⁻¹ • ·)`, under the identification of `Lᵖ` sections of `M × F` with
`Lp F p μ`. -/
theorem trivialEquiv_lpSectionRepresentation_trivial_one (g : G)
    (f : LpSection 𝕜 F (Trivial M F) p μ) :
    LpSection.trivialEquiv 𝕜 p μ
        ((trivial M (1 : G →* F ≃ₗᵢ[𝕜] F)).lpSectionRepresentation hμ p g f) =
      lpKoopman 𝕜 F p μ hμ g (LpSection.trivialEquiv 𝕜 p μ f) := by
  refine Lp.ext ?_
  filter_upwards [LpSection.coeFn_trivialEquiv ((trivial M 1).lpSectionRepresentation hμ p g f),
    (trivial M 1).coeFn_lpSectionRepresentation hμ g f,
    coeFn_lpKoopman (𝕜 := 𝕜) (hμ := hμ) g (LpSection.trivialEquiv 𝕜 p μ f),
    (hμ g⁻¹).quasiMeasurePreserving.ae (LpSection.coeFn_trivialEquiv f)] with y h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, trivial_apply, one_apply, LinearIsometryEquiv.coe_one, id_eq]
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

/-- **Joint continuity of the `Lᵖ`-section representation.** Let `G` act on a smooth bundle `E`
over a compact manifold, preserving a finite measure, and suppose the action is continuous on
smooth sections: moving a smooth section `u` gives a continuous family of vectors
`(g, y) ↦ Φ g y (u (g⁻¹ • y))`. Then for `p < ∞` the action `(f, g) ↦ π g f` on `Lᵖ(E, μ)` is
jointly continuous. -/
theorem continuous_lpSectionRepresentation (hp : p ≠ ⊤)
    (hcont : ∀ u : Cₛ^∞⟮I; F, E⟯,
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (u (q.1⁻¹ • q.2)))) :
    Continuous fun q : LpSection 𝕜 F E p μ × G ↦ Φ.lpSectionRepresentation hμ p q.2 q.1 :=
  LpSection.continuous_compBundleMapₗᵢ I (fun g ↦ hμ g⁻¹)
    (Φ.aestronglyMeasurableBundleMap hμ) hp hcont

/-- **Strong continuity of the `Lᵖ`-section representation.** Under the hypotheses of
`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation`, every orbit `g ↦ π g f` is
continuous. -/
theorem continuous_lpSectionRepresentation_apply (hp : p ≠ ⊤)
    (hcont : ∀ u : Cₛ^∞⟮I; F, E⟯,
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (u (q.1⁻¹ • q.2))))
    (f : LpSection 𝕜 F E p μ) : Continuous fun g ↦ Φ.lpSectionRepresentation hμ p g f :=
  LpSection.continuous_compBundleMapₗᵢ_apply I (fun g ↦ hμ g⁻¹)
    (Φ.aestronglyMeasurableBundleMap hμ) hp hcont f

/-- **Density of the `G`-finite sections.** For a compact group acting continuously on a smooth
bundle of finite rank over a compact manifold, preserving a finite measure, the sections whose
orbits span finite-dimensional subspaces are dense in `Lᵖ(E, μ)` for `p < ∞`. Completeness of
`Lᵖ(E, μ)` is assumed; the instance `TauCeti.LpSection.instCompleteSpace` supplies it for
finite-rank bundles whose fibres carry inner products, in particular for `L²` with a Hermitian
metric, but not for fibres that are merely normed as here. -/
theorem dense_gFiniteSubmodule_lpSectionRepresentation [IsTopologicalGroup G] [CompactSpace G]
    [CompleteSpace (LpSection 𝕜 F E p μ)] (hp : p ≠ ⊤)
    (hcont : ∀ u : Cₛ^∞⟮I; F, E⟯,
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (u (q.1⁻¹ • q.2)))) :
    Dense ((Φ.lpSectionRepresentation hμ p).toRepresentation.gFiniteSubmodule :
      Set (LpSection 𝕜 F E p μ)) :=
  ContRepresentation.dense_gFiniteSubmodule _
    (Φ.continuous_lpSectionRepresentation_apply I hμ hp hcont)

end Continuity

end IsometricBundleAction

end TauCeti

/-! ### Smooth sections -/

namespace TauCeti.IsometricBundleAction

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} {M F : Type*} [TopologicalSpace M] [ChartedSpace HB M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [VectorBundle ℂ F E] [ContinuousFiberNorm F E] {G : Type*} [Group G]
  [MulAction G M] (Φ : IsometricBundleAction ℂ F E G) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Moving smooth sections.** If moving a smooth section `u` by `g` gives a smooth section `v`,
`v y = Φ g y (u (g⁻¹ • y))`, then the `Lᵖ`-section representation moves the class of `u` in `Lᵖ` to
the class of `v`. -/
theorem lpSectionRepresentation_apply_toLp {g : G} {u v : Cₛ^∞⟮I; F, E⟯}
    (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) :
    Φ.lpSectionRepresentation hμ p g (ContMDiffSection.toLp p μ u) =
      ContMDiffSection.toLp p μ v := by
  refine LpSection.ext _ _ ?_
  filter_upwards [ContMDiffSection.coeFn_toLp p μ v,
    Φ.coeFn_lpSectionRepresentation hμ g (ContMDiffSection.toLp p μ u),
    (hμ g⁻¹).quasiMeasurePreserving.ae (ContMDiffSection.coeFn_toLp p μ u)] with y h₁ h₂ h₃
  rw [h₁, h₂, h₃, huv]

/-- **Recognising moved smooth sections in `Lᵖ`.** For a measure positive on nonempty open sets, if
moving a smooth section `u` by `g` gives a smooth section, then the class in `Lᵖ` of a smooth
section `v` is the class of `u` moved by `g` exactly when `v y = Φ g y (u (g⁻¹ • y))` for all
`y`. -/
theorem toLp_eq_lpSectionRepresentation_toLp_iff [μ.IsOpenPosMeasure] {g : G}
    {u v : Cₛ^∞⟮I; F, E⟯} (hu : ∃ w : Cₛ^∞⟮I; F, E⟯, ∀ y, w y = Φ g y (u (g⁻¹ • y))) :
    ContMDiffSection.toLp p μ v =
        Φ.lpSectionRepresentation hμ p g (ContMDiffSection.toLp p μ u) ↔
      ∀ y, v y = Φ g y (u (g⁻¹ • y)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Φ.lpSectionRepresentation_apply_toLp hμ h).symm⟩
  obtain ⟨w, hw⟩ := hu
  rw [Φ.lpSectionRepresentation_apply_toLp hμ hw] at h
  rwa [ContMDiffSection.toLp_injective p μ h]

end TauCeti.IsometricBundleAction

/-! ### Formal adjoints of equivariant operators -/

namespace TauCeti.IsometricBundleAction

open scoped InnerProductSpace

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} {M F F' : Type*} [TopologicalSpace M]
  [ChartedSpace HB M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F E]
  {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℂ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [VectorBundle ℂ F' E'] [ContinuousFiberNorm F' E']
  {G : Type*} [Group G] [MulAction G M] {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **The formal adjoint of an equivariant operator is equivariant.** Let a group `G` act on a
compact manifold, preserving the measure `μ`, which is positive on nonempty open sets, and on
Hermitian bundles `E` and `E'` by fibrewise linear isometries `Φ` and `Ψ`, the action of `G` on `E`
mapping smooth sections to smooth sections. If `P : Γ(E) → Γ(E')` commutes with the actions and
`P'` is a formal adjoint of `P` for `μ` and the Hermitian metrics, then `P'` commutes with the
actions: if `v y = Ψ g y (u (g⁻¹ • y))`, then `P' v y = Φ g y (P' u (g⁻¹ • y))`. Indeed the moved
sections pair with the moved sections as the original ones do, so both sides pair in the same way
with every smooth section of `E`. -/
theorem formalAdjoint_apply_eq (Φ : IsometricBundleAction ℂ F E G)
    (Ψ : IsometricBundleAction ℂ F' E' G) (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮I; F, E⟯), ∃ v : Cₛ^∞⟮I; F, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮I; F, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    {g : G} {u v : Cₛ^∞⟮I; F', E'⟯} (huv : ∀ y, v y = Ψ g y (u (g⁻¹ • y))) (y : M) :
    P' v y = Φ g y (P' u (g⁻¹ • y)) := by
  obtain ⟨w, hw⟩ := hΦ g (P' u)
  rw [← hw]
  suffices h : ContMDiffSection.toLp 2 μ (P' v) = ContMDiffSection.toLp 2 μ w by
    rw [ContMDiffSection.toLp_injective 2 μ h]
  -- Both classes pair in the same way with the class of every smooth section `s` of `E`.
  refine (ContMDiffSection.denseRange_toLp (I := I) (E := E) 2 μ ENNReal.ofNat_ne_top
    ).eq_of_inner_right ℂ fun s ↦ ?_
  obtain ⟨s', hs'⟩ := hΦ g⁻¹ s
  calc ⟪ContMDiffSection.toLp 2 μ s, ContMDiffSection.toLp 2 μ (P' v)⟫_ℂ
      = ⟪ContMDiffSection.toLp 2 μ (P s), Ψ.lpSectionRepresentation hμ 2 g
          (ContMDiffSection.toLp 2 μ u)⟫_ℂ := by
        rw [Ψ.lpSectionRepresentation_apply_toLp hμ huv, ContMDiffSection.inner_toLp,
          ContMDiffSection.inner_toLp, hPP']
    _ = ⟪ContMDiffSection.toLp 2 μ s', ContMDiffSection.toLp 2 μ (P' u)⟫_ℂ := by
        rw [(Ψ.isUnitary_lpSectionRepresentation hμ).inner_map_right,
          Ψ.lpSectionRepresentation_apply_toLp hμ (hPG g⁻¹ s s' hs'),
          ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp, hPP']
    _ = ⟪ContMDiffSection.toLp 2 μ s, ContMDiffSection.toLp 2 μ w⟫_ℂ := by
        rw [← Φ.lpSectionRepresentation_apply_toLp hμ hs',
          ← (Φ.isUnitary_lpSectionRepresentation hμ).inner_map_right,
          Φ.lpSectionRepresentation_apply_toLp hμ hw]


/-- **`1 + P' P` is equivariant.** Let a group `G` act on a compact manifold, preserving the measure
`μ`, which is positive on nonempty open sets, and on Hermitian bundles `E` and `E'` by fibrewise
linear isometries, mapping smooth sections of `E` to smooth sections. If `P : Γ(E) → Γ(E')`
commutes with the actions and `P'` is a formal adjoint of `P`, then `1 + P' P` commutes with the
action on `Γ(E)`, since `P'` commutes with the actions as well
(`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`). -/
theorem id_add_comp_apply_eq_of_forall_integral_inner_eq (Φ : IsometricBundleAction ℂ F E G)
    (Ψ : IsometricBundleAction ℂ F' E' G) (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮I; F, E⟯), ∃ v : Cₛ^∞⟮I; F, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮I; F, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (g : G) (u v : Cₛ^∞⟮I; F, E⟯) (hv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
    (LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯) v y =
      Φ g y ((LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯) u (g⁻¹ • y)) := by
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    ContMDiffSection.coe_add, Pi.add_apply, hv y,
    formalAdjoint_apply_eq Φ Ψ hμ hPP' hΦ hPG (hPG g u v hv) y, _root_.map_add]

omit [FiniteDimensional ℝ EB] [IsManifold I ∞ M] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F' E'] in
/-- **An operator that factors through equivariant operators is equivariant.** Let a group `G` act
on a compact manifold, preserving the measure `μ`, which is positive on nonempty open sets, and on
Hermitian bundles `E` and `E'` by fibrewise linear isometries `Φ` and `Ψ`, mapping smooth sections
of `E` to smooth sections. Let `P : Γ(E) → Γ(E')` commute with the actions, and let `B` be an
equivariant partially defined operator on `L²(E, μ)`. If `N = P B` on smooth sections, in the sense
that `B` maps the class of every smooth section `u` to the class of a smooth section `w` with
`N u = P w`, then `N` commutes with the actions. -/
theorem apply_eq_of_exists_mem_graph (Φ : IsometricBundleAction ℂ F E G)
    (Ψ : IsometricBundleAction ℂ F' E' G) (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    {P N : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮I; F, E⟯), ∃ v : Cₛ^∞⟮I; F, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮I; F, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    {B : LpSection ℂ F E 2 μ →ₗ.[ℂ] LpSection ℂ F E 2 μ}
    (hB : B.IsEquivariant (Φ.lpSectionRepresentation hμ 2) (Φ.lpSectionRepresentation hμ 2))
    (hN : ∀ u, ∃ w, (ContMDiffSection.toLp 2 μ u, ContMDiffSection.toLp 2 μ w) ∈ B.graph ∧
      N u = P w) (g : G) {u v : Cₛ^∞⟮I; F, E⟯}
    (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) : N v y = Ψ g y (N u (g⁻¹ • y)) := by
  obtain ⟨w, hw, hNu⟩ := hN u
  obtain ⟨w', hw', hNv⟩ := hN v
  obtain ⟨z, hz⟩ := hΦ g w
  -- `B` maps `v = g u` to `g w`, so `w' = g w`.
  have hgw := LinearPMap.isEquivariant_iff.1 hB g _ _ hw
  rw [Φ.lpSectionRepresentation_apply_toLp hμ huv, Φ.lpSectionRepresentation_apply_toLp hμ hz]
    at hgw
  rw [hNv, hNu, ContMDiffSection.toLp_injective 2 μ (B.mem_graph_snd_inj hw' hgw rfl)]
  exact hPG g w z hz y

end TauCeti.IsometricBundleAction
