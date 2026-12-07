/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Complexification
public import TauCeti.Analysis.Fredholm.Involution
public import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion

/-!
# Conjugation on the Sobolev spaces of a complexified real vector bundle

Let `E → M` be a smooth real vector bundle with model fibre `F` over a manifold modelled on `ℝⁿ`,
and `ℂ ⊗ E` its complexification, with model fibre `TauCeti.Complexification F`. Fibrewise
conjugation `z ⊗ v ↦ conj z ⊗ v` acts on the smooth sections of `ℂ ⊗ E`
(`ContMDiffSection.conjEquiv`), and the real sections of `E` are its fixed points. This file
extends it to the Sobolev spaces `H^s(M; ℂ ⊗ E)` of `TauCeti.sectionChartSobolevSpace`, for chart
data whose trivializations are complexifications `tᵢ.complexification` of trivializations of `E`
and whose basis `(b_k)` of the model fibre is real, `conj (b_k) = b_k`.

* **Coordinates.** In such data the frame coefficients of the conjugate of a section are the
  conjugates of its frame coefficients
  (`Bundle.Trivialization.continuousLinearMapAt_complexification_tmulConj`,
  `Module.Basis.repr_conj_apply`), so the chart readings of `conj u` are the componentwise
  conjugates of those of `u` (`TauCeti.sectionChartReading_conjEquiv`), by the conjugation of the
  Bessel-potential spaces (`BesselPotentialSpace.conjPostcomp`).
* **Conjugation on `H^s(M; ℂ ⊗ E)`.** Componentwise conjugation of `⨁ᵢₖ H^s(ℝⁿ)` therefore
  preserves the closure of the chart readings, and restricts to a real-linear involution
  `TauCeti.sectionChartSobolevConj` of `H^s(M; ℂ ⊗ E)` which extends the conjugation of smooth
  sections (`TauCeti.sectionChartSobolevConj_toSectionChartSobolevSpace`,
  `TauCeti.sectionChartSobolevConj_involutive`).
* **Operators.** The extension of an operator commuting with conjugation on smooth sections, such
  as the complexification of a real operator (`ContMDiffSection.complexifyLinearMap_conjEquiv`),
  commutes with these involutions
  (`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevConj`).
* **Real Sobolev spaces.** The fixed points of the involution form the real Sobolev space
  `TauCeti.sectionChartRealSobolevSpace`, a closed real subspace of `H^s(M; ℂ ⊗ E)`
  (`TauCeti.isClosed_sectionChartRealSobolevSpace`) containing the real smooth sections `1 ⊗ u`
  (`TauCeti.`
  `toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace`). A real
  operator `D` acts on it by the restriction `TauCeti.sectionChartRealSobolevExtension` of the
  extension of its complexification. When that extension is Fredholm, as for an elliptic `D` on a
  compact manifold, so is the restriction
  (`TauCeti.isFredholm_sectionChartRealSobolevExtension`): this is the realization of a real
  elliptic operator as a real Fredholm operator between real Sobolev spaces, on which orientations
  of real determinant lines are defined and transported.

This is the analytic setting in which Taubes's complex orientation of the complex-linear deformation
operator `δ_ω` of an almost Kähler four-manifold is transported along the elliptic path `δ_t` to
the Atiyah–Hitchin–Singer operator `δ₀` (`TauCeti.SeibergWitten.deformationHomotopySection`,
`TauCeti.detLineOrientationTransport`).

## Main definitions

* `TauCeti.sectionChartPiConj`: componentwise conjugation of `⨁ᵢₖ H^s(ℝⁿ)`.
* `TauCeti.sectionChartSobolevConj`: conjugation on `H^s(M; ℂ ⊗ E)`.
* `TauCeti.sectionChartRealSobolevSpace`: its fixed points, the real Sobolev space.
* `TauCeti.sectionChartRealSobolevExtension`: a real operator acting on the real Sobolev spaces.

## Main results

* `TauCeti.sectionChartSobolevConj_toSectionChartSobolevSpace`: on smooth sections, the
  involution is fibrewise conjugation.
* `TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevConj`: extensions of operators
  commuting with conjugation commute with the involutions.
* `TauCeti.isFredholm_sectionChartRealSobolevExtension`: the real realization of an operator with
  Fredholm complexified extension is Fredholm.
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph ContMDiffSection
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ComplexConjugate
  TensorProduct

/-! ### Coordinates of conjugate vectors -/

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  (t : Trivialization F (π F E)) [MemTrivializationAtlas t]

/-- **Complexified frames read conjugation as conjugation of the model fibre.** In the frame
`t.complexification`, the coordinates of `conj w` are the conjugates of those of `w`. -/
theorem continuousLinearMapAt_complexification_tmulConj (x : B) (w : ℂ ⊗[ℝ] E x) :
    t.complexification.continuousLinearMapAt ℂ x (tmulConj (E x) w) =
      Complexification.conj F (t.complexification.continuousLinearMapAt ℂ x w) := by
  by_cases hx : x ∈ t.baseSet
  · rw [continuousLinearMapAt_complexification t ℂ hx,
      continuousLinearMapAt_complexification t ℂ hx]
    ext <;> simp
  · have hx' : x ∉ t.complexification.baseSet := by simpa using hx
    simp [continuousLinearMapAt_apply, linearMapAt_def_of_notMem _ hx']

end Bundle.Trivialization

namespace Module.Basis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} [Finite κ]
  {b : Module.Basis κ ℂ (Complexification F)}

/-- **A real basis reads conjugation as conjugation of coordinates.** If every vector of a basis
of the complexification is real, `conj (b_k) = b_k`, then the coordinates of `conj z` are the
conjugates of those of `z`. -/
@[simp]
theorem repr_conj_apply (hb : ∀ k, Complexification.conj F (b k) = b k) (z : Complexification F)
    (k : κ) : b.repr (Complexification.conj F z) k = conj (b.repr z k) := by
  have := Fintype.ofFinite κ
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum]
  simp_rw [map_smulₛₗ, hb]
  rw [b.repr_sum_self]

end Module.Basis

/-! ### Conjugation of sections commutes with complexified operators -/

namespace ContMDiffSection

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] {r r' : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]

/-- **Complexified operators commute with conjugation**: the complexification of a real operator
`D` applies `D` to the real and imaginary parts, and conjugation negates the imaginary part. -/
theorem complexifyLinearMap_conjEquiv (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (σ : Cₛ^r⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    complexifyLinearMap D (conjEquiv I F r V σ) =
      conjEquiv I G r' W (complexifyLinearMap D σ) := by
  apply (complexificationEquivProd I G r' W).injective
  simp

end ContMDiffSection

namespace TauCeti

/-! ### Conjugation of the chart readings -/

variable {n : ℕ} {ι κ : Type*}

variable (n ι κ) in
/-- **Componentwise conjugation** of the Hilbert sum `⨁ᵢₖ H^s(ℝⁿ)` in which the chart readings of
sections live, as a continuous real-linear map. -/
def sectionChartPiConj (s : ℝ) :
    PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) →L[ℝ]
      PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :=
  PiLp.piMap 2 fun _ ↦
    ((BesselPotentialSpace.conjPostcomp (CoordinateSpace n) s 2
        (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap :
      H^{s}(CoordinateSpace n) →+ H^{s}(CoordinateSpace n)).toRealLinearMap
        (BesselPotentialSpace.conjPostcomp (CoordinateSpace n) s 2
          (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).continuous)

@[simp]
theorem sectionChartPiConj_apply (s : ℝ) (x : PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)))
    (ik : ι × κ) :
    sectionChartPiConj n ι κ s x ik =
      BesselPotentialSpace.conjPostcomp (CoordinateSpace n) s 2
        (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap (x ik) := by
  simp [sectionChartPiConj]

theorem sectionChartPiConj_sectionChartPiConj (s : ℝ)
    (x : PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n))) :
    sectionChartPiConj n ι κ s (sectionChartPiConj n ι κ s x) = x := by
  ext1 ik
  have h : ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).comp
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap = ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp
  rw [sectionChartPiConj_apply, sectionChartPiConj_apply,
    BesselPotentialSpace.conjPostcomp_conjPostcomp, h, BesselPotentialSpace.postcomp_id,
    ContinuousLinearMap.id_apply]

variable [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification F)) [Finite κ]

local notation "Γℂ" =>
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯

/-- **The chart readings of a conjugate section are the conjugate readings.** In chart data whose
trivializations are complexifications and whose basis is real, each reading
`ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)` of `conj u` is the complex conjugate of that of `u`. -/
theorem sectionChartReading_conjEquiv (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) (u : Γℂ) :
    sectionChartReading he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      sectionChartPiConj n ι κ s
        (sectionChartReading he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) := by
  ext1 ik
  rw [sectionChartPiConj_apply, sectionChartReading_apply, sectionChartReading_apply,
    ← SchwartzMap.toBesselPotentialSpaceCLM_conjPostcompCLM]
  congr 1
  ext y
  simp [Trivialization.continuousLinearMapAt_complexification_tmulConj,
    Module.Basis.repr_conj_apply hb]

variable [Fintype ι] [Fintype κ]

/-- Componentwise conjugation preserves the Sobolev space `H^s(M; ℂ ⊗ E)`, the closure of the
chart readings of smooth sections, since it maps the readings of `u` to those of `conj u`. -/
theorem sectionChartPiConj_mem_sectionChartSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) {s : ℝ}
    {x : PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n))}
    (hx : x ∈ sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    sectionChartPiConj n ι κ s x ∈
      sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s := by
  refine LinearMap.mem_of_mem_rangeClosure_of_forall _
    ((LinearMap.isClosed_rangeClosure _).preimage (sectionChartPiConj n ι κ s).continuous)
    (fun u ↦ ?_) hx
  rw [Set.mem_preimage, ← sectionChartReading_conjEquiv he ψ t ρ hρ b hb]
  exact LinearMap.apply_mem_rangeClosure _ _

/-- **Conjugation on `H^s(M; ℂ ⊗ E)`**: componentwise conjugation of the chart readings,
restricted to the Sobolev space of chart data whose trivializations are complexifications and
whose basis is real. It extends fibrewise conjugation of smooth sections
(`TauCeti.sectionChartSobolevConj_toSectionChartSobolevSpace`) and is an involution
(`TauCeti.sectionChartSobolevConj_involutive`). -/
def sectionChartSobolevConj (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) :
    sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s →L[ℝ]
      sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s where
  toFun x := ⟨sectionChartPiConj n ι κ s x.val,
    sectionChartPiConj_mem_sectionChartSobolevSpace he ψ t ρ hρ b hb x.property⟩
  map_add' x y := Subtype.ext (map_add (sectionChartPiConj n ι κ s) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (sectionChartPiConj n ι κ s) c x.val)
  cont := ((sectionChartPiConj n ι κ s).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_sectionChartSobolevConj_apply (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) (x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    (sectionChartSobolevConj he ψ t ρ hρ b hb s x).val = sectionChartPiConj n ι κ s x.val :=
  (rfl)

/-- On smooth sections, conjugation on `H^s(M; ℂ ⊗ E)` is fibrewise conjugation. -/
@[simp]
theorem sectionChartSobolevConj_toSectionChartSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) (u : Γℂ) :
    sectionChartSobolevConj he ψ t ρ hρ b hb s
        (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) :=
  Subtype.ext <| by
    rw [coe_sectionChartSobolevConj_apply, LinearMap.coe_toRangeClosure,
      LinearMap.coe_toRangeClosure, sectionChartReading_conjEquiv he ψ t ρ hρ b hb]

/-- Conjugation on `H^s(M; ℂ ⊗ E)` is an involution. -/
theorem sectionChartSobolevConj_involutive (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) : Function.Involutive (sectionChartSobolevConj he ψ t ρ hρ b hb s) :=
  fun x ↦ Subtype.ext (sectionChartPiConj_sectionChartPiConj s x.val)

/-! ### Real Sobolev spaces -/

/-- The **real Sobolev space** `H^s(M; E)` of a real vector bundle `E`: the fixed points of
conjugation on the Sobolev space `H^s(M; ℂ ⊗ E)` of its complexification, a closed real subspace
(`Module.End.eigenspace` for the eigenvalue `1`). It contains the real smooth sections `1 ⊗ u`
(`TauCeti.toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace`). -/
abbrev sectionChartRealSobolevSpace (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) :
    Submodule ℝ (sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :=
  Module.End.eigenspace (sectionChartSobolevConj he ψ t ρ hρ b hb s : Module.End ℝ _) 1

theorem mem_sectionChartRealSobolevSpace_iff (hb : ∀ k, Complexification.conj F (b k) = b k)
    {s : ℝ} {x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s} :
    x ∈ sectionChartRealSobolevSpace he ψ t ρ hρ b hb s ↔
      sectionChartSobolevConj he ψ t ρ hρ b hb s x = x := by
  simp

/-- The real Sobolev space is closed in `H^s(M; ℂ ⊗ E)`. -/
theorem isClosed_sectionChartRealSobolevSpace (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) :
    IsClosed (sectionChartRealSobolevSpace he ψ t ρ hρ b hb s :
      Set (sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s)) := by
  have h : (sectionChartRealSobolevSpace he ψ t ρ hρ b hb s :
      Set (sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s)) =
        {x | sectionChartSobolevConj he ψ t ρ hρ b hb s x = x} :=
    Set.ext fun _ ↦ mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb
  rw [h]
  exact isClosed_eq (sectionChartSobolevConj he ψ t ρ hρ b hb s).continuous continuous_id

/-- The real Sobolev space is complete, a real Hilbert space. -/
theorem completeSpace_sectionChartRealSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) :
    CompleteSpace (sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :=
  (isClosed_sectionChartRealSobolevSpace he ψ t ρ hρ b hb s).completeSpace_coe

/-- The real smooth sections `1 ⊗ u` of `ℂ ⊗ E` lie in the real Sobolev space. -/
theorem toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u) ∈
      sectionChartRealSobolevSpace he ψ t ρ hρ b hb s := by
  rw [mem_sectionChartRealSobolevSpace_iff, sectionChartSobolevConj_toSectionChartSobolevSpace]
  congr 1
  ext x
  simp

/-! ### Operators commuting with conjugation -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : M → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [TopologicalSpace (TotalSpace G E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle G E']
  [VectorBundle ℝ G E'] [ContMDiffVectorBundle ∞ G E' 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E' x)] [∀ x, IsComplexificationTopology (E' x)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization G (π G E')) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification G))
  (hb : ∀ k, Complexification.conj F (b k) = b k)
  (hb' : ∀ k, Complexification.conj G (b' k) = b' k)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification G, fun x ↦ ℂ ⊗[ℝ] E' x⟯}
  {s q : ℝ}

/-- **Extensions commute with conjugation.** If `P` commutes with fibrewise conjugation on smooth
sections, as the complexification of a real operator does
(`ContMDiffSection.complexifyLinearMap_conjEquiv`), and its extension
`H^s(M; ℂ ⊗ E) → H^q(M; ℂ ⊗ E')` agrees with `P` on smooth sections, then the extension commutes
with conjugation. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevConj
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u)) :
    ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).restrictScalars ℝ).comp
        (sectionChartSobolevConj he ψ t ρ hρ b hb s) =
      (sectionChartSobolevConj he' φ t' χ hχ b' hb' q).comp
        ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
          he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).restrictScalars ℝ) := by
  ext1 x
  refine (LinearMap.denseRange_toRangeClosure _).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']
  rw [← toSectionChartSobolevSpace, sectionChartSobolevConj_toSectionChartSobolevSpace, hPext, hP,
    hPext, sectionChartSobolevConj_toSectionChartSobolevSpace]

/-- The **real realization** `H^s(M; E) → H^q(M; E')` of an operator `P` between the smooth
sections of complexified bundles which commutes with conjugation, such as the complexification of
a real operator `D : Γ(E) → Γ(E')`: the restriction of its extension to the real Sobolev spaces. -/
def sectionChartRealSobolevExtension
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u)) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s →L[ℝ]
      sectionChartRealSobolevSpace he' φ t' χ hχ b' hb' q :=
  ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
    he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).restrictScalars ℝ).restrictEigenspace
      (sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb
        hb' hP hPext) 1

@[simp]
theorem coe_sectionChartRealSobolevExtension_apply
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u))
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb' hP hPext x :
        sectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q) =
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q x :=
  ContinuousLinearMap.coe_restrictEigenspace_apply _ _ _ x

/-- **The real realization of a Fredholm operator is Fredholm.** If the extension of `P` to
`H^s(M; ℂ ⊗ E) → H^q(M; ℂ ⊗ E')` is Fredholm, as for an elliptic operator on a compact manifold
(`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`), so is its
restriction to the real Sobolev spaces. -/
theorem isFredholm_sectionChartRealSobolevExtension
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u))
    (hF : (sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).IsFredholm) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb' hP hPext).IsFredholm :=
  (ContinuousLinearMap.isFredholm_restrictScalars_real_iff.2 hF).restrictEigenspace_one
    (sectionChartSobolevConj_involutive he ψ t ρ hρ b hb s)
    (sectionChartSobolevConj_involutive he' φ t' χ hχ b' hb' q) _

end TauCeti
