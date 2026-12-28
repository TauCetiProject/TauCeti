/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.TransformationGroup
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.WeaklyFlat
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.GaugeInvariance.Curvature

/-!
# The moduli space of weakly flat connections of Sobolev class

Let `P` be a principal `G`-bundle over a compact manifold `M`, with an `Ad`-invariant inner product
on the Lie algebra of `G`, let `Θ` be a smooth connection form on `P` and `dim M < 2 s`. A
connection `Θ + a` of class `H^s` is weakly flat if its curvature `F_Θ + d_Θ a + ½ [a ∧ a]` vanishes
as a distribution. This file defines the moduli space of weakly flat connections of class `H^s`
modulo gauge transformations of class `H^(s + 1)`, and proves that it has the same points as the
moduli space of smooth flat connections modulo smooth gauge transformations.

## Main definitions

* `TauCeti.AssociatedBundle.weaklyFlatConnections`: the weakly flat connections of class `H^s`, with
  the action of the group of Sobolev gauge transformations.
* `TauCeti.AssociatedBundle.sobolevFlatModuli`: the orbit space of this action.
* `TauCeti.AssociatedBundle.weaklyFlatConnectionsOfSmooth`: a smooth flat connection as a weakly
  flat connection of class `H^s`.
* `TauCeti.AssociatedBundle.flatModuliEquivSobolevFlatModuli`: the bijection between the two moduli
  spaces induced by this map.

## Main results

* `TauCeti.AssociatedBundle.weaklyFlatConnectionsOfSmooth_mem_orbit_iff`: smooth flat connections
  are equivalent under Sobolev gauge transformations if and only if they are equivalent under smooth
  ones.
* `TauCeti.AssociatedBundle.exists_smul_eq_weaklyFlatConnectionsOfSmooth`: arbitrarily close to a
  weakly flat connection there is a smooth flat connection in its orbit.

## Implementation notes

The curvature is an element of a Sobolev space of order `t ≤ s - 1`. The condition that it vanishes
does not depend on `t`, on the reference connection `Θ` up to translation, or on the partitions of
unity used to define the Sobolev spaces. All of these are parameters of the definitions.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Sections 6 and 14 (flat connections modulo gauge,
  Sobolev spaces of connections and gauge transformations).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006v1, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
-/

public section

noncomputable section

open Bundle Filter FiberBundle Manifold Module Set TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### Weakly flat connections -/

omit [IsIsometricSMul G (AdjointModule IG G)] in
/-- A smooth connection form `Θ + η` is weakly flat if and only if it is flat. -/
private theorem sobolevCurvature_ofContMDiffSection_eq_zero_iff
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    (η : adTensorialForms G P I₀ IG 1) :
    sobolevCurvature hβ hΘ B C hs ht (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      0 ↔ gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = 0 := by
  have h := sobolevCurvature_ofContMDiffSection_eq_iff hβ hΘ B C hs ht η 0
  rwa [LinearEquiv.map_zero, zero_toContMDiffSection, LinearMap.map_zero,
    ZeroMemClass.coe_zero] at h

/-- Smooth gauge transformations preserve weak flatness, since they preserve flatness of smooth
connections, which are dense in the weakly flat ones. -/
private theorem sobolevCurvature_sobolevGaugeTransform_eq_zero
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) (u : gaugeGroup G P I₀ IG)
    {a : B.sobolevSpace s} (ha : sobolevCurvature hβ hΘ B C hs ht a = 0) :
    sobolevCurvature hβ hΘ B C hs ht (sobolevGaugeTransform hΘ B s u a) = 0 := by
  have hcl := closure_ofContMDiffSection_gaugeCurvature_eq hβ hΘ B C hs ht (ζ := 0)
    fun x v z ↦ by rw [ZeroMemClass.coe_zero, val_zero_apply, map_zero, zero_apply]
  rw [LinearEquiv.map_zero, zero_toContMDiffSection, LinearMap.map_zero,
    ZeroMemClass.coe_zero] at hcl
  refine hcl.subset (map_mem_closure (continuous_sobolevGaugeTransform hΘ B s u) (hcl.superset ha)
    ?_)
  rintro _ ⟨η, hη, rfl⟩
  refine ⟨gaugeTransform hΘ u η, ?_, (sobolevGaugeTransform_ofContMDiffSection hΘ B s u η).symm⟩
  rw [mem_ofPred_eq, add_coe_gaugeTransform]
  exact (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)).gaugeCurvature_smul_eq_zero
    hβ hη u

/-- **The weakly flat connections of class `H^s`**, `dim M < 2 s`: the one-forms `a` of class `H^s`
with values in `ad P` for which the curvature of `Θ + a` vanishes in a Sobolev space of order
`t ≤ s - 1`. They are preserved by the action of the group of Sobolev gauge transformations. -/
def weaklyFlatConnections (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) :
    SubMulAction (sobolevGaugeGroup hΘ A B hs) (B.sobolevSpace s) where
  carrier := {a | sobolevCurvature hβ hΘ B C hs ht a = 0}
  smul_mem' g := by
    refine sobolevGaugeGroup_induction hΘ A B hs (p := fun g ↦ ∀ {a},
      sobolevCurvature hβ hΘ B C hs ht a = 0 → sobolevCurvature hβ hΘ B C hs ht (g a) = 0)
      (fun ξ a ha ↦ ?_) (fun u a ha ↦ ?_) (fun _ _ hg hh _ ha ↦ hg (hh ha)) g.property
    · rw [CovariantDerivative.sobolevGaugeExpHomeomorph_apply]
      exact (sobolevCurvature_sobolevGaugeExp_eq_zero_iff hβ hΘ A B C hs ht ξ a).2 ha
    · rw [sobolevGaugeHomeomorph_apply]
      exact sobolevCurvature_sobolevGaugeTransform_eq_zero hβ hΘ B C hs ht u ha

variable (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)

/-- `Θ + a` is weakly flat if and only if its curvature vanishes as a Sobolev section. -/
@[simp]
theorem mem_weaklyFlatConnections_iff {a : B.sobolevSpace s} :
    a ∈ weaklyFlatConnections hβ hΘ A B C hs ht ↔ sobolevCurvature hβ hΘ B C hs ht a = 0 :=
  Iff.rfl

/-- The action of the group of Sobolev gauge transformations on the weakly flat connections, stated
separately because its search is slow for Sobolev spaces. -/
instance instMulActionWeaklyFlatConnections :
    MulAction (sobolevGaugeGroup hΘ A B hs) (weaklyFlatConnections hβ hΘ A B C hs ht) :=
  SubMulAction.mulAction _

/-- The scalar multiplication underlying `instMulActionWeaklyFlatConnections`, as a shortcut for
instance search. -/
instance instSMulWeaklyFlatConnections :
    SMul (sobolevGaugeGroup hΘ A B hs) (weaklyFlatConnections hβ hΘ A B C hs ht) :=
  (instMulActionWeaklyFlatConnections hβ hΘ A B C hs ht).toSMul

/-- The transform of a weakly flat connection is the value of the gauge transformation on it. -/
theorem coe_smul_weaklyFlatConnections (g : sobolevGaugeGroup hΘ A B hs)
    (a : weaklyFlatConnections hβ hΘ A B C hs ht) : (g • a).val = g.val a.val :=
  (rfl)

/-- Each Sobolev gauge transformation acts continuously on the weakly flat connections. -/
instance instContinuousConstSMulWeaklyFlatConnections :
    ContinuousConstSMul (sobolevGaugeGroup hΘ A B hs)
      (weaklyFlatConnections hβ hΘ A B C hs ht) :=
  ⟨fun g ↦ (g.val.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- **The moduli space of weakly flat connections of class `H^s`** modulo gauge transformations of
class `H^(s + 1)`, with the quotient topology of the `H^s` topology. -/
abbrev sobolevFlatModuli : Type _ :=
  MulAction.orbitRel.Quotient (sobolevGaugeGroup hΘ A B hs)
    (weaklyFlatConnections hβ hΘ A B C hs ht)

/-! ### Smooth flat connections as weakly flat connections -/

/-- A smooth flat connection form `α` as a weakly flat connection of class `H^s`: the class in `H^s`
of the one-form `α - Θ` with values in `ad P`. -/
def weaklyFlatConnectionsOfSmooth (α : flatConnectionForms G P I₀ IG hβ) :
    weaklyFlatConnections hβ hΘ A B C hs ht :=
  ⟨B.ofContMDiffSection s (adTensorialOneFormsEquivSection ⟨α.val - Θ, mem_adTensorialForms.2
    (((mem_flatConnectionForms_iff hβ).1 α.property).1.isAdTensorialForm_sub hΘ)⟩),
    (sobolevCurvature_ofContMDiffSection_eq_zero_iff hβ hΘ B C hs ht _).2 <| by
      rw [add_sub_cancel]
      exact ((mem_flatConnectionForms_iff hβ).1 α.property).2⟩

/-- The Sobolev one-form of a smooth flat connection form `α` is the class of `α - Θ`. -/
@[simp]
theorem coe_weaklyFlatConnectionsOfSmooth (α : flatConnectionForms G P I₀ IG hβ) :
    (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α : B.sobolevSpace s) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ⟨α.val - Θ, mem_adTensorialForms.2
        (((mem_flatConnectionForms_iff hβ).1 α.property).1.isAdTensorialForm_sub hΘ)⟩) :=
  (rfl)

/-- **Smooth flat connections are equivalent under Sobolev gauge transformations if and only if they
are equivalent under smooth ones.** -/
theorem weaklyFlatConnectionsOfSmooth_mem_orbit_iff {α α' : flatConnectionForms G P I₀ IG hβ} :
    weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α ∈
        MulAction.orbit (sobolevGaugeGroup hΘ A B hs)
          (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α') ↔
      α ∈ MulAction.orbit (gaugeGroup G P I₀ IG) α' := by
  constructor
  · rintro ⟨g, hg⟩
    have h := mem_orbit_gaugeGroup_of_mem_sobolevGaugeGroup hΘ A B g.property
      (congrArg Subtype.val hg)
    rw [add_sub_cancel, add_sub_cancel] at h
    exact SubMulAction.mem_orbit_subMul_iff.2 h
  · rintro ⟨u, hu⟩
    refine ⟨⟨_, sobolevGaugeHomeomorph_mem_sobolevGaugeGroup hΘ A B hs u⟩, Subtype.ext ?_⟩
    change sobolevGaugeHomeomorph hΘ B s u
      (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α').val = _
    rw [coe_weaklyFlatConnectionsOfSmooth, coe_weaklyFlatConnectionsOfSmooth,
      sobolevGaugeHomeomorph_apply, sobolevGaugeTransform_ofContMDiffSection]
    refine congrArg (fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
      (Subtype.ext ?_)
    rw [coe_gaugeTransform, add_sub_cancel]
    exact congrArg (·.val - Θ) hu

/-- **Every weakly flat connection has smooth flat connections in its orbit, arbitrarily close to
it.** -/
theorem exists_smul_eq_weaklyFlatConnectionsOfSmooth (a : weaklyFlatConnections hβ hΘ A B C hs ht)
    {U : Set (weaklyFlatConnections hβ hΘ A B C hs ht)} (hU : U ∈ 𝓝 a) :
    ∃ g : sobolevGaugeGroup hΘ A B hs, g • a ∈ U ∧
      ∃ α, weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α = g • a := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  have hcont : Continuous fun ξ ↦ (covariantDerivative (F := AdjointModule IG G)
      Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a.val :=
    (CovariantDerivative.contDiff_sobolevGaugeExp (n := 0) _ A B _ hs).continuous.comp
      (Continuous.prodMk_left a.val)
  obtain ⟨ξ, hξ, η, hη, hF⟩ :=
    exists_sobolevGaugeExp_eq_ofContMDiffSection_of_sobolevCurvature_eq_zero hβ hΘ A B C hs ht
      ((mem_weaklyFlatConnections_iff hβ hΘ A B C hs ht).1 a.property)
      (hcont.continuousAt.preimage_mem_nhds (by rwa [CovariantDerivative.sobolevGaugeExp_zero]))
  let g : sobolevGaugeGroup hΘ A B hs :=
    ⟨_, sobolevGaugeExpHomeomorph_mem_sobolevGaugeGroup hΘ A B hs ξ⟩
  have hg : (g • a).val = (covariantDerivative (F := AdjointModule IG G)
      Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a.val := by
    rw [coe_smul_weaklyFlatConnections,
      CovariantDerivative.sobolevGaugeExpHomeomorph_apply]
  refine ⟨g, hVU ?_, ⟨Θ + η.val, (mem_flatConnectionForms_iff hβ).2
    ⟨hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property), hF⟩⟩, Subtype.ext ?_⟩
  · rw [mem_preimage, hg]
    exact hξ
  · rw [hg, hη, coe_weaklyFlatConnectionsOfSmooth]
    exact congrArg (fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
      (Subtype.ext (add_sub_cancel_left _ _))

/-! ### The moduli spaces -/

/-- **The moduli spaces of smooth and of Sobolev flat connections have the same points**: sending
the class of a smooth flat connection to its class under Sobolev gauge transformations is a
bijection from smooth flat connections modulo smooth gauge transformations to weakly flat
connections of class `H^s` modulo gauge transformations of class `H^(s + 1)`. -/
def flatModuliEquivSobolevFlatModuli :
    flatModuli G P I₀ IG hβ ≃ sobolevFlatModuli hβ hΘ A B C hs ht :=
  .ofBijective (Quotient.map' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht) fun _ _ h ↦
      (weaklyFlatConnectionsOfSmooth_mem_orbit_iff hβ hΘ A B C hs ht).2 h) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨α⟩ ⟨α'⟩ h
      exact Quotient.sound' ((weaklyFlatConnectionsOfSmooth_mem_orbit_iff hβ hΘ A B C hs ht).1
        (Quotient.exact' h))
    · rintro ⟨a⟩
      obtain ⟨g, -, α, hα⟩ := exists_smul_eq_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht a
        univ_mem
      exact ⟨Quotient.mk'' α, Quotient.sound' ⟨g, hα.symm⟩⟩

/-- The bijection sends the class of `α` to the Sobolev class of `α`. -/
@[simp]
theorem flatModuliEquivSobolevFlatModuli_mk (α : flatConnectionForms G P I₀ IG hβ) :
    flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht (Quotient.mk'' α) =
      Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α) :=
  (rfl)

/-- The inverse of the bijection sends the Sobolev class of a smooth flat connection `α` to the
class of `α`. -/
@[simp]
theorem flatModuliEquivSobolevFlatModuli_symm_mk (α : flatConnectionForms G P I₀ IG hβ) :
    (flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht).symm
        (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α)) = Quotient.mk'' α :=
  (Equiv.symm_apply_eq _).2 (flatModuliEquivSobolevFlatModuli_mk hβ hΘ A B C hs ht α).symm

end TauCeti.AssociatedBundle
