/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.GaugeOrbit
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Compactness
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential.Separable
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.Family
import TauCeti.Topology.Maps.Proper.Sequential

/-!
# Properness of the projection from the Seiberg–Witten solutions modulo gauge

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure `s`
whose positive half-spinors have complex dimension two. For smooth two-forms `η l` depending on a
parameter `l ∈ Λ`, consider the pairs `(l, β)` of a parameter and a gauge orbit `β` of smooth
solutions of the Seiberg–Witten equations `F_A⁺ = q(ψ) + (η l)⁺`, `D_A ψ = 0` for the Levi-Civita
connection. The gauge orbits carry the `H^r` topology. This file proves that the projection
`(l, β) ↦ l` is proper when the self-dual parts `(η l)⁺` depend continuously on `l` in `H^t`, for
`2 < t` and `r < t + 1`. The space `Λ` is arbitrary; one can take the space of all smooth two-forms
with the topology of `H^t` on the self-dual parts.

For a second-countable `Λ` this is the compactness theorem
`TauCeti.SpinCStructure.exists_smul_subseq_tendsto_of_isSolution` combined with the sequential
criterion for properness. The solutions only depend on `η⁺`, so every family is the base change of
the family of all smooth perturbations, whose parameter space, a subspace of `H^t`, is second
countable; and proper maps are stable under base change.

Off the wall (`TauCeti.SpinCStructure.reducibleWall`) all solutions are irreducible, so there the
projection from the irreducible solutions is proper as well.

Properness gives upper semicontinuity of the solutions modulo gauge: an open set of orbits
containing all solutions for `l₀` contains all solutions for `l` close to `l₀`. This stays true if
the solutions are constrained by closed conditions. For `r > 2` the vanishing of a component of the
spinor at given points is such a condition, by the Sobolev embedding `H^r ⊆ C⁰` in dimension four.
In particular, if there are then no constrained solutions for `l₀`, there are none for `l` close to
`l₀`.

The perturbations and the solutions are smooth throughout, and the metric is fixed.

## Main results

* `TauCeti.SpinCStructure.isProperMap_fst_solutionOrbits`: the projection from the solutions modulo
  gauge to the parameters is proper.
* `TauCeti.SpinCStructure.isCompact_solutionOrbits`: the solutions modulo gauge for one perturbation
  form a compact set.
* `TauCeti.SpinCStructure.isProperMap_fst_solutionOrbits_sdiff_reducibleOrbits`,
  `TauCeti.SpinCStructure.isCompact_setOf_mem_solutionOrbits_sdiff_reducibleOrbits`: the
  irreducible solutions modulo gauge, off the wall and over compact sets of parameters off the wall.
* `TauCeti.SpinCStructure.eventually_forall_solutionOrbits_mem`,
  `TauCeti.SpinCStructure.eventually_solutionOrbits_inter_spinorValueOrbits_subset`: upper
  semicontinuity of the solutions, and of the solutions with constrained spinor values.
* `TauCeti.SpinCStructure.isOpen_setOf_forall_isSolution_mem`: a gauge-invariant open condition on
  configurations holds for all solutions at `l` for an open set of parameters `l`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 5.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b₊ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, Proposition 4 i).
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Filter
open scoped Manifold ContDiff Topology Real

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [PathConnectedSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "Λ⁺" => selfDual o hQ b

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

variable {r : ℝ}

variable {Λ : Type*} [TopologicalSpace Λ] {t : ℝ}

include hom in
/-- Properness of the projection for a second-countable space of parameters. -/
private theorem isProperMap_fst_solutionOrbits_of_secondCountable [SecondCountableTopology Λ]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) (hr : r < t + 1)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) :
    IsProperMap fun p : {p : Λ × GaugeOrbitSpace P₁ P₂ r //
      p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (η p.1)} ↦ p.val.1 := by
  refine .of_forall_exists_subseq_tendsto (continuous_fst.comp continuous_subtypeVal)
    fun p l₀ hp ↦ ?_
  choose c hcp using fun j ↦ gaugeOrbit_surjective P₁ P₂ r (p j).val.2
  have hc (j) : (c j).IsSolution hs hLC (η (p j).val.1) :=
    (gaugeOrbit_mem_solutionOrbits P₁ P₂ r).1 (hcp j ▸ (p j).property)
  obtain ⟨c₀, φ, u, θ, hφ, hc₀, hθ, hθ₀, hψ⟩ := exists_smul_subseq_tendsto_of_isSolution hom
    P₁ P₂ P₃ h₂ hc ht hr ((hη.tendsto l₀).comp hp)
  refine ⟨φ, ⟨(l₀, gaugeOrbit P₁ P₂ r c₀), (gaugeOrbit_mem_solutionOrbits P₁ P₂ r).2 hc₀⟩, hφ, rfl,
    tendsto_subtype_rng.2 ((hp.comp hφ.tendsto_atTop).prodMk_nhds ?_)⟩
  -- The orbit of `c (φ j)` is that of `u j • c (φ j)`, which converges to `c₀` in `H^r`.
  refine (tendsto_gaugeOrbit P₁ P₂ r (c := fun j ↦ u j • c (φ j)) (hθ₀.congr fun j ↦ ?_) hψ).congr
    fun j ↦ (gaugeOrbit_smul P₁ P₂ r _ _).trans (hcp _)
  rw [relativeOneForm_eq_iff.2 (hθ j)]

include hom in
/-- **The projection from the Seiberg–Witten solutions modulo gauge to the perturbations is
proper.** Let `(η l)⁺` depend continuously on `l ∈ Λ` in `H^t`, with `t > 2`, and give the gauge
orbits the `H^r` topology with `r < t + 1`. Then `(l, β) ↦ l` is a proper map from the pairs of a
parameter `l` and a gauge orbit `β` of solutions with perturbation `η l`. -/
theorem isProperMap_fst_solutionOrbits
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) (hr : r < t + 1)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) :
    IsProperMap fun p : {p : Λ × GaugeOrbitSpace P₁ P₂ r //
      p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (η p.1)} ↦ p.val.1 := by
  -- The universal family: the classes in `H^t` of the self-dual parts of smooth two-forms.
  let f (α : SmoothForm I₀ X ℝ 2) : P₃.sobolevSpace t := P₃.ofContMDiffSection t
    (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection α))
  let ζ (w : Set.range f) : SmoothForm I₀ X ℝ 2 := w.property.choose
  have hζ (w : Set.range f) : f (ζ w) = w := w.property.choose_spec
  have huniv := isProperMap_fst_solutionOrbits_of_secondCountable (η := ζ) hom P₁ P₂ P₃ h₂ ht hr
    (continuous_subtypeVal.congr fun w ↦ (hζ w).symm)
  -- The solutions depend only on the class of the self-dual part of the perturbation.
  have hf {α₁ α₂ : SmoothForm I₀ X ℝ 2} (h : f α₁ = f α₂) :
      solutionOrbits P₁ P₂ r hs hLC α₁ = solutionOrbits P₁ P₂ r hs hLC α₂ := by
    ext β
    obtain ⟨c, rfl⟩ := gaugeOrbit_surjective P₁ P₂ r β
    rw [gaugeOrbit_mem_solutionOrbits, gaugeOrbit_mem_solutionOrbits,
      MonopoleConfiguration.isSolution_def, MonopoleConfiguration.isSolution_def,
      P₃.ofContMDiffSection_injective t h]
  -- So the given family is the base change of the universal one along `l ↦ f (η l)`.
  let g (l : Λ) : Set.range f := ⟨f (η l), Set.mem_range_self _⟩
  have hg : Continuous g := hη.subtype_mk _
  have hgη (l : Λ) : solutionOrbits P₁ P₂ r hs hLC (ζ (g l)) =
      solutionOrbits P₁ P₂ r hs hLC (η l) := hf (hζ (g l))
  have hset : {p : Λ × GaugeOrbitSpace P₁ P₂ r | p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (η p.1)} =
      {p | p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (ζ (g p.1))} := by
    simp only [hgη]
  exact (huniv.fst_mem_comp (S := fun w ↦ solutionOrbits P₁ P₂ r hs hLC (ζ w)) hg).comp
    (Homeomorph.setCongr hset).isProperMap

include hom in
/-- **The orbits of solutions form a compact set**, in the `H^r` topology. -/
theorem isCompact_solutionOrbits (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (r : ℝ)
    (η₀ : SmoothForm I₀ X ℝ 2) : IsCompact (solutionOrbits P₁ P₂ r hs hLC η₀) := by
  obtain ⟨_, ⟨P₃⟩⟩ := exists_squareChartPartition (I := I₀) (F := Λ⁺ →L[ℝ] ℝ)
    (V := fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
  have h := isProperMap_fst_solutionOrbits (hs := hs) (Λ := Unit) (η := fun _ ↦ η₀) (r := r)
    (t := max 2 r + 1) hom P₁ P₂ P₃ h₂ (by linarith [le_max_left 2 r])
    (by linarith [le_max_right 2 r]) continuous_const
  have := h.compactSpace
  convert isCompact_range (continuous_snd.comp continuous_subtypeVal :
    Continuous fun p : {p : Unit × GaugeOrbitSpace P₁ P₂ r //
      p.2 ∈ solutionOrbits P₁ P₂ r hs hLC η₀} ↦ p.val.2) using 1
  ext β
  exact ⟨fun hβ ↦ ⟨⟨((), β), hβ⟩, rfl⟩, by rintro ⟨p, rfl⟩; exact p.property⟩

include hom in
/-- **The projection from the irreducible solutions modulo gauge is proper off the wall**: in the
situation of `TauCeti.SpinCStructure.isProperMap_fst_solutionOrbits`, if no `η l` admits a reducible
solution, then `(l, β) ↦ l` is proper on the pairs with `β` an irreducible orbit of solutions. -/
theorem isProperMap_fst_solutionOrbits_sdiff_reducibleOrbits
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) (hr : r < t + 1)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l))))
    (hwall : ∀ l, η l ∉ s.reducibleWall om) :
    IsProperMap fun p : {p : Λ × GaugeOrbitSpace P₁ P₂ r //
      p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (η p.1) \ reducibleOrbits P₁ P₂ r} ↦ p.val.1 := by
  have h : {p : Λ × GaugeOrbitSpace P₁ P₂ r |
      p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (η p.1) \ reducibleOrbits P₁ P₂ r} =
      {p | p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (η p.1)} := by
    ext p
    exact and_iff_left_of_imp fun hp ↦
      Set.disjoint_left.1 (disjoint_solutionOrbits_reducibleOrbits P₁ P₂ r hom (hwall p.1)) hp
  exact (isProperMap_fst_solutionOrbits hom P₁ P₂ P₃ h₂ ht hr hη).comp
    (Homeomorph.setCongr h).isProperMap

include hom in
/-- **The irreducible solutions modulo gauge over a compact set of parameters off the wall form a
compact set.** The perturbations with parameter outside `K` may lie on the wall. -/
theorem isCompact_setOf_mem_solutionOrbits_sdiff_reducibleOrbits
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) (hr : r < t + 1)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l))))
    {K : Set Λ} (hK : IsCompact K) (hwall : ∀ l ∈ K, η l ∉ s.reducibleWall om) :
    IsCompact {p : Λ × GaugeOrbitSpace P₁ P₂ r | p.1 ∈ K ∧
      p.2 ∈ solutionOrbits P₁ P₂ r hs hLC (η p.1) \ reducibleOrbits P₁ P₂ r} := by
  convert ((isProperMap_fst_solutionOrbits hom P₁ P₂ P₃ h₂ ht hr hη).isCompact_preimage
    hK).image continuous_subtypeVal using 1
  ext p
  constructor
  · exact fun hp ↦ ⟨⟨p, hp.2.1⟩, hp.1, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, q.property, Set.disjoint_left.1
      (disjoint_solutionOrbits_reducibleOrbits P₁ P₂ r hom (hwall _ hq)) q.property⟩

include hom in
/-- **The solutions modulo gauge depend upper semicontinuously on the perturbation.** An open set of
pairs `(l, β)` of a parameter and a gauge orbit which contains the solutions at `l₀` contains the
solutions at all `l` close to `l₀`. -/
theorem eventually_forall_solutionOrbits_mem
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) (hr : r < t + 1)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l))))
    {l₀ : Λ} {U : Set (Λ × GaugeOrbitSpace P₁ P₂ r)} (hU : IsOpen U)
    (h : ∀ β ∈ solutionOrbits P₁ P₂ r hs hLC (η l₀), (l₀, β) ∈ U) :
    ∀ᶠ l in 𝓝 l₀, ∀ β ∈ solutionOrbits P₁ P₂ r hs hLC (η l), (l, β) ∈ U := by
  have hcl := (isProperMap_fst_solutionOrbits hom P₁ P₂ P₃ h₂ ht hr hη).isClosedMap
  refine (hcl.eventually_nhds_fiber (p := fun p ↦ p.val ∈ U) l₀ ?_).mono
    fun l hl β hβ ↦ hl ⟨(l, β), hβ⟩ rfl
  rintro ⟨⟨l, β⟩, hβ⟩ rfl
  exact (hU.preimage continuous_subtypeVal).mem_nhds (h β hβ)

include hom in
/-- **Open conditions on the solutions are open conditions on the perturbation.** Let the self-dual
parts `(η l)⁺` of the perturbations depend continuously on `l` in `H^t`, with `2 < t`, and let `S`
be a gauge-invariant set of smooth configurations which is open in the `H^r` topology, with
`r < t + 1`. Then the parameters `l` for which `S` contains all solutions with perturbation `η l`
form an open set. -/
theorem isOpen_setOf_forall_isSolution_mem
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) (hr : r < t + 1)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l))))
    {S : Set (s.MonopoleConfiguration o hQ b ρ hρ I₀)}
    (hS : ∀ u : C^∞⟮I₀, X; 𝓡 1, Circle⟯, ∀ c ∈ S, u • c ∈ S)
    (hSo : IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹' S)) :
    IsOpen {l | ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
      c.IsSolution hs hLC (η l) → c ∈ S} := by
  refine isOpen_iff_eventually.2 fun l₀ h ↦ ?_
  refine (eventually_forall_solutionOrbits_mem hom P₁ P₂ P₃ h₂ ht hr hη
    ((isOpen_image_gaugeOrbit P₁ P₂ r hSo).preimage continuous_snd) fun β hβ ↦ ?_).mono
      fun l hl c hc ↦ (gaugeOrbit_mem_image_iff P₁ P₂ r hS).1
        (hl _ ((gaugeOrbit_mem_solutionOrbits P₁ P₂ r).2 hc))
  obtain ⟨c, rfl⟩ := gaugeOrbit_surjective P₁ P₂ r β
  exact Set.mem_image_of_mem _ (h c ((gaugeOrbit_mem_solutionOrbits P₁ P₂ r).1 hβ))

include hom in
/-- **Persistence of the solutions with constrained spinor values.** Give the gauge orbits the `H^r`
topology with `2 < r < t + 1`, for `t` as in
`TauCeti.SpinCStructure.isProperMap_fst_solutionOrbits`, and let `U` be an open set of gauge orbits
containing all solutions `(A, ψ)` with perturbation `η l₀` and `ψ (x i) ∈ K i` for all `i`.
Then `U` contains all such solutions with perturbation `η l`, for `l` close to `l₀`. With `U` empty:
if there is no such solution at `l₀`, there is none for `l` close to `l₀`. -/
theorem eventually_solutionOrbits_inter_spinorValueOrbits_subset
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) (hr₂ : 2 < r) (hr : r < t + 1)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l))))
    {J : Type*} (x : J → X) (K : ∀ i, Submodule ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 (x i)))
    {l₀ : Λ} {U : Set (GaugeOrbitSpace P₁ P₂ r)} (hU : IsOpen U)
    (h : solutionOrbits P₁ P₂ r hs hLC (η l₀) ∩ spinorValueOrbits P₁ P₂ r x K ⊆ U) :
    ∀ᶠ l in 𝓝 l₀,
      solutionOrbits P₁ P₂ r hs hLC (η l) ∩ spinorValueOrbits P₁ P₂ r x K ⊆ U := by
  have hn : finrank ℝ (CoordinateSpace n) = 4 := by
    rw [← Fact.out (p := finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)),
      finrank_euclideanSpace_fin]
  have hC := isClosed_spinorValueOrbits P₁ P₂ r (by rw [hn]; norm_num; linarith) x K
  refine (eventually_forall_solutionOrbits_mem hom P₁ P₂ P₃ h₂ ht hr hη
    ((hU.union hC.isOpen_compl).preimage continuous_snd) fun β hβ ↦ ?_).mono fun l hl β hβ ↦
      (hl β hβ.1).resolve_right (not_not_intro hβ.2)
  exact or_iff_not_imp_right.2 fun hK ↦ h ⟨hβ, not_not.1 hK⟩

end TauCeti.SpinCStructure
