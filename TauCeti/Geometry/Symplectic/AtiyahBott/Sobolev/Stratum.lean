/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.FlatModuli.Stabilizer
public import TauCeti.Geometry.Symplectic.AtiyahBott.Sobolev
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.FlatModuli.Tangent
import TauCeti.Geometry.Symplectic.AtiyahBott.Sobolev.Gauge

/-!
# The Atiyah–Bott form on families of flat connections of a fixed stabilizer type

Let `P → Σ` be a principal `G`-bundle over a closed connected oriented surface, `G` compact, `κ` a
symmetric `Ad`-invariant bilinear form on the Lie algebra, and `s > 1`. The Atiyah–Bott form
`Ω(a, b) = ∫_Σ κ(a ∧ b)` is a constant two-form on the affine space of connections `Θ + a` of class
`H^s`. This file proves that its restriction to the flat connections of a fixed stabilizer type
descends to their gauge equivalence classes, in the following sense.

Let `X` be a manifold and `x ↦ Θ + a(x)` a differentiable family of weakly flat connections of class
`H^s` whose classes in the moduli space `TauCeti.AssociatedBundle.sobolevFlatModuli` have constant
stabilizer type. Then the values of `Ω` on the tangent vectors of the family, the two-form `a^* Ω`
on `X`, depend only on the map from `X` to the moduli space, and not on the connections `Θ + a(x)`
which represent it. In particular, let `a : X → H^s` and `b : Y → H^s` be two parametrizations of a
part of a stratum by weakly flat connections, for instance by slices at two different flat
connections, and let `T : X → Y` be a differentiable map with `[Θ + a(x)] = [Θ + b(T x)]`. Then
`T^*(b^* Ω) = a^* Ω`: the changes of charts of the stratum preserve the forms induced by `Ω`.

Gauge transformations act by affine symplectic maps
(`TauCeti.AssociatedBundle.exists_forall_apply_eq_add_and_sobolevAtiyahBottForm_eq`), so two
families with the same classes may be assumed to pass through the same smooth connection `A₀` at a
given point. Their tangent vectors there are closed and differ by exact one-forms
(`TauCeti.AssociatedBundle.exists_sobolevCovariantDerivativeCLM_eq_sub_of_hasMFDerivAt`), and exact
one-forms are orthogonal to closed ones
(`TauCeti.AssociatedBundle.sobolevAtiyahBottForm_sobolevCovariantDerivativeCLM_eq_zero`).

## Main results

* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm_apply_eq_of_hasMFDerivAt`: the Atiyah–Bott form
  takes the same values on the derivatives of two families with the same classes.
* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm_apply_eq_of_hasMFDerivAt_comp`: changes of charts
  of a stratum preserve the form.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006v1, §2.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1.
-/

public section

noncomputable section

open Bundle Filter Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

/-! ### Preliminaries in normed spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {EX : Type*} [NormedAddCommGroup EX]
  [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- An alternating form takes the same value on two pairs of vectors if the differences of
corresponding vectors are orthogonal to the other vectors. -/
private theorem apply_eq_apply_of_apply_sub_eq_zero {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hΩ : ∀ a b, Ω a b = -Ω b a) {u u' w w' : E} (h : Ω (u - u') w = 0) (h' : Ω (w - w') u' = 0) :
    Ω u w = Ω u' w' := by
  rw [hΩ, map_sub, neg_eq_zero, sub_eq_zero] at h'
  rw [map_sub, sub_apply, sub_eq_zero] at h
  exact h.trans h'

/-- The derivative of a family after an affine map. -/
private theorem hasMFDerivAt_comp_of_forall_eq_add {g : E → E} {Lg : E →L[ℝ] E} {c : E}
    (hg : ∀ a, g a = Lg a + c) {f : X → E} {x₀ : X} {L : TangentSpace IX x₀ →L[ℝ] E}
    (hL : HasMFDerivAt IX 𝓘(ℝ, E) f x₀ L) :
    HasMFDerivAt IX 𝓘(ℝ, E) (fun x ↦ g (f x)) x₀ (Lg ∘L L) := by
  obtain rfl : g = fun a ↦ Lg a + c := funext hg
  exact (Lg.hasFDerivAt.add_const c).hasMFDerivAt.comp x₀ hL

end NormedSpace

/-! ### Independence of the representatives -/

variable {ι μ ν : Type*} [Fintype ι] [Fintype μ] [Fintype ν]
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
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition μ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {x₀ : X}
  {a a' : X → weaklyFlatConnections hβ hΘ A B C hs ht}
  {L L' : TangentSpace IX x₀ →L[ℝ] B.sobolevSpace s}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- `sobolevAtiyahBottForm_apply_eq_of_hasMFDerivAt` for two families which pass through the same
smooth flat connection `Θ + η₀` at `x₀`. The derivatives are closed and differ by exact forms. -/
private theorem sobolevAtiyahBottForm_apply_eq_of_eq_ofContMDiffSection [CompactSpace G]
    [PreconnectedSpace M] (hκs : ∀ u v, κ u v = κ v u) (y₀ : ManifoldTotalSpace G P)
    {η₀ : adTensorialForms G P I₀ IG 1}
    (hL : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a x).val) x₀ L)
    (hL' : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a' x).val) x₀ L')
    (h₀ : (a x₀).val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀))
    (h₀' : (a' x₀).val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀))
    (hmk : ∀ᶠ x in 𝓝 x₀,
      (Quotient.mk'' (a x) : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' (a' x))
    (htype : ∀ᶠ x in 𝓝 x₀,
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x)) =
        sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x₀)))
    (v w : TangentSpace IX x₀) :
    sobolevAtiyahBottForm hκ o B hs (L v) (L w) =
      sobolevAtiyahBottForm hκ o B hs (L' v) (L' w) := by
  have hΘ' := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)
  obtain ⟨ρ, hρ⟩ := exists_sobolevCovariantDerivativeCLM_eq_sub_of_hasMFDerivAt hΘ hβ A B C hs ht y₀
    hL hL' h₀ h₀' hmk htype v
  obtain ⟨σ, hσ⟩ := exists_sobolevCovariantDerivativeCLM_eq_sub_of_hasMFDerivAt hΘ hβ A B C hs ht y₀
    hL hL' h₀ h₀' hmk htype w
  have h₁ := sobolevAtiyahBottForm_sobolevCovariantDerivativeCLM_eq_zero hκ o hΘ' A B C hs hκs ht ρ
    (sobolevExteriorCovDerivCLM_apply_eq_zero_of_hasMFDerivAt hΘ hβ A B C hs ht hL h₀ w)
  have h₂ := sobolevAtiyahBottForm_sobolevCovariantDerivativeCLM_eq_zero hκ o hΘ' A B C hs hκs ht σ
    (sobolevExteriorCovDerivCLM_apply_eq_zero_of_hasMFDerivAt hΘ hβ A B C hs ht hL' h₀' v)
  rw [hρ] at h₁
  rw [hσ] at h₂
  exact apply_eq_apply_of_apply_sub_eq_zero (sobolevAtiyahBottForm_swap hκ o B hs hκs) h₁ h₂

/-- A gauge transformation moves a family of weakly flat connections to a family on whose
derivatives the Atiyah–Bott form takes the same values. -/
private theorem exists_hasMFDerivAt_smul (g : sobolevGaugeTransformationGroup hΘ A B hs)
    (hL : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a x).val) x₀ L) :
    ∃ L₁ : TangentSpace IX x₀ →L[ℝ] B.sobolevSpace s,
      HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (g • a x).val) x₀ L₁ ∧ ∀ v w,
        sobolevAtiyahBottForm hκ o B hs (L₁ v) (L₁ w) =
          sobolevAtiyahBottForm hκ o B hs (L v) (L w) := by
  obtain ⟨Lg, hLg, hΩ⟩ := exists_forall_apply_eq_add_and_sobolevAtiyahBottForm_eq hκ o hΘ A B hs
    g.property
  exact ⟨Lg ∘L L, hasMFDerivAt_comp_of_forall_eq_add hLg hL, fun v w ↦ hΩ _ _⟩

/-- Gauge transformations do not change the class of a weakly flat connection. -/
private theorem mk_smul_eq_mk (g : sobolevGaugeTransformationGroup hΘ A B hs)
    (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    (Quotient.mk'' (g • a) : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' a :=
  Quotient.sound' (MulAction.orbitRel_apply.2 (MulAction.mem_orbit a g))

/-- Two weakly flat connections in the same class are moved to one smooth connection by gauge
transformations. -/
private theorem exists_coe_smul_eq_ofContMDiffSection
    {a a' : weaklyFlatConnections hβ hΘ A B C hs ht}
    (h : (Quotient.mk'' a : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' a') :
    ∃ (g g' : sobolevGaugeTransformationGroup hΘ A B hs) (η₀ : adTensorialForms G P I₀ IG 1),
      (g • a).val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀) ∧
        (g' • a').val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀) := by
  obtain ⟨g, -, α, hα⟩ :=
    exists_smul_eq_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht a univ_mem
  obtain ⟨k, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' h)
  have hg := (congrArg Subtype.val hα.symm).trans
    (coe_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α)
  exact ⟨g, g * k, _, hg, (congrArg Subtype.val (mul_smul g k a')).trans hg⟩

/-- **The Atiyah–Bott form on tangent vectors of a stratum does not depend on the representatives.**
Let `a` and `a'` be two families of weakly flat connections of class `H^s`, differentiable at `x₀`,
which have the same classes in the moduli space near `x₀`, of constant stabilizer type. Then the
Atiyah–Bott form takes the same values on their derivatives `L` and `L'` at `x₀`. -/
theorem sobolevAtiyahBottForm_apply_eq_of_hasMFDerivAt [CompactSpace G]
    [PreconnectedSpace M] (hκs : ∀ u v, κ u v = κ v u) (y₀ : ManifoldTotalSpace G P)
    (hL : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a x).val) x₀ L)
    (hL' : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a' x).val) x₀ L')
    (hmk : ∀ᶠ x in 𝓝 x₀,
      (Quotient.mk'' (a x) : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' (a' x))
    (htype : ∀ᶠ x in 𝓝 x₀,
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x)) =
        sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x₀)))
    (v w : TangentSpace IX x₀) :
    sobolevAtiyahBottForm hκ o B hs (L v) (L w) =
      sobolevAtiyahBottForm hκ o B hs (L' v) (L' w) := by
  -- Move both families by gauge transformations so that they pass through one smooth connection.
  obtain ⟨g, g', η₀, h₀, h₀'⟩ :=
    exists_coe_smul_eq_ofContMDiffSection hβ hΘ A B C hs ht hmk.self_of_nhds
  obtain ⟨L₁, hL₁, hΩ⟩ := exists_hasMFDerivAt_smul hκ o hβ hΘ A B C hs ht g hL
  obtain ⟨L₁', hL₁', hΩ'⟩ := exists_hasMFDerivAt_smul hκ o hβ hΘ A B C hs ht g' hL'
  rw [← hΩ, ← hΩ']
  exact sobolevAtiyahBottForm_apply_eq_of_eq_ofContMDiffSection hκ o hβ hΘ A B C hs ht hκs y₀
    hL₁ hL₁' h₀ h₀' (by simpa only [mk_smul_eq_mk] using hmk)
    (by simpa only [mk_smul_eq_mk] using htype) v w

/-- **Changes of charts of a stratum preserve the Atiyah–Bott form.** Let `a : X → H^s` and
`b : Y → H^s` be families of weakly flat connections, and let `T : X → Y` be a map such that `a x`
and `b (T x)` have the same class in the moduli space for `x` near `x₀`, and this class has constant
stabilizer type. Then the pullback by `T` of the two-form induced by `b` on `Y` is the two-form
induced by `a` on `X`, at `x₀`. -/
theorem sobolevAtiyahBottForm_apply_eq_of_hasMFDerivAt_comp [CompactSpace G] [PreconnectedSpace M]
    (hκs : ∀ u v, κ u v = κ v u) (y₀ : ManifoldTotalSpace G P)
    {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
    {b : Y → weaklyFlatConnections hβ hΘ A B C hs ht} {T : X → Y}
    {T' : TangentSpace IX x₀ →L[ℝ] TangentSpace IY (T x₀)}
    {K : TangentSpace IY (T x₀) →L[ℝ] B.sobolevSpace s}
    (hL : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a x).val) x₀ L)
    (hK : HasMFDerivAt IY 𝓘(ℝ, B.sobolevSpace s) (fun y ↦ (b y).val) (T x₀) K)
    (hT : HasMFDerivAt IX IY T x₀ T')
    (hmk : ∀ᶠ x in 𝓝 x₀,
      (Quotient.mk'' (a x) : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' (b (T x)))
    (htype : ∀ᶠ x in 𝓝 x₀,
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x)) =
        sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x₀)))
    (v w : TangentSpace IX x₀) :
    sobolevAtiyahBottForm hκ o B hs (K (T' v)) (K (T' w)) =
      sobolevAtiyahBottForm hκ o B hs (L v) (L w) :=
  (sobolevAtiyahBottForm_apply_eq_of_hasMFDerivAt hκ o hβ hΘ A B C hs ht hκs y₀ hL
    (hK.comp x₀ hT) hmk htype v w).symm

end TauCeti.AssociatedBundle
