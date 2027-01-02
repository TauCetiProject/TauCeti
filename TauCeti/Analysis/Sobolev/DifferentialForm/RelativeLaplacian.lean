/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Core
public import TauCeti.Analysis.Sobolev.DifferentialForm.Adjoint
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

/-!
# The relative Hodge Laplacian on classical forms

On an open subset of a finite-dimensional real inner product space, the relative Hodge
Laplacian is the Laplacian of the minimal exterior derivative complex. For a form of
class `C²` in an intermediate degree, the two boundary conditions are membership of the
form and its classical codifferential in the minimal domains. Subject to these conditions
the operator acts by the negative coefficientwise Laplacian whenever that belongs to `L²`.

This lets one recognize eigenforms, for example mixed sine and cosine modes on a box,
using the scalar Laplacian and the two relative boundary conditions. We combine
`LinearPMap.mem_graph_hodgeLaplacian_iff` with the Hodge star description of the adjoint
of the minimal derivative and the pointwise Euclidean Hodge Laplacian formula.
By `Orientation.hasCore_of_relative_eigenforms`, density of the span in `L²` then gives
a common core for the minimal exterior derivative and its incoming adjoint in the joint
graph norm.

For the vector case of the application to the cube, see Z. Lim, T. Sprekeler and
M. Waurick, *Revisiting Picard's proof of the Picard–Weber–Weck selection theorem*,
Theorem 4.10.
-/

public section

open MeasureTheory TopologicalSpace Module Laplacian TauCeti TauCeti.Covector
open scoped LinearPMap ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Opens V}
  {k l n : ℕ}

private theorem ContDiffOn.hasWeakExtDerivOn_toCovector_iff
    {ω : V → V [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω Ω) {u : V → Covector V k} {v : V → Covector V (k + 1)}
    (hu : u =ᵐ[μ.restrict Ω] fun x ↦ toCovector (ω x)) :
    HasWeakExtDerivOn μ Ω u v ↔ v =ᵐ[μ.restrict Ω] fun x ↦ toCovector (extDeriv ω x) := by
  have h : HasWeakExtDerivOn μ Ω (fun x ↦ toCovector (ω x))
      (fun x ↦ toCovector (extDeriv ω x)) := by
    rw [hasWeakExtDerivOn_iff_hasWeakExtDerivFormOn]
    simpa only [ofCovector_toCovector] using hω.hasWeakExtDerivFormOn_extDeriv (μ := μ)
  exact ⟨fun hv ↦ (hv.congr_ae hu).ae_eq h, fun hv ↦ (h.congr_ae hu.symm).congr_ae_deriv hv.symm⟩

/-- On a `C¹` representative, the minimal differential has its classical value.
The domain condition retains the zero boundary condition. -/
theorem ContDiffOn.mem_graph_weakExtDerivPMap₀_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ω : V → V [⋀^Fin k]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω Ω)
    {u : Lp (Covector V k) p (μ.restrict Ω)} {v : Lp (Covector V (k + 1)) p (μ.restrict Ω)}
    (hu : u =ᵐ[μ.restrict Ω] fun x ↦ toCovector (ω x)) :
    (u, v) ∈ (weakExtDerivPMap₀ μ Ω p k).graph ↔ u ∈ (weakExtDerivPMap₀ μ Ω p k).domain ∧
      v =ᵐ[μ.restrict Ω] fun x ↦ toCovector (extDeriv ω x) := by
  have hval {w : Lp (Covector V (k + 1)) p (μ.restrict Ω)}
      (h : (u, w) ∈ (weakExtDerivPMap₀ μ Ω p k).graph) :=
    (hω.hasWeakExtDerivOn_toCovector_iff hu (v := ⇑w)).mp
      (mem_graph_weakExtDerivPMap_iff.mp (LinearPMap.le_graph_of_le weakExtDerivPMap₀_le h))
  rw [LinearPMap.mem_domain_iff]
  constructor
  · exact fun h ↦ ⟨⟨v, h⟩, hval h⟩
  · rintro ⟨⟨w, hw⟩, hv⟩
    rwa [Lp.ext (hv.trans (hval hw).symm)]

namespace Orientation

variable [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))
  {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} {u : Lp (Covector V (k + 1)) 2 (μ.restrict Ω)}

/-- The adjoint of the minimal differential acts by the classical codifferential on
`C¹` representatives. No boundary condition on the representative is needed. -/
theorem mem_graph_adjoint_weakExtDerivPMap₀_iff_of_contDiffOn (hkl : k + 1 + l = finrank ℝ V)
    (hω : ContDiffOn ℝ 1 ω Ω) (hu : u =ᵐ[μ.restrict Ω] fun x ↦ toCovector (ω x))
    {a : Lp (Covector V k) 2 (μ.restrict Ω)} :
    (u, a) ∈ (weakExtDerivPMap₀ μ Ω 2 k)†.graph ↔
      a =ᵐ[μ.restrict Ω] fun x ↦ toCovector (o.codifferential hkl ω x) := by
  have hstar : ContDiffOn ℝ 1 (fun x ↦ o.formHodgeStar hkl (ω x)) Ω :=
    fun _ hx ↦ (o.contDiffAt_formHodgeStar_comp hkl
      (hω.contDiffAt (Ω.isOpen.mem_nhds hx))).contDiffWithinAt
  have hs : (fun x ↦ o.covectorHodgeStar hkl (u x)) =ᵐ[μ.restrict Ω]
      fun x ↦ toCovector (o.formHodgeStar hkl (ω x)) := by
    filter_upwards [hu] with x hx
    rw [hx, covectorHodgeStar_toCovector]
  rw [o.mem_graph_adjoint_weakExtDerivPMap₀_iff_hasWeakExtDerivOn hkl,
    hstar.hasWeakExtDerivOn_toCovector_iff hs]
  have hk : k + (l + 1) = finrank ℝ V := by omega
  apply Filter.eventually_congr
  filter_upwards with x
  conv_rhs =>
    rw [← (o.covectorHodgeStar hk).injective.eq_iff,
      o.covectorHodgeStar_toCovector hk (o.codifferential hkl ω x),
      o.formHodgeStar_codifferential hkl hk, toCovector_smul]
    rw [← smul_right_inj (by simp : (-1 : ℝ) ^ (k + 1) ≠ 0), smul_smul, ← mul_pow]
    simp

private theorem mem_graph_adjoint_of_extDeriv_iff (hkl : k + 1 + (l + 1) = finrank ℝ V)
    (hω : ContDiffOn ℝ 2 ω Ω)
    {v : Lp (Covector V (k + 1 + 1)) 2 (μ.restrict Ω)}
    {b c : Lp (Covector V (k + 1)) 2 (μ.restrict Ω)}
    (hv : v =ᵐ[μ.restrict Ω] fun x ↦ toCovector (extDeriv ω x))
    (hb : b =ᵐ[μ.restrict Ω] fun x ↦ toCovector (extDeriv (o.codifferential hkl ω) x)) :
    (v, c) ∈ (weakExtDerivPMap₀ μ Ω 2 (k + 1))†.graph ↔
      ⇑(b + c) =ᵐ[μ.restrict Ω] fun x ↦ toCovector (-Δ ω x) := by
  have hkm : k + 1 + 1 + l = finrank ℝ V := by omega
  rw [o.mem_graph_adjoint_weakExtDerivPMap₀_iff_of_contDiffOn hkm
    (contDiffOn_extDeriv hω Ω.isOpen (by norm_num)) hv]
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hb, Lp.coeFn_add b c] with x hx hbx hsum
  have h := o.codifferential_extDeriv_add_extDeriv_codifferential_eq_neg_laplacian hkl hkm
    (hω.contDiffAt (Ω.isOpen.mem_nhds hx))
  rw [hsum, Pi.add_apply, hbx, ← h, toCovector_add, add_comm _ (c x), add_left_inj]

/-- **Relative Hodge Laplacian on classical forms.** In intermediate degree, an `L²` pair
`(u, z)` with `C²` representative `ω` of `u` lies on the graph precisely when `u` and
the classical codifferential `δω` belong to the minimal domains and `z` represents `-Δω`.
Only interior regularity is required, even for unbounded open sets. -/
theorem mem_graph_relativeHodgeLaplacian_iff (hkl : k + 1 + (l + 1) = finrank ℝ V)
    (hω : ContDiffOn ℝ 2 ω Ω)
    (hu : u =ᵐ[μ.restrict Ω] fun x ↦ toCovector (ω x))
    {z : Lp (Covector V (k + 1)) 2 (μ.restrict Ω)} :
    (u, z) ∈ (LinearPMap.hodgeLaplacian (weakExtDerivPMap₀ μ Ω 2 k)
      (weakExtDerivPMap₀ μ Ω 2 (k + 1))).graph ↔
    u ∈ (weakExtDerivPMap₀ μ Ω 2 (k + 1)).domain ∧
      (∃ a ∈ (weakExtDerivPMap₀ μ Ω 2 k).domain,
        ⇑a =ᵐ[μ.restrict Ω] fun x ↦ toCovector (o.codifferential hkl ω x)) ∧
      z =ᵐ[μ.restrict Ω] fun x ↦ toCovector (-Δ ω x) := by
  have h₁ : ContDiffOn ℝ 1 ω Ω := hω.of_le (by norm_num)
  have hδ : ContDiffOn ℝ 1 (o.codifferential hkl ω) Ω := fun _ hx ↦
    (o.contDiffAt_codifferential hkl (hω.contDiffAt (Ω.isOpen.mem_nhds hx))
      (r := 1) (by norm_num)).contDiffWithinAt
  rw [LinearPMap.mem_graph_hodgeLaplacian_iff,
    LinearPMap.adjoint_adjoint (T := weakExtDerivPMap₀ μ Ω 2 k) isClosed_weakExtDerivPMap₀
      (dense_domain_weakExtDerivPMap₀ (by simp))]
  have haiff := fun {a} ↦
    o.mem_graph_adjoint_weakExtDerivPMap₀_iff_of_contDiffOn hkl h₁ hu (a := a)
  constructor
  · rintro ⟨a, b, v, c, hua, hab, huv, hvc, rfl⟩
    have ha := haiff.mp hua
    obtain ⟨hu₀, hv⟩ := (h₁.mem_graph_weakExtDerivPMap₀_iff hu).mp huv
    obtain ⟨ha₀, hb⟩ := (hδ.mem_graph_weakExtDerivPMap₀_iff ha).mp hab
    exact ⟨hu₀, ⟨a, ha₀, ha⟩, (o.mem_graph_adjoint_of_extDeriv_iff hkl hω hv hb).mp hvc⟩
  · rintro ⟨hu₀, ⟨a, ha₀, ha⟩, hz⟩
    obtain ⟨v, huv⟩ := LinearPMap.mem_domain_iff.mp hu₀
    obtain ⟨b, hab⟩ := LinearPMap.mem_domain_iff.mp ha₀
    have hv := ((h₁.mem_graph_weakExtDerivPMap₀_iff hu).mp huv).2
    have hb := ((hδ.mem_graph_weakExtDerivPMap₀_iff ha).mp hab).2
    -- Recover the remaining second derivative in L² from the proposed Laplacian.
    have hsum : b + (z - b) = z := by abel
    refine ⟨a, b, v, z - b, haiff.mpr ha, hab, huv,
      (o.mem_graph_adjoint_of_extDeriv_iff hkl hω hv hb).mpr ?_, hsum⟩
    rwa [hsum]

/-- A total family of classical eigenforms of the negative coefficientwise Laplacian
satisfying the two relative boundary conditions spans a common graph core for the minimal
exterior derivative and the maximal codifferential. For a Hilbert basis, the density
hypothesis is `HilbertBasis.dense_span`. -/
theorem hasCore_of_relative_eigenforms (hkl : k + 1 + (l + 1) = finrank ℝ V)
    {ι : Type*} {v : ι → Lp (Covector V (k + 1)) 2 (μ.restrict Ω)}
    (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤)
    {φ : ι → V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) Ω)
    (hrep : ∀ i, ⇑(v i) =ᵐ[μ.restrict Ω] fun x ↦ toCovector (φ i x))
    (he : ∀ i, ∃ c : ℝ, ∀ᵐ x ∂μ.restrict Ω, -Δ (φ i) x = c • φ i x)
    (hrel : ∀ i, v i ∈ (weakExtDerivPMap₀ μ Ω 2 (k + 1)).domain)
    (hδ : ∀ i, ∃ a ∈ (weakExtDerivPMap₀ μ Ω 2 k).domain,
      ⇑a =ᵐ[μ.restrict Ω] fun x ↦ toCovector (o.codifferential hkl (φ i) x)) :
    ((weakExtDerivPMap₀ μ Ω 2 k)†.withLpProd 2 (weakExtDerivPMap₀ μ Ω 2 (k + 1))).HasCore
      (Submodule.span ℝ (Set.range v)) := by
  refine LinearPMap.hasCore_withLpProd_of_hodgeLaplacian
    (d₀ := weakExtDerivPMap₀ μ Ω 2 k) (d₁ := weakExtDerivPMap₀ μ Ω 2 (k + 1))
    (dense_domain_weakExtDerivPMap₀ (by simp)) isClosed_weakExtDerivPMap₀ hv fun i ↦ ?_
  obtain ⟨c, hc⟩ := he i
  refine ⟨c, (o.mem_graph_relativeHodgeLaplacian_iff hkl (hφ i) (hrep i)).mpr
    ⟨hrel i, hδ i, ?_⟩⟩
  filter_upwards [hc, hrep i, Lp.coeFn_smul c (v i)] with x hx hix hcx
  rw [hcx, Pi.smul_apply, hix, hx, toCovector_smul]

end Orientation
