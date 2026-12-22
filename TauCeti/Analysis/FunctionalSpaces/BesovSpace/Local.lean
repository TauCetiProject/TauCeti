/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SingularSupport
public import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Local
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfBump
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Conjugation
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Besov

/-!
# Local Besov regularity of distributions

Let `T` be a complex distribution on an open subset `Ω` of a finite-dimensional real inner product
space `E`, and let `φ` be the bump function of a Littlewood–Paley partition. This file measures the
regularity of `T` near a point on the inhomogeneous Besov scale `B^s_{p,q}(E)`: `T` is `B^s_{p,q}`
near `x` (`Distribution.IsLocallyMemBesovAt φ s p q T x`) when, for some neighbourhood `U ⊆ Ω` of
`x`, every cut-off distribution `ψ T` with `ψ` a test function supported in `U` lies in
`B^s_{p,q}`. Here `ψ T` is the tempered distribution `Distribution.cutoffTempered T ψ`. For
`p = q = ∞` this is local membership in the Hölder–Zygmund space `𝒞^s = B^s_{∞,∞}`, the scale on
which local Schauder regularity is stated; at positive non-integer orders `k + α` the space `𝒞^s`
is the bounded Hölder space `C^{k,α}` (`TauCeti.BesovSpace.ckHolderSpaceEquiv`).

The notion does not depend on the bump function (`Distribution.IsLocallyMemBesovAt.of_bump`), and
it can be tested with a single cutoff equal to one near `x`
(`Distribution.isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered`), or merely not vanishing
at `x` (`Distribution.isLocallyMemBesovAt_iff_exists_ne_zero_memBesov_cutoffTempered`), since
smooth multipliers preserve the Besov spaces (`TemperedDistribution.MemBesov.smulLeftCLM`). If
`T` is `B^s_{p,q}` near every point of the support of a test function `ψ`, then `ψ T ∈ B^s_{p,q}`
(`Distribution.memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt`). The notion is local: it
is unchanged by restricting `T` to a smaller open set containing `x`
(`Distribution.isLocallyMemBesovAt_restrictCLM_iff`), every distribution is `B^s_{p,q}` near the
points outside its support (`Distribution.isLocallyMemBesovAt_of_notMem_dsupport`), and even near
every point outside its singular support, where its cut-offs are Schwartz functions
(`Distribution.exists_eventually_eq_one_and_cutoffTempered_eq_of_notMem_singularSupport`,
`Distribution.isLocallyMemBesovAt_of_notMem_singularSupport`). Since `B^s_{p,1} ⊆ H^{s,p}`,
it is also `H^{s,p}` near those points
(`Distribution.isLocallyMemSobolevAt_of_notMem_singularSupport`). A tempered distribution in
`B^s_{p,q}` is `B^s_{p,q}` near every point
(`TemperedDistribution.MemBesov.isLocallyMemBesovAt_toDistribution`), and where a smooth function
`g` does not vanish, `g T` is `B^s_{p,q}` exactly where `T` is
(`Distribution.isLocallyMemBesovAt_smulLeftCLM_iff`). A differential operator with smooth
coefficients of order at most `k` maps distributions `B^s_{p,q}` near `x` to distributions
`B^{s - k}_{p,q}` near `x`
(`Distribution.IsLocallyMemBesovAt.sum_smul_smulLeftCLM_iteratedLineDerivOp`), by the Leibniz rule
for cut-off distributions. Since the Littlewood–Paley
blocks commute with complex conjugation, so does local Besov regularity
(`Distribution.isLocallyMemBesovAt_conj_iff`), and the real part of a distribution `B^s_{p,q}` near
`x` is `B^s_{p,q}` near `x` (`Distribution.IsLocallyMemBesovAt.re`). For a regular distribution
the notion does not depend on the add Haar measure defining it
(`Distribution.isLocallyMemBesovAt_ofFun_iff_volume`).

Every distribution has finite order on this scale: for `1 < p ≤ ∞` and `q ≠ 0`, every cut-off
distribution `ψ T` lies in some `B^s_{p,q}` (`Distribution.exists_memBesov_cutoffTempered`). This is
the starting point of elliptic regularity on the Besov scale, whose parametrix argument improves a
distribution already known to lie in some `B^r_{p,q}`. For `1 < p < ∞` it follows from the finite
order of `ψ T` on the Bessel-potential scale `H^{s,p}`
(`Distribution.exists_memSobolev_cutoffTempered_of_one_lt`) and `H^{s,p} ⊆ B^s_{p,∞}`; for
`p = ∞` from the finite `L²` Sobolev order of `ψ T` and the Bernstein embedding
`B^s_{2,∞} ⊆ B^{s - n/2}_{∞,∞}`. Hence, for `1 < p` and `1 ≤ q`, every distribution is
`B^s_{p,q}` near each point of a compact set `K ⊆ Ω` for some `s` depending on `K`
(`Distribution.exists_forall_isLocallyMemBesovAt`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.4.7 (localization of Besov
  spaces).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TemperedDistribution
open scoped ENNReal Topology SchwartzMap Distributions ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} (φ : ContDiffBump (0 : E)) {p q : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- A complex distribution `T` on `Ω` is **`B^s_{p,q}` near `x`**, for the Besov spaces built from
the Littlewood–Paley partition of `φ`, if `x` has a neighbourhood `U ⊆ Ω` such that the cut-off
distribution `ψ T` lies in `B^s_{p,q}` for every test function `ψ` supported in `U`. For
`p = q = ∞` this is membership of `T` in the local Hölder–Zygmund space `𝒞^s_loc` near `x`. -/
def IsLocallyMemBesovAt (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] (T : 𝓓'(Ω, ℂ)) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → (T.cutoffTempered ψ).MemBesov φ s p q

variable {φ} {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x : E}

/-- Unfolds `IsLocallyMemBesovAt` into its neighbourhood and the regularity of the cut-off
distributions. -/
theorem isLocallyMemBesovAt_iff : T.IsLocallyMemBesovAt φ s p q x ↔ ∃ U ∈ 𝓝 x, U ⊆ Ω ∧
    ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → (T.cutoffTempered ψ).MemBesov φ s p q :=
  Iff.rfl

/-- A distribution can only be `B^s_{p,q}` near points of its domain. -/
theorem IsLocallyMemBesovAt.mem (h : T.IsLocallyMemBesovAt φ s p q x) : x ∈ Ω :=
  let ⟨_, hU, hUΩ, _⟩ := h
  hUΩ (mem_of_mem_nhds hU)

/-- **Monotonicity.** Being `B^s_{p,q}` near a point implies being `B^{s'}_{p,q'}` there for
`s' ≤ s` and `q ≤ q'`. -/
theorem IsLocallyMemBesovAt.mono (h : T.IsLocallyMemBesovAt φ s p q x) {s' : ℝ} {q' : ℝ≥0∞}
    (hs : s' ≤ s) (hq : q ≤ q') : T.IsLocallyMemBesovAt φ s' p q' x :=
  exists_mem_nhds_forall_cutoffTempered_mono h fun _ hu ↦ hu.mono hs hq

/-- **Independence of the bump function.** A distribution `B^s_{p,q}` near `x` for the
Littlewood–Paley partition of `φ` is `B^s_{p,q}` near `x` for that of any other bump function. -/
theorem IsLocallyMemBesovAt.of_bump (h : T.IsLocallyMemBesovAt φ s p q x)
    (φ' : ContDiffBump (0 : E)) : T.IsLocallyMemBesovAt φ' s p q x :=
  exists_mem_nhds_forall_cutoffTempered_mono h fun _ hu ↦ hu.of_bump φ'

variable (φ) in
/-- The set of points near which a distribution is `B^s_{p,q}` is open. -/
theorem isOpen_setOf_isLocallyMemBesovAt (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] (T : 𝓓'(Ω, ℂ)) :
    IsOpen {x : E | T.IsLocallyMemBesovAt φ s p q x} :=
  isOpen_setOf_exists_mem_nhds_forall_cutoffTempered _ T

/-- The zero distribution is `B^s_{p,q}` near every point of its domain. -/
@[simp]
theorem isLocallyMemBesovAt_zero_iff :
    (0 : 𝓓'(Ω, ℂ)).IsLocallyMemBesovAt φ s p q x ↔ x ∈ Ω :=
  ⟨IsLocallyMemBesovAt.mem,
    exists_mem_nhds_forall_cutoffTempered_zero (P := (·.MemBesov φ s p q)) MemBesov.zero⟩

/-- A scalar multiple of a distribution `B^s_{p,q}` near `x` is `B^s_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.smul (h : T.IsLocallyMemBesovAt φ s p q x) (c : ℂ) :
    (c • T).IsLocallyMemBesovAt φ s p q x :=
  exists_mem_nhds_forall_cutoffTempered_smul (P := (·.MemBesov φ s p q))
    (fun c _ hu ↦ hu.smul c) h c

/-- A nonzero scalar multiple of `T` is `B^s_{p,q}` near `x` exactly when `T` is. -/
theorem isLocallyMemBesovAt_smul_iff {c : ℂ} (hc : c ≠ 0) :
    (c • T).IsLocallyMemBesovAt φ s p q x ↔ T.IsLocallyMemBesovAt φ s p q x :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- The negative of `T` is `B^s_{p,q}` near `x` exactly when `T` is. -/
@[simp]
theorem isLocallyMemBesovAt_neg_iff :
    (-T).IsLocallyMemBesovAt φ s p q x ↔ T.IsLocallyMemBesovAt φ s p q x := by
  rw [← neg_one_smul ℂ T, isLocallyMemBesovAt_smul_iff (neg_ne_zero.2 one_ne_zero)]

/-- Local `B^s_{p,q}` regularity of a regular distribution does not depend on the add Haar measure
defining it. -/
theorem isLocallyMemBesovAt_ofFun_iff_volume (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℂ} :
    (ofFun Ω f μ ⊤).IsLocallyMemBesovAt φ s p q x ↔
      (ofFun Ω f volume ⊤).IsLocallyMemBesovAt φ s p q x := by
  rw [ofFun_addHaar_eq_smul f μ volume, ← Complex.coe_smul]
  exact isLocallyMemBesovAt_smul_iff <| Complex.ofReal_ne_zero.2 <| NNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'

/-- The sum of two distributions `B^s_{p,q}` near `x` is `B^s_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.add {S : 𝓓'(Ω, ℂ)} (hS : S.IsLocallyMemBesovAt φ s p q x)
    (hT : T.IsLocallyMemBesovAt φ s p q x) : (S + T).IsLocallyMemBesovAt φ s p q x :=
  exists_mem_nhds_forall_cutoffTempered_add (P := (·.MemBesov φ s p q))
    (fun _ _ ↦ MemBesov.add) hS hT

/-- A finite sum of distributions `B^s_{p,q}` near a point `x ∈ Ω` is `B^s_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.sum {ι : Type*} {t : Finset ι} {T : ι → 𝓓'(Ω, ℂ)} (hx : x ∈ Ω)
    (h : ∀ i ∈ t, (T i).IsLocallyMemBesovAt φ s p q x) :
    (∑ i ∈ t, T i).IsLocallyMemBesovAt φ s p q x :=
  Finset.sum_induction _ (fun S : 𝓓'(Ω, ℂ) ↦ S.IsLocallyMemBesovAt φ s p q x) (fun _ _ ↦ .add)
    (isLocallyMemBesovAt_zero_iff.2 hx) h

/-- The difference of two distributions `B^s_{p,q}` near `x` is `B^s_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.sub {S : 𝓓'(Ω, ℂ)} (hS : S.IsLocallyMemBesovAt φ s p q x)
    (hT : T.IsLocallyMemBesovAt φ s p q x) : (S - T).IsLocallyMemBesovAt φ s p q x := by
  rw [sub_eq_add_neg]
  exact hS.add (isLocallyMemBesovAt_neg_iff.2 hT)

/-- The complex conjugate of `T` is `B^s_{p,q}` near `x` exactly when `T` is. -/
@[simp]
theorem isLocallyMemBesovAt_conj_iff :
    (mapCLM Complex.conjCLE.toContinuousLinearMap T).IsLocallyMemBesovAt φ s p q x ↔
      T.IsLocallyMemBesovAt φ s p q x := by
  have hconj {S : 𝓓'(Ω, ℂ)} (h : S.IsLocallyMemBesovAt φ s p q x) :
      (mapCLM Complex.conjCLE.toContinuousLinearMap S).IsLocallyMemBesovAt φ s p q x :=
    exists_mem_nhds_forall_cutoffTempered_mapCLM_conjCLE (P := (·.MemBesov φ s p q))
      (fun _ hu ↦ hu.conjPostcompCLM _) h
  exact ⟨fun h ↦ mapCLM_conj_mapCLM_conj T ▸ hconj h, hconj⟩

/-- The real part of a distribution `B^s_{p,q}` near `x` is `B^s_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.re (h : T.IsLocallyMemBesovAt φ s p q x) :
    (mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) T).IsLocallyMemBesovAt φ s p q x := by
  rw [mapCLM_ofRealCLM_comp_reCLM]
  exact (h.add (isLocallyMemBesovAt_conj_iff.2 h)).smul _

/-- A distribution is `B^s_{p,q}` near every point of `Ω` outside its support. -/
theorem isLocallyMemBesovAt_of_notMem_dsupport (hx : x ∈ Ω) (hxT : x ∉ dsupport T) :
    T.IsLocallyMemBesovAt φ s p q x :=
  exists_mem_nhds_forall_cutoffTempered_of_notMem_dsupport MemBesov.zero hx hxT

/-- At a point of an open subset `Ω' ≤ Ω`, the restriction `T|_{Ω'}` is `B^s_{p,q}` near `x`
exactly when `T` is. -/
theorem isLocallyMemBesovAt_restrictCLM_iff {Ω' : Opens E} (h : Ω' ≤ Ω) (hx : x ∈ Ω') :
    (restrictCLM T : 𝓓'(Ω', ℂ)).IsLocallyMemBesovAt φ s p q x ↔
      T.IsLocallyMemBesovAt φ s p q x :=
  exists_mem_nhds_forall_cutoffTempered_restrictCLM_iff (P := (·.MemBesov φ s p q)) h hx

/-- A smooth multiple `g T` of a distribution `B^s_{p,q}` near `x` is `B^s_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.smulLeftCLM (h : T.IsLocallyMemBesovAt φ s p q x) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    (Distribution.smulLeftCLM Ω ℂ ⊤ g T).IsLocallyMemBesovAt φ s p q x :=
  exists_mem_nhds_forall_cutoffTempered_smulLeftCLM (P := (·.MemBesov φ s p q)) h hg

open LineDeriv in
/-- A derivative `∂_v T` of a distribution `B^s_{p,q}` near `x` is `B^{s - 1}_{p,q}` near `x`, by
the Leibniz rule `φ ∂_v T = ∂_v (φ T) - (∂_v φ) T`. -/
theorem IsLocallyMemBesovAt.lineDerivOp (h : T.IsLocallyMemBesovAt φ s p q x) (v : E) :
    (∂_{v} T).IsLocallyMemBesovAt φ (s - 1) p q x :=
  let ⟨U, hU, hUΩ, hT⟩ := h
  ⟨U, hU, hUΩ, fun ψ hψ ↦ by
    rw [eq_sub_of_add_eq' (lineDerivOp_cutoffTempered T ψ v).symm]
    exact ((hT ψ hψ).lineDerivOp v).sub
      ((hT _ ((TestFunction.tsupport_lineDerivOp_subset ψ v).trans hψ)).mono (by linarith)
        le_rfl)⟩

open LineDeriv in
/-- An iterated derivative `∂^m T` of order `n` of a distribution `B^s_{p,q}` near `x` is
`B^{s - n}_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.iteratedLineDerivOp (h : T.IsLocallyMemBesovAt φ s p q x) {n : ℕ}
    (m : Fin n → E) : (∂^{m} T).IsLocallyMemBesovAt φ (s - n) p q x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, Nat.cast_succ, ← sub_sub]
    exact (ih _).lineDerivOp _

open LineDeriv in
/-- **Differential operators map `B^s_{p,q}` near `x` to `B^{s - k}_{p,q}` near `x`.** If `T` is
`B^s_{p,q}` near `x`, then `P T = ∑ i ∈ t, c i • g i ∂^(m i) T`, with smooth real coefficients and
orders `n i ≤ k`, is `B^{s - k}_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.sum_smul_smulLeftCLM_iteratedLineDerivOp
    (h : T.IsLocallyMemBesovAt φ s p q x) {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) {n : ι → ℕ} (m : ∀ i, Fin (n i) → E) {k : ℕ}
    (hk : ∀ i ∈ t, n i ≤ k) :
    (∑ i ∈ t, c i • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsLocallyMemBesovAt φ
      (s - k) p q x :=
  Finset.sum_induction _ (fun S : 𝓓'(Ω, ℂ) ↦ S.IsLocallyMemBesovAt φ (s - k) p q x)
    (fun _ _ ↦ IsLocallyMemBesovAt.add) (isLocallyMemBesovAt_zero_iff.2 h.mem)
    fun i hi ↦ (((h.iteratedLineDerivOp (m i)).mono (by gcongr; exact hk i hi) le_rfl).smulLeftCLM
      (hg i)).smul (c i)

/-- Multiplying a tempered distribution in `B^s_{p,q}` by a test function keeps it in
`B^s_{p,q}`. -/
theorem _root_.TemperedDistribution.MemBesov.smulLeftCLM_testFunction {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Fact (1 ≤ q)] {u : 𝓢'(E, F)}
    (hu : u.MemBesov φ s p q) (ψ : 𝓓(Ω, ℂ)) :
    (TemperedDistribution.smulLeftCLM F (ψ : E → ℂ) u).MemBesov φ s p q := by
  simpa [TestFunction.coe_toSchwartzMapCLM] using
    hu.smulLeftCLM (g := TestFunction.toSchwartzMapCLM ℂ ψ)
      fun k _ ↦ ⟨_, SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ k⟩

/-- **Testing with one cutoff.** A distribution is `B^s_{p,q}` near `x` exactly when `χ T` lies in
`B^s_{p,q}` for some test function `χ` equal to one near `x`. -/
theorem isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered [Fact (1 ≤ q)] :
    T.IsLocallyMemBesovAt φ s p q x ↔
      ∃ χ : 𝓓(Ω, ℂ), (∀ᶠ y in 𝓝 x, χ y = 1) ∧ (T.cutoffTempered χ).MemBesov φ s p q :=
  exists_mem_nhds_forall_cutoffTempered_iff_exists_eventually_eq_one (P := (·.MemBesov φ s p q))
    fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ

/-- **Testing with one nonvanishing cutoff.** A distribution is `B^s_{p,q}` near `x` exactly when
`χ T` lies in `B^s_{p,q}` for some test function `χ` with `χ x ≠ 0`. -/
theorem isLocallyMemBesovAt_iff_exists_ne_zero_memBesov_cutoffTempered [Fact (1 ≤ q)] :
    T.IsLocallyMemBesovAt φ s p q x ↔
      ∃ χ : 𝓓(Ω, ℂ), χ x ≠ 0 ∧ (T.cutoffTempered χ).MemBesov φ s p q :=
  exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero (P := (·.MemBesov φ s p q))
    fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ

/-- Where a smooth function `g` does not vanish, the smooth multiple `g T` is `B^s_{p,q}` near `x`
exactly when `T` is. -/
theorem isLocallyMemBesovAt_smulLeftCLM_iff [Fact (1 ≤ q)] {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hx : g x ≠ 0) :
    (Distribution.smulLeftCLM Ω ℂ ⊤ g T).IsLocallyMemBesovAt φ s p q x ↔
      T.IsLocallyMemBesovAt φ s p q x :=
  exists_mem_nhds_forall_cutoffTempered_smulLeftCLM_iff (P := (·.MemBesov φ s p q))
    (fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ) hg hx

/-- **Cut-offs at smooth points.** Near a point `x ∈ Ω` outside its singular support, a
distribution is a smooth function `f`, so some test function `χ` equal to one near `x` cuts it off
to the Schwartz function `f χ`: `χ T` is a Schwartz function. -/
theorem exists_eventually_eq_one_and_cutoffTempered_eq_of_notMem_singularSupport (hx : x ∈ Ω)
    (hxT : x ∉ T.singularSupport) :
    ∃ χ : 𝓓(Ω, ℂ), (∀ᶠ y in 𝓝 x, χ y = 1) ∧
      ∃ g : 𝓢(E, ℂ), (g : 𝓢'(E, ℂ)) = T.cutoffTempered χ := by
  obtain ⟨U, hU, hxU, f, hf, hT⟩ := (notMem_singularSupport_iff hx).1 hxT
  obtain ⟨χ, V, hV, hxV, hV1, hχU⟩ :=
    TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (hU.mem_nhds hxU) hx
  -- The cut-off `χ T` is the Schwartz function `f χ`.
  have hg : ContDiff ℝ ∞ fun y ↦ f y * χ y :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right hf χ.contDiff.contDiffOn hU
      hχU
  have hgc : HasCompactSupport fun y ↦ f y * χ y := χ.hasCompactSupport.mul_left
  refine ⟨χ, Filter.eventually_of_mem (hV.mem_nhds hxV) hV1, hgc.toSchwartzMap hg,
    eq_cutoffTempered_of_forall T χ fun ψ χ' _ hχ' ↦ ?_⟩
  have hχ's : tsupport χ' ⊆ U := by
    have : (χ' : E → ℂ) = fun y ↦ χ y * ψ y := funext hχ'
    rw [this]
    exact tsupport_mul_subset_left.trans hχU
  rw [complexPairing_eq_integral (hf.continuousOn.locallyIntegrableOn hU.measurableSet) hT hχ's]
  simp only [SchwartzMap.toTemperedDistributionCLM_apply_apply]
  congr 1
  ext y
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    HasCompactSupport.toSchwartzMap_toFun, smul_eq_mul, hχ']
  ring

/-- **Smooth points.** A distribution is `B^s_{p,q}` near every point of `Ω` outside its singular
support: near such a point it is a smooth function, whose cut-offs are Schwartz functions. -/
theorem isLocallyMemBesovAt_of_notMem_singularSupport [Fact (1 ≤ q)] (hx : x ∈ Ω)
    (hxT : x ∉ T.singularSupport) : T.IsLocallyMemBesovAt φ s p q x :=
  let ⟨χ, hχ, _, hg⟩ :=
    exists_eventually_eq_one_and_cutoffTempered_eq_of_notMem_singularSupport hx hxT
  isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered.2 ⟨χ, hχ, hg ▸
    SchwartzMap.memBesov _ φ s p (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'⟩

/-- **Smooth points on the `H^{s,p}` scale.** A distribution is `H^{s,p}` near every point of `Ω`
outside its singular support. -/
theorem isLocallyMemSobolevAt_of_notMem_singularSupport (hx : x ∈ Ω)
    (hxT : x ∉ T.singularSupport) : T.IsLocallyMemSobolevAt s p x :=
  -- Near such a point `T` is `B^s_{p,1}`, and `B^s_{p,1} ⊆ H^{s,p}`.
  let ⟨U, hU, hUΩ, hT⟩ := isLocallyMemBesovAt_of_notMem_singularSupport (φ := default) (s := s)
    (p := p) (q := 1) hx hxT
  isLocallyMemSobolevAt_iff.2 ⟨U, hU, hUΩ, fun ψ hψ ↦ (hT ψ hψ).memSobolev⟩

/-- A tempered distribution in `B^s_{p,q}` is `B^s_{p,q}` near every point, as a distribution on
`Ω`. -/
theorem _root_.TemperedDistribution.MemBesov.isLocallyMemBesovAt_toDistribution [Fact (1 ≤ q)]
    {u : 𝓢'(E, ℂ)} (hu : u.MemBesov φ s p q) (hx : x ∈ Ω) :
    (toDistribution Ω u).IsLocallyMemBesovAt φ s p q x :=
  exists_mem_nhds_forall_cutoffTempered_toDistribution (P := (·.MemBesov φ s p q))
    (fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ) hu hx

/-- **From local to global regularity.** If `T` is `B^s_{p,q}` near every point of the support of
a test function `χ`, then `χ T ∈ B^s_{p,q}`. -/
theorem memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt {χ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport χ, T.IsLocallyMemBesovAt φ s p q x) :
    (T.cutoffTempered χ).MemBesov φ s p q :=
  cutoffTempered_induction (fun u : 𝓢'(E, ℂ) ↦ u.MemBesov φ s p q) MemBesov.zero
    (fun _ _ ↦ MemBesov.add) fun x hx ↦ (h x hx).imp fun _ hU ↦ ⟨hU.1, hU.2.2⟩

variable (φ) in
/-- **Finite order on the Besov scale.** Let `1 < p ≤ ∞` and `q ≠ 0`. Every cut-off distribution
`χ T` lies in the Besov space `B^s_{p,q}` for some real order `s`. -/
theorem exists_memBesov_cutoffTempered (hp : 1 < p) (hq : q ≠ 0) (T : 𝓓'(Ω, ℂ))
    (χ : 𝓓(Ω, ℂ)) : ∃ s : ℝ, (T.cutoffTempered χ).MemBesov φ s p q := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (T.cutoffTempered χ).MemBesov φ s p ∞ := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · obtain ⟨r, hr⟩ := T.exists_memSobolev_cutoffTempered χ
      exact ⟨_, (hr.memBesov φ).mono_exponent le_top⟩
    · obtain ⟨r, hr⟩ := exists_memSobolev_cutoffTempered_of_one_lt hp hp_top T χ
      exact ⟨r, hr.memBesov φ⟩
  exact ⟨s - 1, hs.of_lt (by linarith) hq⟩

variable (φ) in
/-- **Finite local order on the Besov scale.** Let `1 < p ≤ ∞` and `1 ≤ q`. For every compact set
`K ⊆ Ω`, a distribution `T` on `Ω` is `B^s_{p,q}` near every point of `K` for some real order
`s`. -/
theorem exists_forall_isLocallyMemBesovAt [Fact (1 ≤ q)] (hp : 1 < p) (T : 𝓓'(Ω, ℂ)) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ s : ℝ, ∀ x ∈ K, T.IsLocallyMemBesovAt φ s p q x := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    hK Filter.univ_mem hKΩ
  have hq : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  obtain ⟨s, hs⟩ := exists_memBesov_cutoffTempered φ hp hq T χ
  exact ⟨s, fun x hx ↦ isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered.2
    ⟨χ, eventually_nhdsSet_iff_forall.1 hχ1 x hx, hs⟩⟩

end Distribution
