/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Sobolev.ContinuousW1p.Basic
public import TauCeti.Geometry.Manifold.Instances.CayleySlice
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Sobolev.ContinuousW1p.Quasilinear

/-!
# The universal Cauchy–Riemann section on a domain in the plane

Let `N` be a closed manifold with model vector space `E` and let `Ω` be a bounded open subset of the
plane. In a chart `φ` of `N`, the Cauchy–Riemann equation for a map `φ⁻¹ ∘ u : Ω → N` and an almost
complex structure `J` of `N` is `∂ₛu + J(u) ∂ₜu = 0`, where `J` is read in the chart. This file
treats the left-hand side as a function of both variables: the *universal Cauchy–Riemann section*

`(A, u) ↦ ∂ₛu + A(u) ∂ₜu`

from pairs of a `C^k` tangent endomorphism field `A` of `N`, in the Banach algebra
`TauCeti.EndomorphismField`, and a map `u` in `W^{1,p}(Ω, E) ∩ C⁰(closure Ω, E)`, to `Lᵖ(Ω, E)`.

It is of class `C^k` on the open set of the pairs for which `u` takes values in the chart target,
and its derivative at `(A, u)` is

`(Y, h) ↦ ∂ₛh + A(u) ∂ₜh + (DA(u) h) ∂ₜu + Y(u) ∂ₜu`.

The first three terms are the linearized Cauchy–Riemann operator in the chart and the last one is
the variation of the structure, whose range is studied in
`TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Universal`. The regularity is that of the
structures: differentiating `k` times in `u` uses `k` derivatives of `A`, and the dependence on `A`
is linear.

The almost complex structures form a subset of the Banach algebra. The spaces of tame and of
compatible structures, and their subspaces with prescribed values on a set, are Banach manifolds
whose inclusion is analytic (`TauCeti.IsCayleySlice`), so the section over each of them is `C^k` as
well. Its zeros over an almost complex structure `J` are the weak solutions of the Cauchy–Riemann
equation. For `p > 2` and `k ≥ 1` these are the `J`-holomorphic maps, which are then of class `C^k`.

## Main definitions

* `TauCeti.universalCauchyRiemann`: the section.

## Main results

* `TauCeti.coeFn_universalCauchyRiemann`: it is computed pointwise.
* `TauCeti.contDiffOn_universalCauchyRiemann`: it is `C^k`.
* `TauCeti.coeFn_fderiv_universalCauchyRiemann`: its derivative.
* `TauCeti.contMDiffOn_universalCauchyRiemann_comp`,
  `TauCeti.IsCayleySlice.contMDiffOn_universalCauchyRiemann`: it is `C^k` over a `C^k` family of
  endomorphism fields, and over the Banach manifolds of almost complex structures.
* `TauCeti.universalCauchyRiemann_eq_zero_iff_isWeakCauchyRiemannOn`,
  `TauCeti.universalCauchyRiemann_eq_zero_iff_contMDiffOn`: its zeros.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Sections 3.1 and 3.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open ContinuousMap (extendZero_of_mem)
open scoped Manifold ContDiff ENNReal Topology TauCeti.EndomorphismField

namespace TauCeti

open ContinuousW1p WeakDerivStep

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {k : ℕ}
  {Ω : Opens ℂ} [CompactSpace (closure (Ω : Set ℂ))] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (E) in
/-- The pairing `(A, D) ↦ A (D i)` of the endomorphisms of `E` with the real linear maps
`ℂ → E`. -/
private def applyIPairing : (E →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] E) →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ (ℂ →L[ℝ] E) E E).flip (ContinuousLinearMap.apply ℝ E Complex.I)

private theorem applyIPairing_apply (A : E →L[ℝ] E) (D : ℂ →L[ℝ] E) :
    applyIPairing E A D = A (D Complex.I) := by
  simp [applyIPairing]

/-- An almost complex structure read in a chart is its endomorphism field read in the chart. -/
@[simp]
theorem ContMDiffAlmostComplexStructure.inChart_toEndomorphism {n : ℕ∞}
    (J : ContMDiffAlmostComplexStructure I n N) (x : N) :
    EndomorphismField.inChart J.toEndomorphism x = J.inChart x :=
  funext fun z ↦ by rw [EndomorphismField.inChart_def, J.inChart_def]

variable [FiniteDimensional ℝ E]

/-- **The universal Cauchy–Riemann section** `(A, u) ↦ ∂ₛu + A(u) ∂ₜu` in the chart of `N` at `x₀`,
for a `C^k` tangent endomorphism field `A` of the closed manifold `N` and a map `u` from `Ω` to the
model space, of class `W^{1,p}` and continuous up to the boundary. It is meaningful when `u` takes
values in the chart target. -/
def universalCauchyRiemann (x₀ : N)
    (q : EndomorphismField I (k : ℕ∞) N × ContinuousW1p volume Ω p E) :
    Lp E p (volume.restrict (Ω : Set ℂ)) :=
  (ContinuousLinearMap.apply ℝ E (1 : ℂ)).compLpL p _ (weakFDeriv _ q.2) +
    quasilinear (applyIPairing E)
      (fun r : EndomorphismField I (k : ℕ∞) N × E ↦ r.1.inChart x₀ r.2) q

/-- The part `(A, u) ↦ ∂ₛu` of the universal section, as a continuous linear map. -/
private def dsL (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    P × ContinuousW1p volume Ω p E →L[ℝ] Lp E p (volume.restrict (Ω : Set ℂ)) :=
  (ContinuousLinearMap.apply ℝ E (1 : ℂ)).compLpL p _ ∘L
    weakFDerivL (ContinuousMap.closureToLp volume p ℝ (Ω := Ω) (F := E)) ∘L
      ContinuousLinearMap.snd ℝ P _

private theorem dsL_apply (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (q : P × ContinuousW1p volume Ω p E) :
    dsL P q = (ContinuousLinearMap.apply ℝ E (1 : ℂ)).compLpL p _ (weakFDeriv _ q.2) := by
  simp [dsL]

/-- For coefficients depending on a parameter in a normed space `P`, of class `Cⁿ`, the section
`(a, u) ↦ ∂ₛu + c(a, u) ∂ₜu` is of class `Cⁿ`. -/
private theorem contDiffAt_dsL_add_quasilinear {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {c : P × E → E →L[ℝ] E} {O : Set (P × E)}
    {q : P × ContinuousW1p volume Ω p E} (n : ℕ∞) (hO : IsOpen O) (hc : ContDiffOn ℝ n c O)
    (hq : ∀ z, (q.1, prev _ q.2 z) ∈ O) :
    ContDiffAt ℝ n (fun q ↦ dsL P q + quasilinear (applyIPairing E) c q) q :=
  (dsL (Ω := Ω) (p := p) (E := E) P).contDiff.contDiffAt.add
    (contDiffAt_quasilinear (applyIPairing E) n hO hc hq)

/-- The derivative of `(a, u) ↦ ∂ₛu + c(a, u) ∂ₜu`, for coefficients depending on a parameter in a
normed space `P`. -/
private theorem coeFn_fderiv_dsL_add_quasilinear {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {c : P × E → E →L[ℝ] E} {O : Set (P × E)}
    {q : P × ContinuousW1p volume Ω p E} (hO : IsOpen O) (hc : ContDiffOn ℝ 1 c O)
    (hq : ∀ z, (q.1, prev _ q.2 z) ∈ O) (r : P × ContinuousW1p volume Ω p E) :
    fderiv ℝ (fun q ↦ dsL P q + quasilinear (applyIPairing E) c q) q r
      =ᵐ[volume.restrict (Ω : Set ℂ)] fun z ↦ weakFDeriv _ r.2 z 1 +
        (c (q.1, (prev _ q.2).extendZero z) (weakFDeriv _ r.2 z Complex.I) +
          fderiv ℝ c (q.1, (prev _ q.2).extendZero z) (r.1, (prev _ r.2).extendZero z)
            (weakFDeriv _ q.2 z Complex.I)) := by
  have hQ := (contDiffAt_quasilinear (applyIPairing E) 1 hO hc hq).differentiableAt one_ne_zero
  rw [((dsL P).hasFDerivAt.fun_add hQ.hasFDerivAt).fderiv, add_apply]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p)
      (ContinuousLinearMap.apply ℝ E (1 : ℂ)) (weakFDeriv _ r.2),
    coeFn_fderiv_quasilinear (applyIPairing E) hO hc hq r] with z h₁ h₂
  rw [Pi.add_apply, dsL_apply, h₁, h₂, applyIPairing_apply, applyIPairing_apply,
    ContinuousLinearMap.apply_apply]

variable [CompactSpace N]

private theorem universalCauchyRiemann_eq (x₀ : N) :
    universalCauchyRiemann (I := I) (Ω := Ω) (p := p) (k := k) x₀ = fun q ↦
      dsL (EndomorphismField I (k : ℕ∞) N) q + quasilinear (applyIPairing E)
        (fun r : EndomorphismField I (k : ℕ∞) N × E ↦ r.1.inChart x₀ r.2) q := by
  funext q
  rw [dsL_apply, universalCauchyRiemann]

variable [I.Boundaryless] {x₀ : N} {A : EndomorphismField I (k : ℕ∞) N}
  {u : ContinuousW1p volume Ω p E}

/-- The universal Cauchy–Riemann section sends `(A, u)` to `∂ₛu + A(u) ∂ₜu`, for the weak
derivative of `u`. -/
theorem coeFn_universalCauchyRiemann (hu : u ∈ mapsToSet (extChartAt I x₀).target) :
    universalCauchyRiemann x₀ (A, u) =ᵐ[volume.restrict (Ω : Set ℂ)] fun z ↦
      weakFDeriv _ u z 1 +
        A.inChart x₀ ((prev _ u).extendZero z) (weakFDeriv _ u z Complex.I) := by
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p)
      (ContinuousLinearMap.apply ℝ E (1 : ℂ)) (weakFDeriv _ u),
    coeFn_quasilinear (applyIPairing E) (q := (A, u))
      (EndomorphismField.contDiffOn_uncurry_inChart x₀).continuousOn
      fun z ↦ ⟨mem_univ _, mem_mapsToSet.1 hu z⟩] with z h₁ h₂
  rw [Pi.add_apply, h₁, h₂, applyIPairing_apply, ContinuousLinearMap.apply_apply]

/-- **The universal Cauchy–Riemann section is `C^k`**, jointly in the `C^k` endomorphism field and
the map, at every pair for which the map takes values in the chart target. -/
theorem contDiffAt_universalCauchyRiemann (hu : u ∈ mapsToSet (extChartAt I x₀).target) :
    ContDiffAt ℝ k (universalCauchyRiemann (Ω := Ω) (p := p) (k := k) x₀) (A, u) := by
  rw [universalCauchyRiemann_eq]
  exact contDiffAt_dsL_add_quasilinear (q := (A, u)) k
    (isOpen_univ.prod (isOpen_extChartAt_target x₀))
    (EndomorphismField.contDiffOn_uncurry_inChart x₀) fun z ↦ ⟨mem_univ _, mem_mapsToSet.1 hu z⟩

/-- **The universal Cauchy–Riemann section is `C^k`** on the open set of the pairs of a `C^k`
endomorphism field and a map with values in the chart target. -/
theorem contDiffOn_universalCauchyRiemann (x₀ : N) :
    ContDiffOn ℝ k (universalCauchyRiemann (I := I) (Ω := Ω) (p := p) (k := k) x₀)
      (univ ×ˢ mapsToSet (extChartAt I x₀).target) :=
  fun _ hq ↦ (contDiffAt_universalCauchyRiemann hq.2).contDiffWithinAt

/-- **The derivative of the universal Cauchy–Riemann section**: at `(A, u)` it sends `(Y, h)` to
`∂ₛh + A(u) ∂ₜh + (DA(u) h) ∂ₜu + Y(u) ∂ₜu`. -/
theorem coeFn_fderiv_universalCauchyRiemann (hk : k ≠ 0)
    (hu : u ∈ mapsToSet (extChartAt I x₀).target) (Y : EndomorphismField I (k : ℕ∞) N)
    (h : ContinuousW1p volume Ω p E) :
    fderiv ℝ (universalCauchyRiemann (Ω := Ω) (p := p) (k := k) x₀) (A, u) (Y, h)
      =ᵐ[volume.restrict (Ω : Set ℂ)] fun z ↦
        weakFDeriv _ h z 1 + A.inChart x₀ ((prev _ u).extendZero z) (weakFDeriv _ h z Complex.I) +
          fderiv ℝ (A.inChart x₀) ((prev _ u).extendZero z) ((prev _ h).extendZero z)
            (weakFDeriv _ u z Complex.I) +
          Y.inChart x₀ ((prev _ u).extendZero z) (weakFDeriv _ u z Complex.I) := by
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hc := (EndomorphismField.contDiffOn_uncurry_inChart (I := I) (k := k) x₀).of_le hk1
  rw [universalCauchyRiemann_eq]
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    coeFn_fderiv_dsL_add_quasilinear (q := (A, u)) (isOpen_univ.prod (isOpen_extChartAt_target x₀))
      hc (fun z ↦ ⟨mem_univ _, mem_mapsToSet.1 hu z⟩) (Y, h)] with z hz hz₁
  have hz' : (prev _ u).extendZero z ∈ (extChartAt I x₀).target := by
    rw [extendZero_of_mem _ (subset_closure hz)]
    exact mem_mapsToSet.1 hu _
  rw [hz₁, EndomorphismField.fderiv_uncurry_inChart hk x₀ A Y hz', add_apply]
  abel

/-! ### Families of structures -/

section Family

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]

/-- **The universal Cauchy–Riemann section over a family.** For a `C^k` map `ι` from a manifold `S`,
possibly infinite-dimensional, to the `C^k` endomorphism fields, the section
`(s, u) ↦ ∂ₛu + ι(s)(u) ∂ₜu` is `C^k` where `u` takes values in the chart target. -/
theorem contMDiffOn_universalCauchyRiemann_comp {ι : S → EndomorphismField I (k : ℕ∞) N}
    (hι : ContMDiff I' 𝓘(ℝ, EndomorphismField I (k : ℕ∞) N) k ι) (x₀ : N) :
    ContMDiffOn (I'.prod 𝓘(ℝ, ContinuousW1p volume Ω p E))
      𝓘(ℝ, Lp E p (volume.restrict (Ω : Set ℂ))) k
      (fun q : S × ContinuousW1p volume Ω p E ↦ universalCauchyRiemann x₀ (ι q.1, q.2))
      (univ ×ˢ mapsToSet (extChartAt I x₀).target) :=
  have h := (contDiffOn_universalCauchyRiemann (I := I) (Ω := Ω) (p := p) (k := k) x₀).contMDiffOn
  h.comp ((hι.comp contMDiff_fst).prodMk_space contMDiff_snd).contMDiffOn
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩

/-- **The universal Cauchy–Riemann section over a Banach manifold of almost complex structures.**
Over a Cayley slice in the Banach algebra of `C^k` endomorphism fields, the section is `C^k` where
the map takes values in the chart target. This applies to the `C^k` structures tamed by, or
compatible with, a symplectic form
(`TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_tames`,
`TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_compatible`), and to those with prescribed
values on a set (`TauCeti.IsCayleySlice.restrict_fixedOn`). -/
theorem IsCayleySlice.contMDiffOn_universalCauchyRiemann {T : Type*} [TopologicalSpace T]
    {j : EndomorphismField I (k : ℕ∞) N} {W : Submodule ℝ (EndomorphismField I (k : ℕ∞) N)}
    {ι : T → EndomorphismField I (k : ℕ∞) N} (hι : IsCayleySlice j W ι) (x₀ : N) :
    letI := hι.chartedSpace
    ContMDiffOn (𝓘(ℝ, W).prod 𝓘(ℝ, ContinuousW1p volume Ω p E))
      𝓘(ℝ, Lp E p (volume.restrict (Ω : Set ℂ))) k
      (fun q : T × ContinuousW1p volume Ω p E ↦ universalCauchyRiemann x₀ (ι q.1, q.2))
      (univ ×ˢ mapsToSet (extChartAt I x₀).target) :=
  letI := hι.chartedSpace
  contMDiffOn_universalCauchyRiemann_comp (hι.contMDiff.of_le le_top) x₀

end Family

/-! ### The zeros -/

/-- **The zeros of the universal Cauchy–Riemann section** are the weak solutions of the
Cauchy–Riemann equation. -/
theorem universalCauchyRiemann_eq_zero_iff_isWeakCauchyRiemannOn
    (hu : u ∈ mapsToSet (extChartAt I x₀).target) :
    universalCauchyRiemann x₀ (A, u) = 0 ↔
      IsWeakCauchyRiemannOn p (Ω : Set ℂ) (fun _ ↦ A.inChart x₀) 0 (prev _ u).extendZero := by
  have hae : universalCauchyRiemann x₀ (A, u) = 0 ↔ ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      weakFDeriv _ u z 1 +
        A.inChart x₀ ((prev _ u).extendZero z) (weakFDeriv _ u z Complex.I) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact Filter.eventually_congr <| (coeFn_universalCauchyRiemann hu).mono fun z hz ↦ by
      rw [hz, Pi.zero_apply]
  rw [hae]
  refine ⟨fun h ↦ isWeakCauchyRiemannOn_iff_of_isOpen.2
    ⟨(prev _ u).continuousOn_extendZero.mono subset_closure,
      (ContinuousMap.memLp_extendZero _ _ _).memLpLoc, weakFDeriv _ u, hasWeakFDerivOn u,
      (Lp.memLp _).memLpLoc, h⟩, fun h ↦ h.ae_eq_of_hasWeakFDerivOn_of_isOpen (hasWeakFDerivOn u)⟩

/-- **The zeros of the universal Cauchy–Riemann section over an almost complex structure are the
pseudoholomorphic maps.** Let `p > 2` and `k ≥ 1`, and let `J` be a `C^k` almost complex structure
on `N`. For a map `u` of class `W^{1,p}` with values in the target of the chart `φ` at `x₀`, the
pair `(J, u)` is a zero of the section exactly when `φ⁻¹ ∘ u : Ω → N` is of class `C^k` and its
derivative intertwines multiplication by `i` with `J` at every point of `Ω`. -/
theorem universalCauchyRiemann_eq_zero_iff_contMDiffOn (hp : 2 < p) (hk : k ≠ 0)
    {J : ContMDiffAlmostComplexStructure I (k : ℕ∞) N}
    (hu : u ∈ mapsToSet (extChartAt I x₀).target) :
    universalCauchyRiemann x₀ (J.toEndomorphism, u) = 0 ↔
      ContMDiffOn 𝓘(ℝ, ℂ) I k ((extChartAt I x₀).symm ∘ (prev _ u).extendZero) Ω ∧
        ∀ z ∈ Ω, ∀ w : ℂ,
          mfderiv 𝓘(ℝ, ℂ) I ((extChartAt I x₀).symm ∘ (prev _ u).extendZero) z (Complex.I * w) =
            J ((extChartAt I x₀).symm ((prev _ u).extendZero z))
              (mfderiv 𝓘(ℝ, ℂ) I ((extChartAt I x₀).symm ∘ (prev _ u).extendZero) z w) := by
  set v := (prev _ u).extendZero with hv
  set φ := extChartAt I x₀
  have hvφ : MapsTo v Ω φ.target := fun z hz ↦ by
    rw [hv, extendZero_of_mem _ (subset_closure hz)]
    exact mem_mapsToSet.1 hu _
  have hk0 : ((k : ℕ∞) : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hkle : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I k φ.symm φ.target :=
    (contMDiffOn_extChartAt_symm (n := (∞ : ℕ∞ω)) x₀).of_le hkle
  -- On `Ω`, the map `v` is `φ` composed with the map into `N`.
  have hcomp : EqOn (φ ∘ φ.symm ∘ v) v Ω := fun z hz ↦ φ.right_inv (hvφ hz)
  have hsource (z) (hz : z ∈ (Ω : Set ℂ)) : (φ.symm ∘ v) z ∈ φ.source := φ.map_target (hvφ hz)
  have hreg : ContMDiffOn 𝓘(ℝ, ℂ) I k (φ.symm ∘ v) Ω ↔ ContDiffOn ℝ k v Ω := by
    refine ⟨fun h ↦ contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.congr
      (((contMDiffOn_extChartAt (n := (∞ : ℕ∞ω))).of_le hkle).comp h fun z hz ↦ ?_)
        fun z hz ↦ (hcomp hz).symm), fun h ↦ hsymm.comp h.contMDiffOn hvφ⟩
    rw [← extChartAt_source I]
    exact hsource z hz
  -- For a map of class `C^k` the equation in the chart is the intrinsic one, at each point.
  have hpt (h : ContMDiffOn 𝓘(ℝ, ℂ) I k (φ.symm ∘ v) Ω) (z : ℂ) (hz : z ∈ (Ω : Set ℂ)) :
      fderiv ℝ v z 1 + J.inChart x₀ (v z) (fderiv ℝ v z Complex.I) = 0 ↔ ∀ w : ℂ,
        mfderiv 𝓘(ℝ, ℂ) I (φ.symm ∘ v) z (Complex.I * w) =
          J (φ.symm (v z)) (mfderiv 𝓘(ℝ, ℂ) I (φ.symm ∘ v) z w) := by
    have hg := (h.contMDiffAt (Ω.isOpen.mem_nhds hz)).mdifferentiableAt hk0
    have := J.fderiv_extChartAt_comp_add_eq_zero_iff x₀ hg (hsource z hz)
    rwa [(hcomp.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hz)).fderiv_eq, hcomp hz] at this
  rw [universalCauchyRiemann_eq_zero_iff_isWeakCauchyRiemannOn hu, J.inChart_toEndomorphism]
  constructor
  · intro h
    have hC : ContDiffOn ℝ k v Ω :=
      contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one (ℓ := k) hp (isOpen_extChartAt_target x₀)
        (J.contDiffOn_inChart x₀) hvφ (fun z hz ↦ J.inChart_inChart x₀ (hvφ hz)) h
    refine ⟨hreg.2 hC, fun z hz ↦ (hpt (hreg.2 hC) z hz).1 ?_⟩
    exact (isWeakCauchyRiemannOn_iff_of_contDiffOn (hC.of_le hk1)
      ((J.contDiffOn_inChart x₀).continuousOn.comp hC.continuousOn hvφ) continuousOn_const).1 h z hz
  · rintro ⟨hC, h⟩
    exact isWeakCauchyRiemannOn_of_contDiffOn ((hreg.1 hC).of_le hk1)
      fun z hz ↦ (hpt hC z hz).2 (h z hz)

end TauCeti
