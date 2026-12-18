/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import TauCeti.Analysis.Complex.UnitDisc.ProperExtension
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.TubeChart
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The multiplicity of a positive cohomology assignment along a curve

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a set `Z`
in an almost complex manifold `(Y, J)`. In Taubes's reconstruction of a pseudoholomorphic curve
from the large-parameter limits of Seiberg–Witten solutions, `Z` is the support of the limiting
curve and the integers of `A` are its intersection numbers with discs, counted with the
multiplicities of the components. This file shows that where `Z` is a smooth sheet, read in a
product chart as the zero set of a normal coordinate, `A` is an integer multiple of the
intersection number with that sheet: the multiplicity is a single integer, the integer of one
transverse disc, and it is positive when that disc is pseudoholomorphic.

**The abstract statement.** Suppose that `Z` is the zero set of a continuous function
`ν : Y → ℂ` with values in the unit disc, the normal coordinate, and that a disc `ℓ : 𝔻 → Y` is a
section of `ν`, `ν ∘ ℓ = id`, so that `ℓ` meets `Z` once, at `ℓ 0`. Suppose moreover that `Y`
deforms onto `ℓ` through maps preserving `ν`: a homotopy from the identity of `Y` to
`y ↦ ℓ (ν y)` along which `ν` is constant. Then every disc `σ` with compact `σ⁻¹(Z)` has integer

`A(σ) = n(σ) · A(ℓ)`,

where `n(σ)` is the zero charge of `σ` for `ν` (`ContinuousMap.zeroCharge`), the number of zeros of
`ν ∘ σ` counted with their topological multiplicities
(`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul`). The homotopy carries `σ` to the
disc `ℓ ∘ ν ∘ σ` without moving `σ⁻¹(Z)`. A reparametrization `θ : 𝔻 → 𝔻` with compact zero set
agrees near its zeros with a proper one
(`TauCeti.Complex.UnitDisc.exists_isProperMap_eqOn_preimage_eq`), and additivity over one round
subdisc together with the degree law then gives `A(ℓ ∘ θ) = n(ℓ ∘ θ) · A(ℓ)`
(`TauCeti.PositiveCohomologyAssignment.charge_comp_eq_zeroCharge_mul`). Consequently two
assignments to `Z` agree as soon as they agree on `ℓ`
(`TauCeti.PositiveCohomologyAssignment.eq_of_charge_eq`), and an assignment is `m` times another
when its integer of `ℓ` is `m` times the other's
(`TauCeti.PositiveCohomologyAssignment.eq_smul_of_charge_eq_mul`): near the sheet, the weighted
support is determined by a single integer.

**Product charts.** In a real normed space `F` with an almost complex structure `J`, let
`e : P × ℂ → F` be a chart with source a product `B(p₀, δ) × B(0, ε)` of balls, a tube about the
core `e(B(p₀, δ) × {0})`, and let `Z` meet the target of `e` exactly in the core. Straightening the
base coordinate to `p₀` deforms the target onto the vertical disc `ℓ(w) = e(p₀, ε w)`, keeping the
normal coordinate `(e⁻¹ x).2`. So a disc `σ` in the target of `e` has integer the zero charge of
its normal coordinate times the integer of `ℓ`
(`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul_of_source_eq_prod`). When the
vertical disc is `J`-holomorphic, it is a nonconstant `J`-holomorphic disc meeting `Z`, so its
integer is positive (`TauCeti.PositiveCohomologyAssignment.charge_pos_of_source_eq_prod`).

**Flat pseudoholomorphic curves.** The charts of tubes foliated by pseudoholomorphic normal discs
(`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq`), about the image
of a real-linear map `ι` along which `J` is multiplication by `i`, are such product charts. So an
assignment to a set meeting such a tube exactly in its core counts intersections with the core
with a positive multiplicity
(`TauCeti.PositiveCohomologyAssignment.exists_charge_pos_and_charge_eq_zeroCharge_mul`).
An embedded pseudoholomorphic curve is of this form in coordinates that make it linear with `J`
standard along it.

## Main results

* `TauCeti.PositiveCohomologyAssignment.charge_comp_eq_zeroCharge_mul`: the integer of `ℓ ∘ θ` is
  its zero charge for `ν` times the integer of `ℓ`.
* `TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul`: under a deformation onto `ℓ`
  preserving the normal coordinate, every integer is the zero charge times the integer of `ℓ`.
* `TauCeti.PositiveCohomologyAssignment.eq_of_charge_eq`,
  `TauCeti.PositiveCohomologyAssignment.eq_smul_of_charge_eq_mul`: assignments to `Z` are
  determined by their integer of `ℓ`.
* `TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul_of_source_eq_prod`: the same for
  the discs in a product chart whose core is the trace of `Z`.
* `TauCeti.PositiveCohomologyAssignment.charge_pos_of_source_eq_prod`: when the vertical disc of
  the chart is `J`-holomorphic, its integer is positive.
* `TauCeti.PositiveCohomologyAssignment.exists_charge_pos_and_charge_eq_zeroCharge_mul`:
  a tube about a flat pseudoholomorphic curve on which every assignment supported on the core is
  a positive multiple of the intersection number with the core.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Complex Metric Set Topology
open scoped Complex.UnitDisc Manifold ContDiff
open Complex.UnitDisc TauCeti.Complex.UnitDisc

namespace TauCeti.PositiveCohomologyAssignment

/-! ### Deformation onto a transverse disc -/

section Leaf

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} (A : PositiveCohomologyAssignment J Z)
  {ν : C(Y, ℂ)} {ℓ : C(𝔻, Y)}

/-- The orientation of `𝔻` used for the degree law: the complex orientation of `ℂ`, restricted. -/
private abbrev discOrientation : HomologicalOrientation 𝔻 ℂ 2 :=
  (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe

/-- A disc meeting `Z` only inside the round disc `‖z‖ < s` has the integer of its restriction to
that round disc. -/
private theorem charge_eq_charge_comp_subdisc_zero {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z))
    {s : ℝ} (hs : ‖(0 : ℂ)‖ + s ≤ 1) (hs0 : 0 < s) (hcov : ∀ z, σ z ∈ Z → ‖(z : ℂ)‖ < s)
    (h' : IsCompact ((σ.comp (subdisc 0 s hs hs0)) ⁻¹' Z)) :
    A.charge σ h = A.charge _ h' := by
  rw [A.charge_eq_sum σ h (fun _ : Unit ↦ 0) (fun _ ↦ s) (fun _ ↦ hs) (fun _ ↦ hs0)
    Subsingleton.pairwise (fun z hz ↦ ⟨(), by simpa using hcov z hz⟩) (fun _ ↦ h'),
    Fintype.sum_unique]

/-- The zero charge of a disc whose zeros lie in the round disc `‖z‖ < s` is that of its
restriction to that round disc. -/
private theorem zeroCharge_eq_zeroCharge_comp_subdisc_zero {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (ν ⁻¹' {0}))) {s : ℝ} (hs : ‖(0 : ℂ)‖ + s ≤ 1) (hs0 : 0 < s)
    (hcov : ∀ z, ν (σ z) = 0 → ‖(z : ℂ)‖ < s) :
    ν.zeroCharge σ = ν.zeroCharge (σ.comp (subdisc 0 s hs hs0)) := by
  rw [ContinuousMap.zeroCharge_eq_sum h (fun _ : Unit ↦ 0) (fun _ ↦ s) (fun _ ↦ hs)
    (fun _ ↦ hs0) Subsingleton.pairwise (fun z hz ↦ ⟨(), by simpa using hcov z hz⟩),
    Fintype.sum_unique]

/-- A section `ℓ` of the normal coordinate `ν` meets the zero set of `ν` exactly at the centre of
the disc, so its preimage of that zero set is compact. -/
theorem isCompact_preimage_of_apply_eq (hZ : ∀ y, y ∈ Z ↔ ν y = 0) (hℓ : ∀ w : 𝔻, ν (ℓ w) = w) :
    IsCompact (ℓ ⁻¹' Z) := by
  have : ℓ ⁻¹' Z = {0} := by
    ext w
    simp [hZ, hℓ, Complex.UnitDisc.coe_eq_zero]
  rw [this]
  exact isCompact_singleton

/-- Along a section `ℓ` of `ν`, the zero set of `ν ∘ ℓ ∘ θ` is the zero set of `θ`. -/
private theorem preimage_comp_preimage_zero (hℓ : ∀ w : 𝔻, ν (ℓ w) = w) (θ : C(𝔻, 𝔻)) :
    (ℓ.comp θ) ⁻¹' (ν ⁻¹' {0}) = θ ⁻¹' {0} := by
  ext z
  simp [hℓ, Complex.UnitDisc.coe_eq_zero]

/-- A reparametrization `θ` of a section `ℓ` of `ν` with compact zero set can be replaced by a
proper one without changing the integer of `ℓ ∘ θ` or its zero charge for `ν`: a proper `θ'`
agreeing with `θ` on a round disc containing its zeros (by
`TauCeti.Complex.UnitDisc.exists_isProperMap_eqOn_preimage_eq`) has the same restriction to that
round disc, and both integers are those of the restriction. -/
private theorem exists_isProperMap_charge_comp_eq
    (B : PositiveCohomologyAssignment J (ν ⁻¹' {0})) (hℓ : ∀ w : 𝔻, ν (ℓ w) = w) (θ : C(𝔻, 𝔻))
    (h : IsCompact ((ℓ.comp θ) ⁻¹' (ν ⁻¹' {0}))) :
    ∃ θ' : C(𝔻, 𝔻), IsProperMap θ' ∧ ∃ h' : IsCompact ((ℓ.comp θ') ⁻¹' (ν ⁻¹' {0})),
      B.charge (ℓ.comp θ) h = B.charge (ℓ.comp θ') h' ∧
        ν.zeroCharge (ℓ.comp θ) = ν.zeroCharge (ℓ.comp θ') := by
  have hK : IsCompact (θ ⁻¹' {0}) := preimage_comp_preimage_zero hℓ θ ▸ h
  obtain ⟨s, hs0, hs1, hKs, θ', hθ'p, hθ'θ, hθ'fib⟩ := exists_isProperMap_eqOn_preimage_eq hK
  have hs : ‖(0 : ℂ)‖ + s ≤ 1 := by simpa using hs1.le
  set S := subdisc 0 s hs hs0
  have hpre' : (ℓ.comp θ') ⁻¹' (ν ⁻¹' {0}) = θ ⁻¹' {0} := by
    rw [preimage_comp_preimage_zero hℓ, hθ'fib]
  -- The zeros of `ν ∘ ℓ ∘ θ` and of `ν ∘ ℓ ∘ θ'` lie in the round disc `‖z‖ < s`.
  have hcov {ψ : C(𝔻, 𝔻)} (hψ : (ℓ.comp ψ) ⁻¹' (ν ⁻¹' {0}) = θ ⁻¹' {0}) (z : 𝔻)
      (hz : (ℓ.comp ψ) z ∈ ν ⁻¹' {0}) : ‖(z : ℂ)‖ < s :=
    hKs z (hψ ▸ hz)
  -- The restrictions of `ℓ ∘ θ` and `ℓ ∘ θ'` to the round disc coincide.
  have hSeq : (ℓ.comp θ).comp S = (ℓ.comp θ').comp S := by
    refine ContinuousMap.ext fun z ↦ congrArg ℓ (hθ'θ _ ?_).symm
    rw [coe_subdisc_apply, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact mul_lt_of_lt_one_right hs0 z.norm_lt_one
  have hSc : IsCompact (((ℓ.comp θ).comp S) ⁻¹' (ν ⁻¹' {0})) := by
    rw [ContinuousMap.coe_comp, preimage_comp, preimage_comp_preimage_zero hℓ]
    exact isCompact_subdisc_preimage hK fun z hz ↦ by simpa using (hKs z hz).ne
  refine ⟨θ', hθ'p, hpre' ▸ hK, ?_, ?_⟩
  · rw [B.charge_eq_charge_comp_subdisc_zero h hs hs0
        (hcov (preimage_comp_preimage_zero hℓ θ)) hSc, B.charge_congr hSeq hSc (hSeq ▸ hSc),
      ← B.charge_eq_charge_comp_subdisc_zero (hpre' ▸ hK) hs hs0 (hcov hpre')]
  · rw [zeroCharge_eq_zeroCharge_comp_subdisc_zero h hs hs0
        (hcov (preimage_comp_preimage_zero hℓ θ)), hSeq,
      ← zeroCharge_eq_zeroCharge_comp_subdisc_zero (hpre' ▸ hK) hs hs0 (hcov hpre')]

/-- **Integers along a transverse disc.** Let `Z` be the zero set of `ν : Y → ℂ`, and let
`ℓ : 𝔻 → Y` be a section of `ν`, `ν ∘ ℓ = id`. For every reparametrization `θ : 𝔻 → 𝔻` such that
`ℓ ∘ θ` has compact preimage of `Z`, the integer of `ℓ ∘ θ` is its zero charge for `ν` times the
integer of `ℓ`. -/
theorem charge_comp_eq_zeroCharge_mul (hZ : ∀ y, y ∈ Z ↔ ν y = 0) (hℓ : ∀ w : 𝔻, ν (ℓ w) = w)
    (hℓZ : IsCompact (ℓ ⁻¹' Z)) (θ : C(𝔻, 𝔻)) (h : IsCompact ((ℓ.comp θ) ⁻¹' Z)) :
    A.charge (ℓ.comp θ) h = ν.zeroCharge (ℓ.comp θ) * A.charge ℓ hℓZ := by
  obtain rfl : Z = ν ⁻¹' {0} := Set.ext hZ
  -- Reduce to a proper reparametrization, then apply the degree laws on both sides.
  obtain ⟨θ', hθ'p, h', hA, hν⟩ := A.exists_isProperMap_charge_comp_eq hℓ θ h
  have hν1 : ν.zeroCharge ℓ = 1 := by
    rw [ContinuousMap.zeroCharge_eq_ite_norm_sub_lt (c := 0) (r := 1) (a := 0) one_pos
      fun z ↦ by simp [hℓ]]
    simp
  rw [hA, hν, A.charge_comp discOrientation ℓ hℓZ θ' hθ'p,
    ContinuousMap.zeroCharge_comp discOrientation hℓZ hθ'p, hν1, mul_one]

/-- **The multiplicity of a positive cohomology assignment along a curve.** Let `Z` be the zero
set of a normal coordinate `ν : Y → ℂ` with values in the unit disc, let `ℓ : 𝔻 → Y` be a section
of `ν`, and let `R` be a homotopy from the identity of `Y` to `y ↦ ℓ (ν y)` along which `ν` is
constant. Then the integer of every disc `σ` with compact preimage of `Z` is its zero charge for
`ν`, the number of its intersections with `Z` counted with multiplicity, times the integer of
`ℓ`. -/
theorem charge_eq_zeroCharge_mul (hν : ∀ y, ‖ν y‖ < 1) (hZ : ∀ y, y ∈ Z ↔ ν y = 0)
    (hℓ : ∀ w : 𝔻, ν (ℓ w) = w) (hℓZ : IsCompact (ℓ ⁻¹' Z)) {r : C(Y, Y)}
    (R : (ContinuousMap.id Y).Homotopy r) (hr : ∀ y, r y = ℓ (Complex.UnitDisc.mk (ν y) (hν y)))
    (hR : ∀ t y, ν (R (t, y)) = ν y) (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    A.charge σ h = ν.zeroCharge σ * A.charge ℓ hℓZ := by
  obtain rfl : Z = ν ⁻¹' {0} := Set.ext hZ
  -- The normal coordinate of `σ`, as a reparametrization of the disc.
  set θ : C(𝔻, 𝔻) := ⟨fun z ↦ Complex.UnitDisc.mk (ν (σ z)) (hν _),
    isEmbedding_coe.continuous_iff.2 (by
      simpa [Function.comp_def] using ν.continuous.comp σ.continuous)⟩
  have hrσ : r.comp σ = ℓ.comp θ := ContinuousMap.ext fun z ↦ hr (σ z)
  -- The homotopy `R ∘ σ` from `σ` to `ℓ ∘ θ` does not move `σ⁻¹(Z)`.
  let F := R.compContinuousMap σ
  have hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' (ν ⁻¹' {0})) := by
    have hFZ : (F : unitInterval × 𝔻 → Y) ⁻¹' (ν ⁻¹' {0}) = univ ×ˢ (σ ⁻¹' (ν ⁻¹' {0})) := by
      ext ⟨t, z⟩
      simp [F, hR]
    exact hFZ ▸ isCompact_univ.prod h
  have h₁ : IsCompact ((r.comp σ) ⁻¹' (ν ⁻¹' {0})) := by
    rw [hrσ, preimage_comp_preimage_zero hℓ]
    convert h using 1
    ext z
    simp [θ]
  refine (A.charge_eq_of_homotopy F hF h h₁).trans ?_
  rw [A.charge_congr hrσ h₁ (hrσ ▸ h₁), A.charge_comp_eq_zeroCharge_mul (fun _ ↦ Iff.rfl) hℓ hℓZ θ,
    ← hrσ, ← ν.zeroCharge_eq_of_homotopy F hF, ContinuousMap.id_comp]

/-- **Uniqueness of the weighted support near a curve.** Under the hypotheses of
`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul`, two positive cohomology
assignments to `Z` with the same integer of the transverse disc `ℓ` are equal. -/
theorem eq_of_charge_eq (B : PositiveCohomologyAssignment J Z) (hν : ∀ y, ‖ν y‖ < 1)
    (hZ : ∀ y, y ∈ Z ↔ ν y = 0) (hℓ : ∀ w : 𝔻, ν (ℓ w) = w) (hℓZ : IsCompact (ℓ ⁻¹' Z))
    {r : C(Y, Y)} (R : (ContinuousMap.id Y).Homotopy r)
    (hr : ∀ y, r y = ℓ (Complex.UnitDisc.mk (ν y) (hν y))) (hR : ∀ t y, ν (R (t, y)) = ν y)
    (hAB : A.charge ℓ hℓZ = B.charge ℓ hℓZ) : A = B :=
  ext fun σ h ↦ by
    rw [A.charge_eq_zeroCharge_mul hν hZ hℓ hℓZ R hr hR σ h,
      B.charge_eq_zeroCharge_mul hν hZ hℓ hℓZ R hr hR σ h, hAB]

/-- **Multiplicities near a curve.** Under the hypotheses of
`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul`, if the integer of the transverse
disc `ℓ` for `A` is `m` times that for `B`, then `A = m • B`. -/
theorem eq_smul_of_charge_eq_mul (B : PositiveCohomologyAssignment J Z) (m : ℕ+)
    (hν : ∀ y, ‖ν y‖ < 1) (hZ : ∀ y, y ∈ Z ↔ ν y = 0) (hℓ : ∀ w : 𝔻, ν (ℓ w) = w)
    (hℓZ : IsCompact (ℓ ⁻¹' Z)) {r : C(Y, Y)} (R : (ContinuousMap.id Y).Homotopy r)
    (hr : ∀ y, r y = ℓ (Complex.UnitDisc.mk (ν y) (hν y))) (hR : ∀ t y, ν (R (t, y)) = ν y)
    (hAB : A.charge ℓ hℓZ = m * B.charge ℓ hℓZ) : A = m • B :=
  A.eq_of_charge_eq (m • B) hν hZ hℓ hℓZ R hr hR (by rw [charge_smul, hAB])

end Leaf

/-! ### Product charts -/

section ProductChart

variable {P F : Type*} [NormedAddCommGroup P] [NormedAddCommGroup F]
  {e : OpenPartialHomeomorph (P × ℂ) F} {p₀ : P} {δ ε : ℝ}

/-- The point `(p₀, ε w)` of the vertical disc lies in a product chart source. -/
private theorem mk_mul_mem_source (hδ : 0 < δ) (hε : 0 < ε)
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε) (w : 𝔻) : (p₀, (ε * w : ℂ)) ∈ e.source := by
  rw [hsrc]
  refine ⟨mem_ball_self hδ, ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  exact mul_lt_of_lt_one_right hε w.norm_lt_one

variable [NormedSpace ℝ P]

/-- Moving the base coordinate of a point of a product chart source linearly to `p₀` stays in the
source, since balls are convex. -/
private theorem lineMap_mem_source (hδ : 0 < δ) (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε) {x : F}
    (hx : x ∈ e.target) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • (e.symm x).fst + t • p₀, (e.symm x).snd) ∈ e.source := by
  have hmem : e.symm x ∈ ball p₀ δ ×ˢ ball (0 : ℂ) ε := hsrc ▸ e.map_target hx
  rw [hsrc]
  exact ⟨convex_ball p₀ δ hmem.1 (mem_ball_self hδ) (sub_nonneg.2 ht1) ht0 (by ring), hmem.2⟩

/-- **The straightening of a product chart.** On the target `U` of a chart `e` with source
`B(p₀, δ) × B(0, ε)`, the normal coordinate `ν(x) = (e⁻¹ x).2 / ε` takes values in the unit disc,
the vertical disc `ℓ(w) = e(p₀, ε w)` is a section of it, and moving the base coordinate of
`e⁻¹ x` linearly to `p₀` is a homotopy from the identity of `U` to `x ↦ ℓ(ν x)` along which `ν` is
constant. These are the data of `TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul`. -/
private theorem exists_homotopy_of_source_eq_prod (hδ : 0 < δ) (hε : 0 < ε)
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε) :
    ∃ (ν : C((⟨e.target, e.open_target⟩ : TopologicalSpace.Opens F), ℂ)) (hν : ∀ x, ‖ν x‖ < 1)
      (ℓ : C(𝔻, (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens F)))
      (r : C((⟨e.target, e.open_target⟩ : TopologicalSpace.Opens F),
        (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens F)))
      (R : (ContinuousMap.id _).Homotopy r),
      (∀ x, ν x = (e.symm x).snd / ε) ∧ (∀ w, (ℓ w : F) = e (p₀, ε * w)) ∧
        (∀ w : 𝔻, ν (ℓ w) = w) ∧ (∀ x, r x = ℓ (Complex.UnitDisc.mk (ν x) (hν x))) ∧
        ∀ t x, ν (R (t, x)) = ν x := by
  set U : TopologicalSpace.Opens F := ⟨e.target, e.open_target⟩
  have hmem (x : U) : e.symm x ∈ ball p₀ δ ×ˢ ball (0 : ℂ) ε := hsrc ▸ e.map_target x.prop
  have hmem' (x : U) (t : unitInterval) :=
    lineMap_mem_source hδ hsrc x.prop (t := t) t.prop.1 t.prop.2
  have hmem₀ (x : U) : (p₀, (e.symm x).snd) ∈ e.source := by
    simpa using lineMap_mem_source hδ hsrc x.prop zero_le_one le_rfl
  have hsymm : Continuous fun x : U ↦ e.symm x :=
    e.continuousOn_symm.comp_continuous continuous_subtypeVal fun x ↦ x.prop
  -- The normal coordinate and the vertical disc.
  let ν : C(U, ℂ) := ⟨fun x ↦ (e.symm x).snd / ε, (continuous_snd.comp hsymm).div_const _⟩
  have hν (x : U) : ‖ν x‖ < 1 := by
    have hx := (hmem x).2
    rw [mem_ball_zero_iff] at hx
    simp only [ν, ContinuousMap.coe_mk, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
    exact (div_lt_one hε).2 hx
  let ℓ : C(𝔻, U) := ⟨fun w ↦ ⟨e (p₀, ε * w), e.map_source (mk_mul_mem_source hδ hε hsrc w)⟩,
    (e.continuousOn.comp_continuous (by fun_prop) (mk_mul_mem_source hδ hε hsrc)).subtype_mk _⟩
  -- Straightening the base coordinate to `p₀`.
  let r : C(U, U) := ⟨fun x ↦ ⟨e (p₀, (e.symm x).snd), e.map_source (hmem₀ x)⟩,
    (e.continuousOn.comp_continuous (by fun_prop) hmem₀).subtype_mk _⟩
  have hRc : Continuous fun p : unitInterval × U ↦
      ((1 - (p.fst : ℝ)) • (e.symm p.snd).fst + (p.fst : ℝ) • p₀, (e.symm p.snd).snd) := by
    have := hsymm.comp (continuous_snd (X := unitInterval) (Y := U))
    fun_prop
  let R : (ContinuousMap.id U).Homotopy r :=
    { toFun := fun p : unitInterval × U ↦ ⟨e ((1 - (p.fst : ℝ)) • (e.symm p.snd).fst +
          (p.fst : ℝ) • p₀, (e.symm p.snd).snd), e.map_source (hmem' p.snd p.fst)⟩
      continuous_toFun := (e.continuousOn.comp_continuous hRc
        fun p : unitInterval × U ↦ hmem' p.snd p.fst).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (by simp [e.right_inv x.prop])
      map_one_left := fun x ↦ Subtype.ext (by simp [r]) }
  have hR_apply (t : unitInterval) (x : U) : (R (t, x) : F) =
      e ((1 - (t : ℝ)) • (e.symm x).fst + (t : ℝ) • p₀, (e.symm x).snd) := (rfl)
  refine ⟨ν, hν, ℓ, r, R, fun _ ↦ rfl, fun _ ↦ rfl, fun w ↦ ?_, fun x ↦ Subtype.ext ?_,
    fun t x ↦ ?_⟩
  · simp only [ν, ℓ, ContinuousMap.coe_mk, e.left_inv (mk_mul_mem_source hδ hε hsrc w)]
    field_simp
  · simp only [r, ℓ, ν, ContinuousMap.coe_mk, Complex.UnitDisc.coe_mk]
    congr 2
    field_simp
  · simp only [ν, ContinuousMap.coe_mk]
    rw [hR_apply, e.left_inv (hmem' x t)]

variable [NormedSpace ℝ F] {J : SmoothAlmostComplexStructure 𝓘(ℝ, F) F} {Z : Set F}
  (A : PositiveCohomologyAssignment J Z)

/-- **Integers in a product chart.** Let `e : P × ℂ → F` be a chart whose source is the product
`B(p₀, δ) × B(0, ε)` of balls, and let `Z` meet the target of `e` exactly in the core, the points
of normal coordinate `(e⁻¹ x).2 = 0`. Then a disc `σ` in the target of `e` with compact preimage of
`Z` has integer the zero charge of its normal coordinate `b = (e⁻¹ ∘ σ).2`, the number of its
intersections with the core counted with multiplicity, times the integer of the vertical disc
`ℓ(w) = e(p₀, ε w)`. -/
theorem charge_eq_zeroCharge_mul_of_source_eq_prod (hδ : 0 < δ) (hε : 0 < ε)
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε)
    (hZ : ∀ x ∈ e.target, x ∈ Z ↔ (e.symm x).snd = 0)
    {ℓ : C(𝔻, F)} (hℓ : ∀ w : 𝔻, ℓ w = e (p₀, ε * w)) (hℓZ : IsCompact (ℓ ⁻¹' Z))
    {σ : C(𝔻, F)} (hσ : ∀ z, σ z ∈ e.target) (h : IsCompact (σ ⁻¹' Z)) {b : C(𝔻, ℂ)}
    (hb : ∀ z, b z = (e.symm (σ z)).snd) :
    A.charge σ h = (ContinuousMap.id ℂ).zeroCharge b * A.charge ℓ hℓZ := by
  -- Work in the target `U` of the chart, with the restricted assignment.
  set U : TopologicalSpace.Opens F := ⟨e.target, e.open_target⟩
  obtain ⟨ν, hν, ℓU, r, R, hνe, hℓUe, hℓU, hr, hR⟩ := exists_homotopy_of_source_eq_prod hδ hε hsrc
  have hZU (x : U) : x ∈ (Subtype.val : U → F) ⁻¹' Z ↔ ν x = 0 := by
    simp [hνe, hZ x x.prop, hε.ne']
  have hℓUZ : IsCompact (ℓU ⁻¹' ((Subtype.val : U → F) ⁻¹' Z)) :=
    isCompact_preimage_of_apply_eq hZU hℓU
  -- The disc `σ` read in `U`, and the comparison of the zero charges.
  let σU : C(𝔻, U) := ⟨fun z ↦ ⟨σ z, hσ z⟩, σ.continuous.subtype_mk _⟩
  have hσU : IsCompact (σU ⁻¹' ((Subtype.val : U → F) ⁻¹' Z)) := h
  have hzc : ν.zeroCharge σU = (ContinuousMap.id ℂ).zeroCharge b := by
    let u : C(ℂ, ℂ) := ContinuousMap.const ℂ (ε : ℂ)⁻¹
    have hu (z : 𝔻) : u (b z) ≠ 0 := by simp [u, hε.ne']
    have hcomp : ν.comp σU = (u * ContinuousMap.id ℂ).comp b := by
      ext z
      simp [hνe, σU, u, hb, div_eq_inv_mul]
    rw [← ContinuousMap.id_zeroCharge_comp, hcomp, ContinuousMap.id_zeroCharge_comp,
      ContinuousMap.zeroCharge_mul_left _ hu]
  rw [← A.charge_restrictOpen U (σ' := σU) (fun _ ↦ rfl) hσU h,
    ← A.charge_restrictOpen U (σ' := ℓU) (fun w ↦ (hℓUe w).trans (hℓ w).symm) hℓUZ hℓZ,
    (A.restrictOpen U).charge_eq_zeroCharge_mul hν hZU hℓU hℓUZ R hr hR σU hσU, hzc]

/-- The vertical disc `w ↦ e(p₀, ε w)` of a product chart, differentiable on its source, whose
slice `w ↦ e(p₀, w)` solves the Cauchy–Riemann equation `∂ₜu = J ∂ₛu`, is pseudoholomorphic on
the unit disc. -/
private theorem isPseudoholomorphicOn_vertical (hδ : 0 < δ) (hε : 0 < ε)
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε) (he : DifferentiableOn ℝ e e.source)
    (hCR : ∀ w ∈ ball (0 : ℂ) ε, fderiv ℝ (fun w ↦ e (p₀, w)) w I =
      J.toEndomorphism (e (p₀, w)) (fderiv ℝ (fun w ↦ e (p₀, w)) w 1)) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun w ↦ e (p₀, ε * w)) (ball 0 1) := by
  refine isPseudoholomorphicOn_iff.2 fun z hz ↦ ?_
  have hzs := mk_mul_mem_source hδ hε hsrc (Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz))
  rw [Complex.UnitDisc.coe_mk] at hzs
  set D := fderiv ℝ (fun w ↦ e (p₀, w)) (ε * z)
  -- The vertical slice is differentiable at `ε z`, and so is `w ↦ e (p₀, ε w)` at `z`.
  have hslice : HasFDerivAt (fun w ↦ e (p₀, w)) D (ε * z) :=
    (((he _ hzs).differentiableAt (e.open_source.mem_nhds hzs)).comp _
      ((differentiableAt_const p₀).prodMk differentiableAt_id)).hasFDerivAt
  have hmul : HasFDerivAt (fun w : ℂ ↦ (ε * w : ℂ)) (ε • ContinuousLinearMap.id ℝ ℂ) z := by
    convert (hasFDerivAt_id (𝕜 := ℝ) z).const_smul ε using 1
    ext w
    simp [Complex.real_smul]
  -- The Cauchy–Riemann equation of the slice at `ε z` intertwines `i` with `J`.
  set Jz : F →L[ℝ] F := J.toEndomorphism (e (p₀, ε * z))
  have hsq (v : F) : Jz (Jz v) = -v := congrArg (fun L ↦ L v) (J.square_neg (e (p₀, ε * z)))
  have hlin := ((D : ℂ →ₗ[ℝ] F).forall_apply_I_mul_eq_iff_apply_I_eq (A := (Jz : F →ₗ[ℝ] F))
    hsq).2 (hCR _ (Set.mem_prod.1 (hsrc ▸ hzs)).2)
  refine IsPseudoholomorphicAt.isPseudoholomorphicWithinAt
    (isPseudoholomorphicAt_of_hasMFDerivAt (hasMFDerivAt_iff_hasFDerivAt.2 (hslice.comp z hmul))
      fun (v : ℂ) ↦ ?_)
  have hstd : (AlmostComplexStructure.ofComplexModule ℂ).constSmooth z v = I * v := by
    rw [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.ofComplexModule_apply,
      smul_eq_mul]
  have h1 : (D.comp (ε • ContinuousLinearMap.id ℝ ℂ)) (I * v) = ε • Jz (D v) := by
    simpa using congrArg (ε • ·) (hlin v)
  have h2 : (D.comp (ε • ContinuousLinearMap.id ℝ ℂ)) v = ε • D v := by
    simp
  rw [hstd]
  exact h1.trans ((map_smul Jz ε _).symm.trans (congrArg Jz h2.symm))

/-- **Positivity of the multiplicity.** In a product chart as in
`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul_of_source_eq_prod`, if the chart
is differentiable on its source and its vertical disc `w ↦ e(p₀, w)` is `J`-holomorphic, then the
integer of the vertical disc `ℓ(w) = e(p₀, ε w)` is positive: it is a nonconstant
pseudoholomorphic disc meeting `Z` at `ℓ 0`. -/
theorem charge_pos_of_source_eq_prod (hδ : 0 < δ) (hε : 0 < ε)
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε)
    (hZ : ∀ x ∈ e.target, x ∈ Z ↔ (e.symm x).snd = 0) (he : DifferentiableOn ℝ e e.source)
    (hCR : ∀ w ∈ ball (0 : ℂ) ε, fderiv ℝ (fun w ↦ e (p₀, w)) w I =
      J.toEndomorphism (e (p₀, w)) (fderiv ℝ (fun w ↦ e (p₀, w)) w 1))
    {ℓ : C(𝔻, F)} (hℓ : ∀ w : 𝔻, ℓ w = e (p₀, ε * w)) (hℓZ : IsCompact (ℓ ⁻¹' Z)) :
    0 < A.charge ℓ hℓZ := by
  refine A.charge_pos ℓ hℓZ _ (fun z ↦ (hℓ z).symm)
    (isPseudoholomorphicOn_vertical hδ hε hsrc he hCR) ?_ ⟨0, ?_⟩
  · -- The vertical disc is injective, hence not constant.
    refine ⟨0, Complex.UnitDisc.mk (1 / 2) (by norm_num), fun h ↦ ?_⟩
    rw [hℓ, hℓ] at h
    have := e.injOn (mk_mul_mem_source hδ hε hsrc 0)
      (mk_mul_mem_source hδ hε hsrc (Complex.UnitDisc.mk (1 / 2) (by norm_num))) h
    simp only [Complex.UnitDisc.coe_zero, mul_zero, Complex.UnitDisc.coe_mk, Prod.mk.injEq,
      true_and] at this
    have h0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    exact absurd this.symm (mul_ne_zero h0 (by norm_num))
  · -- The vertical disc meets `Z` at its centre.
    rw [hℓ, hZ _ (e.map_source (mk_mul_mem_source hδ hε hsrc 0)),
      e.left_inv (mk_mul_mem_source hδ hε hsrc 0)]
    simp

end ProductChart

/-! ### Tubes of pseudoholomorphic normal discs -/

section Tube

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, F) F}

/-- **Positive multiplicities along a flat pseudoholomorphic curve.** Let `ι : E → F` be real
linear with `J` equal to multiplication by `i` along `ι` near `p₀`, so that `ι` traces a
`J`-holomorphic curve, and let `ξ₀` be a normal direction as in
`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq`. Then there is a
chart `e` of a tube `B(p₀, δ) × B(0, ε)` about the core `ι(B(p₀, δ))`, `e (p, 0) = ι p`, foliated
by `J`-holomorphic normal discs, with the following property. Every positive cohomology assignment
`A` to a set `Z` meeting the target of `e` exactly in the core gives the vertical disc
`ℓ(w) = e(p₀, ε w)` a positive integer `m`, and gives every disc `σ` in the target of `e` with
compact preimage of `Z` the integer `m` times the zero charge of its normal coordinate
`(e⁻¹ ∘ σ).2`: near the curve, `A` counts intersections with the curve with multiplicity `m`. -/
theorem exists_charge_pos_and_charge_eq_zeroCharge_mul {ι : E →L[ℝ] F}
    {p₀ : E} (hJι : ∀ᶠ p in 𝓝 p₀, ∀ v : F, I • v = J.toEndomorphism (ι p) v) {ξ₀ : F}
    (hξ₀ : ‖ξ₀‖ < 1) {K : NNReal}
    (hK : AntilipschitzWith K (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)))
    (hEF : Module.finrank ℝ (E × ℂ) = Module.finrank ℝ F) :
    ∃ δ > 0, ∃ ε > 0, ∃ e : OpenPartialHomeomorph (E × ℂ) F,
      e.source = ball p₀ δ ×ˢ ball 0 ε ∧ (∀ p ∈ ball p₀ δ, e (p, 0) = ι p) ∧
      ∀ {Z : Set F} (A : PositiveCohomologyAssignment J Z),
        (∀ x ∈ e.target, x ∈ Z ↔ (e.symm x).snd = 0) →
        ∀ {ℓ : C(𝔻, F)}, (∀ w : 𝔻, ℓ w = e (p₀, ε * w)) → ∀ hℓZ : IsCompact (ℓ ⁻¹' Z),
          0 < A.charge ℓ hℓZ ∧
            ∀ {σ : C(𝔻, F)}, (∀ z, σ z ∈ e.target) → ∀ (h : IsCompact (σ ⁻¹' Z))
              {b : C(𝔻, ℂ)}, (∀ z, b z = (e.symm (σ z)).snd) →
                A.charge σ h = (ContinuousMap.id ℂ).zeroCharge b * A.charge ℓ hℓZ := by
  obtain ⟨δ, hδ, ε, hε, e, hsrc, hC1, -, hzero, hdisc, -⟩ :=
    exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq
      (J := fun x ↦ J.toEndomorphism x) (J.contDiff_toEndomorphism.contDiffAt.of_le (by simp))
      (hJι.mono fun _ hp v ↦ (hp v).symm)
      (Filter.Eventually.of_forall fun x v ↦ congrArg (fun L ↦ L v) (J.square_neg x)) hξ₀
      hK hEF
  refine ⟨δ, hδ, ε, hε, e, hsrc, fun p hp ↦ (hzero p hp).1, fun A hZ ℓ hℓ hℓZ ↦
    ⟨A.charge_pos_of_source_eq_prod hδ hε hsrc hZ (hC1.differentiableOn one_ne_zero)
      (fun w hw ↦ ?_) hℓ hℓZ, fun hσ h _ hb ↦
        A.charge_eq_zeroCharge_mul_of_source_eq_prod hδ hε hsrc hZ hℓ hℓZ hσ h hb⟩⟩
  -- Apply `J` to the Cauchy–Riemann equation `∂ₛu + J ∂ₜu = 0` of the vertical disc.
  obtain ⟨hsq, hCR⟩ := hdisc (p₀, w) (hsrc ▸ ⟨mem_ball_self hδ, hw⟩)
  let Jw : F →L[ℝ] F := J.toEndomorphism (e (p₀, w))
  have h := congrArg Jw hCR
  rw [map_add, hsq, map_zero] at h
  exact (add_neg_eq_zero.1 h).symm

end Tube

end TauCeti.PositiveCohomologyAssignment
