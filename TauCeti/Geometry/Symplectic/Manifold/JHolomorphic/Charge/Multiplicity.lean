/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Complex.UnitDisc.ProperExtension
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.TubeChart
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.OpenPartialHomeomorph.Graph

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

**Product charts.** In an almost complex manifold `(Y, J)`, let `e : P × ℂ → Y` be a chart
with source a product `B(p₀, δ) × B(0, ε)` of balls, a tube about the core
`e(B(p₀, δ) × {0})`, and let `Z` meet the target of `e` exactly in the core. Straightening the
base coordinate to `p₀` deforms the target onto the vertical disc `ℓ(w) = e(p₀, ε w)`, keeping the
normal coordinate `(e⁻¹ x).2`. So a disc `σ` in the target of `e` has integer the zero charge of
its normal coordinate times the integer of `ℓ`
(`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul_of_source_eq_prod`). When the
vertical disc is `J`-holomorphic, it is a nonconstant `J`-holomorphic disc meeting `Z`, so its
integer is positive (`TauCeti.PositiveCohomologyAssignment.charge_pos_of_source_eq_prod`, for
charts into a real normed space `F`, where the derivatives are taken).

**Sheet charts.** A **sheet chart** of `Z` (`TauCeti.IsSheetChart`) bundles these hypotheses: a
chart with source `B(p₀, δ) × B(0, ε)` whose inverse flattens `Z` onto the core. Its normal discs
`w ↦ e (p, η w)`, over points `p` of the base and for `0 < η ≤ ε` (`TauCeti.IsSheetChart.disc`),
all have the integer of the normal disc `w ↦ e (p₀, ε w)` (`TauCeti.IsSheetChart.charge_disc`), and
every disc in the target has an integer multiple of it
(`TauCeti.IsSheetChart.exists_forall_charge_eq_mul`). About every point of `Z` in its target, a
sheet chart shrinks into any neighbourhood (`TauCeti.IsSheetChart.exists_target_subset`). Each
point where a `J`-holomorphic disc meets `Z` in the target contributes a positive multiple of the
integer of the normal disc, so these integers bound the number of intersections
(`TauCeti.IsSheetChart.card_mul_charge_normalDisc_le_charge`). A set that is the graph of a
continuous function in some chart has a sheet chart
(`TauCeti.exists_isSheetChart_of_eventually_mem_iff`).

**Images of linear maps along which `J` is standard.** The charts of tubes foliated by
pseudoholomorphic normal discs
(`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq`), about the image
of a real-linear map `ι` along which `J` is multiplication by `i`, are such product charts. So an
assignment to a set meeting such a tube exactly in its core counts intersections with the core
with a positive multiplicity
(`TauCeti.PositiveCohomologyAssignment.exists_charge_pos_and_charge_eq_zeroCharge_mul`).
The hypotheses constrain `J` only at the points of the image of `ι`; they do not ask the range of
`ι` to be a complex subspace. When it is, the image is a flat `J`-holomorphic curve, and an
embedded pseudoholomorphic curve is of this form in coordinates that make it linear with `J`
standard along it.

## Main definitions

* `TauCeti.IsSheetChart e Z p₀ δ ε`: `e` is a chart on a product of balls in which `Z` is the core.
* `TauCeti.IsSheetChart.disc`, `TauCeti.IsSheetChart.normalDisc`: the discs normal to the core, and
  the one over the centre of the core.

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
* `TauCeti.IsSheetChart.exists_forall_charge_eq_mul`, `TauCeti.IsSheetChart.charge_disc`: the
  same in the language of sheet charts; all normal discs have the integer of the normal disc.
* `TauCeti.IsSheetChart.card_mul_charge_normalDisc_le_charge`: the charge of a `J`-holomorphic disc
  is at least the number of its intersections with a sheet times the charge of a normal disc.
* `TauCeti.IsSheetChart.exists_target_subset`: sheet charts shrink about points of `Z`.
* `TauCeti.exists_isSheetChart_of_eventually_mem_iff`: a continuous graph has a sheet chart.
* `TauCeti.PositiveCohomologyAssignment.charge_pos_of_source_eq_prod`: when the vertical disc of
  the chart is `J`-holomorphic, its integer is positive.
* `TauCeti.PositiveCohomologyAssignment.exists_charge_pos_and_charge_eq_zeroCharge_mul`:
  a tube about the image of a real-linear map `ι`, along which `J` is standard, on which every
  assignment supported on the core is a positive multiple of the intersection number with the
  core.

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

/-- A reparametrization `θ` of a section `ℓ` of `ν` with compact zero set can be replaced by a
proper one without changing the integer of `ℓ ∘ θ` or its zero charge for `ν`: a proper `θ'`
agreeing with `θ` on a round disc containing its zeros (by
`TauCeti.Complex.UnitDisc.exists_isProperMap_eqOn_preimage_eq`) has the same restriction to that
round disc, both integers are those of the restriction, and the zero charges agree by
`ContinuousMap.zeroCharge_congr`. -/
private theorem exists_isProperMap_charge_comp_eq
    (B : PositiveCohomologyAssignment J (ν ⁻¹' {0})) (hℓ : ∀ w : 𝔻, ν (ℓ w) = w) (θ : C(𝔻, 𝔻))
    (h : IsCompact ((ℓ.comp θ) ⁻¹' (ν ⁻¹' {0}))) :
    ∃ θ' : C(𝔻, 𝔻), IsProperMap θ' ∧ ∃ h' : IsCompact ((ℓ.comp θ') ⁻¹' (ν ⁻¹' {0})),
      B.charge (ℓ.comp θ) h = B.charge (ℓ.comp θ') h' ∧
        ν.zeroCharge (ℓ.comp θ) = ν.zeroCharge (ℓ.comp θ') := by
  have hpre := ContinuousMap.preimage_comp_preimage_zero_of_apply_eq_coe hℓ
  have hK : IsCompact (θ ⁻¹' {0}) := hpre θ ▸ h
  obtain ⟨s, hs0, hs1, hKs, θ', hθ'p, hθ'θ, hθ'fib⟩ := exists_isProperMap_eqOn_preimage_eq hK
  have hs : ‖(0 : ℂ)‖ + s ≤ 1 := by simpa using hs1.le
  set S := subdisc 0 s hs hs0
  have hpre' : (ℓ.comp θ') ⁻¹' (ν ⁻¹' {0}) = θ ⁻¹' {0} := by
    rw [hpre, hθ'fib]
  -- The zeros of `ν ∘ ℓ ∘ θ` and of `ν ∘ ℓ ∘ θ'` lie in the round disc `‖z‖ < s`.
  have hcov {ψ : C(𝔻, 𝔻)} (hψ : (ℓ.comp ψ) ⁻¹' (ν ⁻¹' {0}) = θ ⁻¹' {0}) (z : 𝔻)
      (hz : (ℓ.comp ψ) z ∈ ν ⁻¹' {0}) : (z : ℂ) ∈ ball 0 s :=
    mem_ball_zero_iff.2 (hKs z (hψ ▸ hz))
  -- The restrictions of `ℓ ∘ θ` and `ℓ ∘ θ'` to the round disc coincide.
  have hSeq : (ℓ.comp θ).comp S = (ℓ.comp θ').comp S := by
    refine ContinuousMap.ext fun z ↦ congrArg ℓ (hθ'θ _ ?_).symm
    exact mem_ball_zero_iff.1 (mem_range_subdisc.1 ⟨z, rfl⟩)
  have hSc : IsCompact (((ℓ.comp θ).comp S) ⁻¹' (ν ⁻¹' {0})) := by
    rw [ContinuousMap.coe_comp, preimage_comp, hpre]
    exact isCompact_subdisc_preimage hK fun z hz ↦ by simpa using (hKs z hz).ne
  refine ⟨θ', hθ'p, hpre' ▸ hK, ?_, ?_⟩
  · rw [B.charge_eq_charge_comp_subdisc h hs hs0 (hcov (hpre θ)) hSc,
      B.charge_congr hSeq hSc (hSeq ▸ hSc),
      ← B.charge_eq_charge_comp_subdisc (hpre' ▸ hK) hs hs0 (hcov hpre')]
  · exact ν.zeroCharge_congr (isOpen_setOf_norm_lt s) (fun z hz ↦ congrArg ℓ (hθ'θ z hz).symm)
      (fun z hz ↦ mem_ball_zero_iff.1 (hcov (hpre θ) z hz))
      fun z hz ↦ mem_ball_zero_iff.1 (hcov hpre' z hz)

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
    rw [hrσ, ContinuousMap.preimage_comp_preimage_zero_of_apply_eq_coe hℓ]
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

variable {P Y : Type*} [NormedAddCommGroup P] [TopologicalSpace Y]
  {e : OpenPartialHomeomorph (P × ℂ) Y} {p₀ : P} {δ ε : ℝ}

/-- The point `(p, η w)` lies in a product chart source `B(p₀, δ) × B(0, ε)`, for `p` in the base
and `0 < η ≤ ε`. -/
theorem _root_.TauCeti.mk_mul_mem_source_of_source_eq_prod
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε) {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ} (hη : 0 < η)
    (hηε : η ≤ ε) (w : 𝔻) : (p, (η * w : ℂ)) ∈ e.source :=
  hsrc ▸ ⟨hp, ball_subset_ball hηε (Complex.UnitDisc.ofReal_mul_coe_mem_ball hη w)⟩

variable [NormedSpace ℝ P]

/-- Moving the base coordinate of a point of a product chart source linearly to `p₀` stays in the
source, since balls are convex. -/
private theorem lineMap_mem_source (hδ : 0 < δ) (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε) {x : Y}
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
    ∃ (ν : C((⟨e.target, e.open_target⟩ : TopologicalSpace.Opens Y), ℂ)) (hν : ∀ x, ‖ν x‖ < 1)
      (ℓ : C(𝔻, (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens Y)))
      (r : C((⟨e.target, e.open_target⟩ : TopologicalSpace.Opens Y),
        (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens Y)))
      (R : (ContinuousMap.id _).Homotopy r),
      (∀ x, ν x = (e.symm x).snd / ε) ∧ (∀ w, (ℓ w : Y) = e (p₀, ε * w)) ∧
        (∀ w : 𝔻, ν (ℓ w) = w) ∧ (∀ x, r x = ℓ (Complex.UnitDisc.mk (ν x) (hν x))) ∧
        ∀ t x, ν (R (t, x)) = ν x := by
  set U : TopologicalSpace.Opens Y := ⟨e.target, e.open_target⟩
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
  have hvert (w : 𝔻) : (p₀, (ε * w : ℂ)) ∈ e.source :=
    hsrc ▸ Complex.UnitDisc.mk_mul_coe_mem_ball_prod_ball p₀ hδ hε w
  let ℓ : C(𝔻, U) := ⟨fun w ↦ ⟨e (p₀, ε * w), e.map_source (hvert w)⟩,
    (e.continuousOn.comp_continuous (by fun_prop) hvert).subtype_mk _⟩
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
  have hR_apply (t : unitInterval) (x : U) : (R (t, x) : Y) =
      e ((1 - (t : ℝ)) • (e.symm x).fst + (t : ℝ) • p₀, (e.symm x).snd) := (rfl)
  refine ⟨ν, hν, ℓ, r, R, fun _ ↦ rfl, fun _ ↦ rfl, fun w ↦ ?_, fun x ↦ Subtype.ext ?_,
    fun t x ↦ ?_⟩
  · simp only [ν, ℓ, ContinuousMap.coe_mk, e.left_inv (hvert w)]
    field_simp
  · simp only [r, ℓ, ν, ContinuousMap.coe_mk, Complex.UnitDisc.coe_mk]
    congr 2
    field_simp
  · simp only [ν, ContinuousMap.coe_mk]
    rw [hR_apply, e.left_inv (hmem' x t)]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} (A : PositiveCohomologyAssignment J Z)

/-- **Integers in a product chart.** Let `e : P × ℂ → Y` be a chart whose source is the product
`B(p₀, δ) × B(0, ε)` of balls, and let `Z` meet the target of `e` exactly in the core, the points
of normal coordinate `(e⁻¹ x).2 = 0`. Then a disc `σ` in the target of `e` with compact preimage of
`Z` has integer the zero charge of its normal coordinate `b = (e⁻¹ ∘ σ).2`, the number of its
intersections with the core counted with multiplicity, times the integer of the vertical disc
`ℓ(w) = e(p₀, ε w)`. -/
theorem charge_eq_zeroCharge_mul_of_source_eq_prod (hδ : 0 < δ) (hε : 0 < ε)
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε)
    (hZ : ∀ x ∈ e.target, x ∈ Z ↔ (e.symm x).snd = 0)
    {ℓ : C(𝔻, Y)} (hℓ : ∀ w : 𝔻, ℓ w = e (p₀, ε * w)) (hℓZ : IsCompact (ℓ ⁻¹' Z))
    {σ : C(𝔻, Y)} (hσ : ∀ z, σ z ∈ e.target) (h : IsCompact (σ ⁻¹' Z)) {b : C(𝔻, ℂ)}
    (hb : ∀ z, b z = (e.symm (σ z)).snd) :
    A.charge σ h = (ContinuousMap.id ℂ).zeroCharge b * A.charge ℓ hℓZ := by
  -- Work in the target `U` of the chart, with the restricted assignment.
  set U : TopologicalSpace.Opens Y := ⟨e.target, e.open_target⟩
  obtain ⟨ν, hν, ℓU, r, R, hνe, hℓUe, hℓU, hr, hR⟩ := exists_homotopy_of_source_eq_prod hδ hε hsrc
  have hZU (x : U) : x ∈ (Subtype.val : U → Y) ⁻¹' Z ↔ ν x = 0 := by
    simp [hνe, hZ x x.prop, hε.ne']
  have hℓUZ : IsCompact (ℓU ⁻¹' ((Subtype.val : U → Y) ⁻¹' Z)) :=
    ContinuousMap.isCompact_preimage_of_apply_eq_coe hZU hℓU
  -- The disc `σ` read in `U`, and the comparison of the zero charges.
  let σU : C(𝔻, U) := ⟨fun z ↦ ⟨σ z, hσ z⟩, σ.continuous.subtype_mk _⟩
  have hσU : IsCompact (σU ⁻¹' ((Subtype.val : U → Y) ⁻¹' Z)) := by
    rwa [← preimage_comp]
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

end ProductChart

end TauCeti.PositiveCohomologyAssignment

/-! ### Sheet charts -/

namespace TauCeti

section SheetChart

open Filter

variable {Y : Type*} [TopologicalSpace Y]

/-- A chart `e : P × ℂ → Y` is a **sheet chart** of `Z ⊆ Y` if its source is a product
`B(p₀, δ) × B(0, ε)` of balls and its inverse flattens `Z` onto the core `P × {0}`: `Z` meets the
target of `e` exactly in the points of normal coordinate `(e⁻¹ x).2 = 0`. So `Z` is a topological
submanifold of codimension two in the target of `e`. These are the hypotheses of
`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul_of_source_eq_prod`. -/
structure IsSheetChart {P : Type*} [NormedAddCommGroup P] (e : OpenPartialHomeomorph (P × ℂ) Y)
    (Z : Set Y) (p₀ : P) (δ ε : ℝ) : Prop where
  /-- The radius of the base is positive. -/
  base_pos : 0 < δ
  /-- The radius of the fiber is positive. -/
  fiber_pos : 0 < ε
  /-- The source is the product of the base and the fiber. -/
  source_eq : e.source = ball p₀ δ ×ˢ ball 0 ε
  /-- The inverse chart flattens `Z` onto the core. -/
  isSliceChart : IsSliceChart e.symm ((univ : Set P) ×ˢ ({0} : Set ℂ)) Z

/-- **Restricting a flattening chart to a product of balls.** If a chart `e : P × ℂ → Y` is defined
on `B(p, δ) × B(0, ε)` and there meets `Z` exactly in the points of normal coordinate `0`, then its
restriction to that product is a sheet chart of `Z`, and `e (p, 0)` lies in its target. -/
private theorem isSheetChart_restrOpen {P : Type*} [NormedAddCommGroup P]
    {e : OpenPartialHomeomorph (P × ℂ) Y} {Z : Set Y} {p : P} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hsub : ball p δ ×ˢ ball 0 ε ⊆ e.source)
    (hZ : ∀ q ∈ ball p δ ×ˢ ball 0 ε, e q ∈ Z ↔ q.2 = 0) :
    IsSheetChart (e.restrOpen (ball p δ ×ˢ ball 0 ε) (isOpen_ball.prod isOpen_ball)) Z p δ ε ∧
      e (p, 0) ∈ (e.restrOpen (ball p δ ×ˢ ball 0 ε) (isOpen_ball.prod isOpen_ball)).target := by
  set e' := e.restrOpen (ball p δ ×ˢ ball 0 ε) (isOpen_ball.prod isOpen_ball)
  have he' : ⇑e' = e := e.coe_restrOpen _
  have hsrc : e'.source = ball p δ ×ˢ ball 0 ε :=
    (e.restrOpen_source _ _).trans (inter_eq_right.2 hsub)
  refine ⟨⟨hδ, hε, hsrc, isSliceChart_iff.2 fun x hx ↦ ?_⟩, ?_⟩
  · -- Read membership in `Z` at `x = e (e'⁻¹ x)` off the normal coordinate of `e'⁻¹ x`.
    have h := hZ _ (hsrc ▸ e'.map_target hx)
    rw [← he', e'.right_inv hx] at h
    simpa using h
  · rw [← he']
    exact e'.map_source (hsrc ▸ ⟨mem_ball_self hδ, mem_ball_self hε⟩)

namespace IsSheetChart

variable {P : Type*} [NormedAddCommGroup P] {e : OpenPartialHomeomorph (P × ℂ) Y} {Z : Set Y}
  {p₀ : P} {δ ε : ℝ} (h : IsSheetChart e Z p₀ δ ε)

include h

/-- `Z` is the core in the target of a sheet chart: the points of normal coordinate `0`. -/
theorem mem_iff : ∀ x ∈ e.target, x ∈ Z ↔ (e.symm x).2 = 0 := fun x hx ↦ by
  rw [h.isSliceChart.mem_iff (by rwa [e.symm_source])]
  simp

/-- The point `(p, η w)` lies in the source of a sheet chart for `p` in the base and `0 < η ≤ ε`. -/
theorem mk_mul_mem_source {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (w : 𝔻) :
    (p, (η * w : ℂ)) ∈ e.source :=
  mk_mul_mem_source_of_source_eq_prod h.source_eq hp hη hηε w

/-- The disc `w ↦ e (p, η w)` normal to the core of a sheet chart, over a point `p` of its base,
for `0 < η ≤ ε`. -/
def disc {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) : C(𝔻, Y) where
  toFun w := e (p, η * w)
  continuous_toFun := e.continuousOn.comp_continuous (by fun_prop) (h.mk_mul_mem_source hp hη hηε)

/-- The value of a normal disc. -/
@[simp]
theorem disc_apply {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (w : 𝔻) :
    h.disc hp hη hηε w = e (p, η * w) :=
  (rfl)

/-- The discs normal to the core of a sheet chart lie in the target of the chart. -/
theorem disc_mem_target {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (w : 𝔻) :
    h.disc hp hη hηε w ∈ e.target :=
  e.map_source (h.mk_mul_mem_source hp hη hηε w)

/-- A disc normal to the core of a sheet chart of `Z` meets `Z` only at its centre. -/
theorem preimage_disc {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) :
    h.disc hp hη hηε ⁻¹' Z = {0} := by
  ext w
  have hw := h.mk_mul_mem_source hp hη hηε w
  rw [mem_preimage, disc_apply, h.mem_iff _ (e.map_source hw), e.left_inv hw]
  simp [hη.ne']

/-- A disc normal to the core of a sheet chart of `Z` has compact preimage of `Z`. -/
theorem isCompact_preimage_disc {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) :
    IsCompact (h.disc hp hη hηε ⁻¹' Z) :=
  h.preimage_disc hp hη hηε ▸ isCompact_singleton

/-- The **normal disc** `w ↦ e (p₀, ε w)` of a sheet chart, over the centre `p₀` of its base. -/
def normalDisc : C(𝔻, Y) :=
  h.disc (mem_ball_self h.base_pos) h.fiber_pos le_rfl

/-- The value of the normal disc. -/
@[simp]
theorem normalDisc_apply (w : 𝔻) : h.normalDisc w = e (p₀, ε * w) :=
  (rfl)

/-- The normal disc lies in the target of the chart. -/
theorem normalDisc_mem_target (w : 𝔻) : h.normalDisc w ∈ e.target :=
  h.disc_mem_target _ _ _ w

/-- The normal disc of a sheet chart of `Z` meets `Z` only at its centre. -/
theorem preimage_normalDisc : h.normalDisc ⁻¹' Z = {0} :=
  h.preimage_disc _ _ _

/-- The normal disc of a sheet chart of `Z` has compact preimage of `Z`. -/
theorem isCompact_preimage_normalDisc : IsCompact (h.normalDisc ⁻¹' Z) :=
  h.preimage_normalDisc ▸ isCompact_singleton

variable [NormedSpace ℝ P] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y}

/-- **Charges in a sheet chart.** A disc in the target of a sheet chart of `Z` with compact preimage
of `Z` has as charge an integer, depending only on the disc, times the charge of the normal disc. -/
theorem exists_forall_charge_eq_mul {σ : C(𝔻, Y)} (hσ : range σ ⊆ e.target)
    (hσZ : IsCompact (σ ⁻¹' Z)) :
    ∃ n : ℤ, ∀ A : PositiveCohomologyAssignment J Z,
      A.charge σ hσZ = n * A.charge h.normalDisc h.isCompact_preimage_normalDisc := by
  have hσ' (z : 𝔻) : σ z ∈ e.target := hσ ⟨z, rfl⟩
  let b : C(𝔻, ℂ) := ⟨fun z ↦ (e.symm (σ z)).2,
    continuous_snd.comp (e.continuousOn_symm.comp_continuous σ.continuous hσ')⟩
  exact ⟨_, fun A ↦ A.charge_eq_zeroCharge_mul_of_source_eq_prod h.base_pos h.fiber_pos h.source_eq
    h.mem_iff h.normalDisc_apply _ hσ' hσZ (b := b) fun _ ↦ rfl⟩

/-- Every disc normal to the core of a sheet chart of `Z` has the charge of the normal disc, for
every positive cohomology assignment to `Z`. -/
theorem charge_disc (A : PositiveCohomologyAssignment J Z) {p : P} (hp : p ∈ ball p₀ δ) {η : ℝ}
    (hη : 0 < η) (hηε : η ≤ ε) :
    A.charge (h.disc hp hη hηε) (h.isCompact_preimage_disc hp hη hηε) =
      A.charge h.normalDisc h.isCompact_preimage_normalDisc := by
  -- The normal coordinate `w ↦ η w` of the disc has zero charge `1`.
  let b : C(𝔻, ℂ) := ⟨fun w ↦ η * w, by fun_prop⟩
  have hb : (ContinuousMap.id ℂ).zeroCharge b = 1 := by
    rw [ContinuousMap.zeroCharge_eq_ite_norm_sub_lt (c := 0) (r := η) (a := 0) hη
      fun w ↦ by simp [b]]
    simpa using hη
  have hmem := h.mk_mul_mem_source hp hη hηε
  rw [A.charge_eq_zeroCharge_mul_of_source_eq_prod h.base_pos h.fiber_pos h.source_eq h.mem_iff
    h.normalDisc_apply h.isCompact_preimage_normalDisc (fun w ↦ e.map_source (hmem w))
    (h.isCompact_preimage_disc hp hη hηε) (b := b) fun w ↦ by simp [b, e.left_inv (hmem w)], hb,
    one_mul]

/-- **Each intersection with a sheet costs at least its multiplicity.** Let the `J`-holomorphic disc
`σ` meet `Z` in a finite set `s`, and let the points `σ z`, `z ∈ s`, lie in the target of a sheet
chart of `Z`. Then the charge of `σ` is at least the number of points of `s` times the charge of the
normal disc of the sheet chart. -/
theorem card_mul_charge_normalDisc_le_charge (A : PositiveCohomologyAssignment J Z) {σ : C(𝔻, Y)}
    (hσ : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s) (hσe : ∀ z ∈ s, σ z ∈ e.target) :
    s.card * A.charge h.normalDisc h.isCompact_preimage_normalDisc ≤ A.charge σ hσ := by
  rw [A.charge_eq_sum_localCharge hσ s hs, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun z hz ↦ ?_
  have hpos := A.localCharge_pos_of_finite s hs u hu hhol ((hs z).2 hz)
  obtain ⟨R, hR, hiso⟩ := z.exists_pos_forall_mem_ball_eq s
  obtain ⟨τ, hτ, -, hτe, -, hloc⟩ :=
    PositiveCohomologyAssignment.exists_forall_localCharge_eq_charge (I := I) hR
    (fun w hw ↦ hiso w ((hs w).1 hw)) (e.open_target.mem_nhds (hσe z hz))
  obtain ⟨n, hn⟩ := h.exists_forall_charge_eq_mul (J := J) hτe hτ
  have hdvd : A.charge h.normalDisc h.isCompact_preimage_normalDisc ∣ A.localCharge σ z :=
    ⟨n, by rw [hloc J A, hn A, mul_comm]⟩
  exact Int.le_of_dvd hpos hdvd

/-- **Shrinking a sheet chart.** About a point `y` of `Z` in the target of a sheet chart of `Z`
there is a sheet chart of `Z` whose target contains `y` and lies in a given neighbourhood `O` of
`y`, and whose normal disc has the charge of the original normal disc, for every positive
cohomology assignment to `Z`. -/
theorem exists_target_subset {y : Y} (hy : y ∈ e.target) (hyZ : y ∈ Z) {O : Set Y}
    (hO : O ∈ 𝓝 y) :
    ∃ (e' : OpenPartialHomeomorph (P × ℂ) Y) (p : P) (δ' ε' : ℝ) (h' : IsSheetChart e' Z p δ' ε'),
      y ∈ e'.target ∧ e'.target ⊆ O ∧ ∀ A : PositiveCohomologyAssignment J Z,
        A.charge h'.normalDisc h'.isCompact_preimage_normalDisc =
          A.charge h.normalDisc h.isCompact_preimage_normalDisc := by
  set p := (e.symm y).1
  have hey : e.symm y = (p, 0) := Prod.ext rfl ((h.mem_iff y hy).1 hyZ)
  have hp0 : (p, (0 : ℂ)) ∈ e.source := hey ▸ e.map_target hy
  have hep : e (p, 0) = y := hey ▸ e.right_inv hy
  -- Restrict `e` to a product of balls about `(p, 0)` on which it maps into `O`.
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds hp0)
    ((e.continuousAt hp0).preimage_mem_nhds (hep ▸ hO)))
  have hε' : 0 < min r ε := lt_min hr h.fiber_pos
  have hsub : ball p r ×ˢ ball (0 : ℂ) (min r ε) ⊆ e.source ∩ e ⁻¹' O := fun q hq ↦
    hball (ball_prod_same p (0 : ℂ) r ▸ ⟨hq.1, ball_subset_ball (min_le_left _ _) hq.2⟩)
  obtain ⟨h', hye⟩ := isSheetChart_restrOpen hr hε' (fun q hq ↦ (hsub hq).1) fun q hq ↦ by
    rw [h.mem_iff _ (e.map_source (hsub hq).1), e.left_inv (hsub hq).1]
  set e' := e.restrOpen (ball p r ×ˢ ball 0 (min r ε)) (isOpen_ball.prod isOpen_ball)
  have he' : ⇑e' = e := e.coe_restrOpen _
  have htgt (x : Y) (hx : x ∈ e'.target) : x ∈ O := by
    have hx' := hsub (h'.source_eq ▸ e'.map_target hx)
    have hx'' : e (e'.symm x) = x := by rw [← he', e'.right_inv hx]
    exact hx'' ▸ hx'.2
  have hp : p ∈ ball p₀ δ := (h.source_eq ▸ hp0).1
  have hdisc : h'.normalDisc = h.disc hp hε' (min_le_right _ _) :=
    ContinuousMap.ext fun w ↦ by rw [h'.normalDisc_apply, h.disc_apply, he']
  exact ⟨e', p, r, _, h', hep ▸ hye, htgt, fun A ↦
    (A.charge_congr hdisc _ _).trans (h.charge_disc A hp hε' (min_le_right _ _))⟩

end IsSheetChart

/-- **A continuous graph has a sheet chart.** If, in a chart `e : N × ℂ → Y`, a set `Z` is near
`e (w₀, F w₀)` the graph `{z = F w}` of a function `F` that is continuous near `w₀`, then
`(w, z) ↦ e (w, F w + z)` is a sheet chart of `Z` on a product of small balls. For closed `Z` it is
enough that `F` is continuous at `w₀`, by
`OpenPartialHomeomorph.eventually_continuousAt_of_eventually_mem_iff`. -/
theorem exists_isSheetChart_of_eventually_mem_iff {N : Type*} [NormedAddCommGroup N]
    {e : OpenPartialHomeomorph (N × ℂ) Y} {Z : Set Y} {F : N → ℂ} {w₀ : N}
    (hp : (w₀, F w₀) ∈ e.source) (hF : ∀ᶠ w in 𝓝 w₀, ContinuousAt F w)
    (hZ : ∀ᶠ p in 𝓝 (w₀, F w₀), e p ∈ Z ↔ p.2 = F p.1) :
    ∃ (e' : OpenPartialHomeomorph (N × ℂ) Y) (δ ε : ℝ), IsSheetChart e' Z w₀ δ ε ∧
      e'.target ∈ 𝓝 (e (w₀, F w₀)) ∧ ∀ w z, e' (w, z) = e (w, F w + z) := by
  obtain ⟨δ₀, hδ₀, hF'⟩ := Metric.eventually_nhds_iff_ball.1 hF
  have hF₀ : ContinuousOn F (ball w₀ δ₀) := fun w hw ↦ (hF' w hw).continuousWithinAt
  set S := (hF₀.graphShear isOpen_ball).symm
  have hS (p : N × ℂ) : S p = (p.1, F p.1 + p.2) := by
    rw [ContinuousOn.graphShear_symm_apply, add_comm]
  have hS0 : S (w₀, 0) = (w₀, F w₀) := by simp [hS]
  have h0S : (w₀, (0 : ℂ)) ∈ S.source := by simpa [S] using hδ₀
  have h0 := OpenPartialHomeomorph.mem_trans_source_of_apply_eq h0S hS0 hp
  have hN : ∀ᶠ q in 𝓝 (w₀, (0 : ℂ)), q ∈ (S.trans e).source ∧
      (e (S q) ∈ Z ↔ (S q).2 = F (S q).1) :=
    ((S.trans e).open_source.eventually_mem h0).and
      ((S.continuousAt h0S).eventually (by rwa [hS0]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  rw [← ball_prod_same] at hball
  obtain ⟨h', he0⟩ := isSheetChart_restrOpen hδ hδ (fun q hq ↦ (hball q hq).1) fun q hq ↦ by
    simpa [hS] using (hball q hq).2
  refine ⟨_, δ, δ, h', ?_, fun w z ↦ by simp [hS]⟩
  rw [← hS0]
  exact (OpenPartialHomeomorph.open_target _).mem_nhds he0

end SheetChart

end TauCeti

namespace TauCeti.PositiveCohomologyAssignment

/-! ### Positivity along the vertical disc -/

section VerticalDisc

variable {P F : Type*} [NormedAddCommGroup P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : OpenPartialHomeomorph (P × ℂ) F} {p₀ : P} {δ ε : ℝ}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, F) F} {Z : Set F} (A : PositiveCohomologyAssignment J Z)

/-- The vertical disc `w ↦ e(p₀, ε w)` of a product chart, whose slice `w ↦ e(p₀, w)` is
differentiable on `B(0, ε)` and solves the Cauchy–Riemann equation `∂ₜu = J ∂ₛu` there, is
pseudoholomorphic on the unit disc. -/
private theorem isPseudoholomorphicOn_vertical (hε : 0 < ε)
    (hslice : DifferentiableOn ℝ (fun w ↦ e (p₀, w)) (ball 0 ε))
    (hCR : ∀ w ∈ ball (0 : ℂ) ε, fderiv ℝ (fun w ↦ e (p₀, w)) w I =
      J.toEndomorphism (e (p₀, w)) (fderiv ℝ (fun w ↦ e (p₀, w)) w 1)) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun w ↦ e (p₀, ε * w)) (ball 0 1) := by
  refine isPseudoholomorphicOn_iff.2 fun z hz ↦ ?_
  have hzε : (ε * z : ℂ) ∈ ball (0 : ℂ) ε :=
    Complex.UnitDisc.ofReal_mul_coe_mem_ball hε (.mk z (mem_ball_zero_iff.1 hz))
  set D := fderiv ℝ (fun w ↦ e (p₀, w)) (ε * z)
  -- The vertical slice is differentiable at `ε z`, and so is `w ↦ e (p₀, ε w)` at `z`.
  have hD : HasFDerivAt (fun w ↦ e (p₀, w)) D (ε * z) :=
    ((hslice _ hzε).differentiableAt (isOpen_ball.mem_nhds hzε)).hasFDerivAt
  have hmul : HasFDerivAt (fun w : ℂ ↦ (ε * w : ℂ)) (ε • ContinuousLinearMap.id ℝ ℂ) z := by
    convert (hasFDerivAt_id (𝕜 := ℝ) z).const_smul ε using 1
    ext w
    simp [Complex.real_smul]
  -- The Cauchy–Riemann equation of the slice at `ε z` intertwines `i` with `J`.
  set Jz : F →L[ℝ] F := J.toEndomorphism (e (p₀, ε * z))
  have hsq (v : F) : Jz (Jz v) = -v := congrArg (fun L ↦ L v) (J.square_neg (e (p₀, ε * z)))
  have hlin := ((D : ℂ →ₗ[ℝ] F).forall_apply_I_mul_eq_iff_apply_I_eq (A := (Jz : F →ₗ[ℝ] F))
    hsq).2 (hCR _ hzε)
  refine IsPseudoholomorphicAt.isPseudoholomorphicWithinAt
    (isPseudoholomorphicAt_of_hasMFDerivAt (hasMFDerivAt_iff_hasFDerivAt.2 (hD.comp z hmul))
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
vertical disc `w ↦ e(p₀, w)` is differentiable and `J`-holomorphic on `B(0, ε)`, then the
integer of the vertical disc `ℓ(w) = e(p₀, ε w)` is positive: it is a nonconstant
pseudoholomorphic disc meeting `Z` at `ℓ 0`. -/
theorem charge_pos_of_source_eq_prod (hδ : 0 < δ) (hε : 0 < ε)
    (hsrc : e.source = ball p₀ δ ×ˢ ball 0 ε)
    (hZ : ∀ x ∈ e.target, x ∈ Z ↔ (e.symm x).snd = 0)
    (hslice : DifferentiableOn ℝ (fun w ↦ e (p₀, w)) (ball 0 ε))
    (hCR : ∀ w ∈ ball (0 : ℂ) ε, fderiv ℝ (fun w ↦ e (p₀, w)) w I =
      J.toEndomorphism (e (p₀, w)) (fderiv ℝ (fun w ↦ e (p₀, w)) w 1))
    {ℓ : C(𝔻, F)} (hℓ : ∀ w : 𝔻, ℓ w = e (p₀, ε * w)) (hℓZ : IsCompact (ℓ ⁻¹' Z)) :
    0 < A.charge ℓ hℓZ := by
  have hvert (w : 𝔻) : (p₀, (ε * w : ℂ)) ∈ e.source :=
    hsrc ▸ Complex.UnitDisc.mk_mul_coe_mem_ball_prod_ball p₀ hδ hε w
  refine A.charge_pos ℓ hℓZ _ (fun z ↦ (hℓ z).symm)
    (isPseudoholomorphicOn_vertical hε hslice hCR) ?_ ⟨0, ?_⟩
  · -- The vertical disc is injective, hence not constant.
    refine ⟨0, Complex.UnitDisc.mk (1 / 2) (by norm_num), fun h ↦ ?_⟩
    rw [hℓ, hℓ] at h
    have := e.injOn (hvert 0) (hvert (Complex.UnitDisc.mk (1 / 2) (by norm_num))) h
    simp only [Complex.UnitDisc.coe_zero, mul_zero, Complex.UnitDisc.coe_mk, Prod.mk.injEq,
      true_and] at this
    have h0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    exact absurd this.symm (mul_ne_zero h0 (by norm_num))
  · -- The vertical disc meets `Z` at its centre.
    rw [hℓ, hZ _ (e.map_source (hvert 0)), e.left_inv (hvert 0)]
    simp

end VerticalDisc

/-! ### Tubes of pseudoholomorphic normal discs -/

section Tube

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, F) F}

/-- **Positive multiplicities along the image of a linear map.** Let `ι : E → F` be real
linear with `J` equal to multiplication by `i` along `ι` near `p₀`; this constrains `J` only at
the points of the image, and the image is a flat `J`-holomorphic curve when the range of `ι` is a
complex subspace, which is not assumed. Let `ξ₀` be a normal direction as in
`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq`. Then there is a
chart `e` of a tube `B(p₀, δ) × B(0, ε)` about the core `ι(B(p₀, δ))`, `e (p, 0) = ι p`, with the
following property. Every positive cohomology assignment
`A` to a set `Z` meeting the target of `e` exactly in the core gives the vertical disc
`ℓ(w) = e(p₀, ε w)` a positive integer `m`, and gives every disc `σ` in the target of `e` with
compact preimage of `Z` the integer `m` times the zero charge of its normal coordinate
`(e⁻¹ ∘ σ).2`: near the core, `A` counts intersections with the core with multiplicity `m`. -/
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
    ⟨A.charge_pos_of_source_eq_prod hδ hε hsrc hZ ((hC1.differentiableOn one_ne_zero).comp
      (differentiableOn_const p₀ |>.prodMk differentiableOn_id)
      fun w hw ↦ hsrc ▸ ⟨mem_ball_self hδ, hw⟩) (fun w hw ↦ ?_) hℓ hℓZ, fun hσ h _ hb ↦
        A.charge_eq_zeroCharge_mul_of_source_eq_prod hδ hε hsrc hZ hℓ hℓZ hσ h hb⟩⟩
  -- Apply `J` to the Cauchy–Riemann equation `∂ₛu + J ∂ₜu = 0` of the vertical disc.
  obtain ⟨hsq, hCR⟩ := hdisc (p₀, w) (hsrc ▸ ⟨mem_ball_self hδ, hw⟩)
  let Jw : F →L[ℝ] F := J.toEndomorphism (e (p₀, w))
  have h := congrArg Jw hCR
  rw [map_add, hsq, map_zero] at h
  exact (add_neg_eq_zero.1 h).symm

end Tube

end TauCeti.PositiveCohomologyAssignment
