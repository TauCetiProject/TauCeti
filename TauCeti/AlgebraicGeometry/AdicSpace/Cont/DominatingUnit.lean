/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Basic
public import TauCeti.RingTheory.Huber.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Perturbation
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Huber.ZeroSequenceOfUnits
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Wedhorn Lemma 7.31 and Corollary 7.32: dominating a nonvanishing element by a unit

Let `A` be a Huber ring, `X` a quasi-compact set of continuous points of `Spv A`, and `f : A` an
element that vanishes at no point of `X`. Wedhorn Lemma 7.31 gives a neighbourhood of zero in `A`
whose elements all have valuation strictly below that of `f`, everywhere on `X`. If `A` is a Tate
ring, such a neighbourhood contains a **unit** of `A`, which is Corollary 7.32.

## The argument

Let `I` be an ideal of definition of a ring of definition of `A`. At a continuous point `v` with
`v f ≠ 0` the ball `{a | v a < v f}` is an open neighbourhood of `0`, so it contains a finite set
`T` that generates an open ideal of `A`. The points `w` with `w t ≤ w f ≠ 0` for every `t ∈ T` form
a finite intersection of basic open sets `Spv(A)(t/f)`, which contains `v`. Since `T` generates an
open ideal, some power `Iⁿ` consists of combinations of elements of `T` with coefficients in `I`.
These coefficients are topologically nilpotent, so at each point `w` of `X` in that open set every
element of `Iⁿ` has valuation strictly below `w f`
(`TauCeti.ValuationSpectrum.valuation_lt_of_mem_idealImage`). Finitely many of the open sets cover
`X`, and the intersection of the corresponding neighbourhoods `Iⁿ` works on all of `X`. This is
Wedhorn's proof, except that the finite set `T` depends on the point, where Wedhorn uses the sets
of products `Tⁿ` for one finite set `T`.

For a single topologically nilpotent `t`, the basic open sets `Spv(A)(tⁿ/f)` also cover `X` and
increase with `n` on `X`, so that `X ⊆ Spv(A)(tᵐ/f)` for some `m`
(`TauCeti.ValuationSpectrum.exists_subset_basicOpen_pow`).

## The hypothesis is continuity, not the plus ring

Wedhorn states both results for a quasi-compact subset of an adic spectrum `Spa (A, A⁺)`. Neither
proof uses the sub-unit condition on `A⁺`, only continuity of the points, so both are stated here
over `TauCeti.ValuationSpectrum.cont A`. They apply verbatim in Wedhorn's setting through
`spa_def ▸ Set.inter_subset_left : spa Aplus ⊆ cont A`.

## Main results

* `TauCeti.ValuationSpectrum.IsContinuous.valuation_pos_and_lt_one_of_isTopologicallyNilpotent`: at
  a continuous point, a topologically nilpotent element outside the support has valuation strictly
  between `0` and `1`.
* `TauCeti.ValuationSpectrum.IsContinuous.exists_pow_vlt_of_isTopologicallyNilpotent`: the
  pointwise step — at a continuous point some power of a topologically nilpotent element is
  strictly dominated by any element outside the support.
* `TauCeti.ValuationSpectrum.exists_subset_basicOpen_pow`: the collapsed cover — some power of a
  topologically nilpotent element is dominated by `f` throughout `X`.
* `TauCeti.ValuationSpectrum.exists_mem_nhds_zero_forall_vlt`: **Lemma 7.31**, for Huber rings — a
  neighbourhood of zero all of whose elements are strictly dominated by `f` throughout `X`.
* `TauCeti.ValuationSpectrum.exists_unit_forall_vlt`: **Corollary 7.32**, for Tate rings — a unit
  strictly dominated by `f` throughout `X`.

The Tate-ring input, that a neighbourhood of zero contains a unit, is
`TauCeti.HasZeroSequenceOfUnits.exists_unit_smul_mem` at `x = 1`, available for a Tate ring
through the instance `TauCeti.Huber.IsTateRing.hasZeroSequenceOfUnits`.

## Provenance

Adapted from AINTLIB (see References), file `Cor732.lean`: the cover-and-collapse argument for the
powers of one element and the assembly of the corollary are that file's
`exists_pow_dominated_finset` and `exists_dominating_unit_noHArch`. Its version of Lemma 7.31,
`exists_zero_nbhd_lt_on_qc`, takes `ϖᵐ · I` for a pseudouniformiser `ϖ` as the neighbourhood; the
proof here follows Wedhorn instead.
The vocabulary is adapted to this repository's interfaces throughout: `cont`/`Spv.valuation` in
place of that file's `Spa`/`ValuativeRel.valuation` pairing, `basicOpen` in place of its bespoke
`dominatedBy`, and the per-point step delegated to
`Valuation.exists_pow_lt_of_isTopologicallyNilpotent` rather than restated. That file's
`exists_dominating_unit`, which assumes `MulArchimedean` value groups, is *not* Corollary 7.32 and
is not ported; the route taken here is Wedhorn's own and carries no such hypothesis.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Lemma 7.31 and Corollary 7.32.
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`, `projects/AdicSpaces/Adic spaces/Cor732.lean`.
-/

namespace TauCeti.ValuationSpectrum

public section

open Topology TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- At a continuous point, a topologically nilpotent element outside the support has valuation
strictly between `0` and `1`. -/
theorem IsContinuous.valuation_pos_and_lt_one_of_isTopologicallyNilpotent {v : Spv A}
    (hv : v.IsContinuous) {t : A} (ht : IsTopologicallyNilpotent t) (hsupp : t ∉ v.supp) :
    0 < v.valuation t ∧ v.valuation t < 1 :=
  ⟨pos_iff_ne_zero.mpr ((mem_supp_iff_valuation_eq_zero v t).not.mp hsupp),
    ((isContinuous_def v).mp hv).lt_one_of_isTopologicallyNilpotent ht⟩

/-- **Topologically nilpotent elements are eventually dominated at a continuous point.** If `v`
is continuous, `t` is topologically nilpotent and `v f ≠ 0`, then `v (tⁿ) < v f` for some `n`. -/
theorem IsContinuous.exists_pow_vlt_of_isTopologicallyNilpotent {v : Spv A} (hv : v.IsContinuous)
    {t : A} (ht : IsTopologicallyNilpotent t) {f : A} (hf : f ∉ v.supp) :
    ∃ n : ℕ, v.toValuativeRel.vlt (t ^ n) f := by
  -- the ball `{a | v a < v f}` is open by continuity and contains `0`, so it contains a power
  -- of `t`
  have hfne : v.valuation f ≠ 0 := by
    rwa [Ne, ← Valuation.mem_supp_iff, ← supp_eq_valuation_supp]
  obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent (v := v.valuation)
    ((Valuation.isContinuous_def.mp ((isContinuous_def v).mp hv) f).mem_nhds
      (by rw [Set.mem_ofPred_eq, map_zero]; exact pos_iff_ne_zero.mpr hfne)) ht
  exact ⟨n, (valuation_lt_iff v _ _).mp (by rwa [map_pow])⟩

/-- **The basic opens `Spv(A)(tⁿ/f)` increase in the exponent at a continuous point.** A
topologically nilpotent `t` has `v t < 1` there, so `v (tᵐ) ≤ v (tⁿ)` whenever `n ≤ m`. This is
the monotonicity that lets a finite subcover be replaced by its largest exponent. -/
private theorem mem_basicOpen_pow_of_le {v : Spv A} (hv : v ∈ cont A) {f t : A}
    (ht : IsTopologicallyNilpotent t) {n m : ℕ} (hnm : n ≤ m) (hn : v ∈ basicOpen (t ^ n) f) :
    v ∈ basicOpen (t ^ m) f := by
  have hcont : v.valuation.IsContinuous := (isContinuous_def v).mp ((mem_cont_iff v).mp hv)
  have hle : v.valuation (t ^ m) ≤ v.valuation (t ^ n) := by
    rw [map_pow, map_pow]
    exact pow_le_pow_of_le_one zero_le (hcont.lt_one_of_isTopologicallyNilpotent ht).le hnm
  obtain ⟨hvn, hvf⟩ := (mem_basicOpen_iff (t ^ n) f v).mp hn
  exact (mem_basicOpen_iff (t ^ m) f v).mpr ⟨(valuation_le_iff v (t ^ m) f).mp
    (hle.trans ((valuation_le_iff v (t ^ n) f).mpr hvn)), hvf⟩

/-- **The cover by the powers of one element, collapsed to one exponent.** For `X` a quasi-compact
set of continuous points at which `f` does not vanish and `t` topologically nilpotent, some power
`tᵐ` is dominated by `f` at every point of `X`: `X ⊆ Spv(A)(tᵐ/f)`.

Pointwise this is `IsContinuous.exists_pow_vlt_of_isTopologicallyNilpotent`: the ball of radius
`v f` is open because `v` is continuous. The resulting basic opens increase in the exponent
on `X`, so a finite subcover has a largest exponent that works for all. -/
theorem exists_subset_basicOpen_pow {X : Set (Spv A)} (hXcont : X ⊆ cont A) (hX : IsCompact X)
    {f : A} (hf : ∀ v ∈ X, ¬ v.toValuativeRel.vle f 0) {t : A} (ht : IsTopologicallyNilpotent t) :
    ∃ m : ℕ, X ⊆ basicOpen (t ^ m) f := by
  -- the basic opens `Spv(A)(tⁿ/f)` cover `X`, since the powers of `t` enter the ball of
  -- radius `v f` — which is open because `v` is continuous, and nonempty because `v f ≠ 0`
  have hcover : X ⊆ ⋃ n : ℕ, basicOpen (t ^ n) f := fun v hv ↦ by
    obtain ⟨n, hn⟩ := IsContinuous.exists_pow_vlt_of_isTopologicallyNilpotent
      ((mem_cont_iff v).mp (hXcont hv)) ht (by simpa using hf v hv)
    exact Set.mem_iUnion.mpr ⟨n, (mem_basicOpen_iff (t ^ n) f v).mpr
      ⟨(valuation_le_iff v _ _).mp ((valuation_lt_iff v _ _).mpr hn).le, hf v hv⟩⟩
  obtain ⟨F, hF⟩ := hX.elim_finite_subcover (fun n : ℕ ↦ basicOpen (t ^ n) f)
    (fun n ↦ isOpen_basicOpen _ _) hcover
  refine ⟨F.sup id, fun v hv ↦ ?_⟩
  obtain ⟨n, hnF, hvn⟩ := Set.mem_iUnion₂.mp (hF hv)
  exact mem_basicOpen_pow_of_le (hXcont hv) ht (Finset.le_sup (f := id) hnF) hvn

variable [IsTopologicalRing A]

/-- **Wedhorn Lemma 7.31.** For `X` a quasi-compact set of continuous points of a Huber ring at
which `f` does not vanish, some neighbourhood of zero is strictly dominated by `f` throughout `X`.

Near a point `v` of `X` the neighbourhood is a power `Iⁿ` of an ideal of definition whose elements
are combinations, with coefficients in `I`, of finitely many elements `t` with `v t < v f`.
Quasi-compactness of `X` leaves finitely many such neighbourhoods to intersect. -/
theorem exists_mem_nhds_zero_forall_vlt [IsHuberRing A] {X : Set (Spv A)} (hXcont : X ⊆ cont A)
    (hX : IsCompact X) {f : A} (hf : ∀ v ∈ X, ¬ v.toValuativeRel.vle f 0) :
    ∃ I ∈ 𝓝 (0 : A), ∀ a ∈ I, ∀ v ∈ X, v.toValuativeRel.vlt a f := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have hfne {v : Spv A} (hv : v ∈ X) : v.valuation f ≠ 0 := by
    rw [Ne, ← mem_supp_iff_valuation_eq_zero]
    simpa using hf v hv
  have htube : ∀ᶠ a in 𝓝 (0 : A), ∀ v ∈ X, v ∈ X → v.toValuativeRel.vlt a f := by
    refine hX.eventually_forall_of_forall_eventually fun v hv ↦ ?_
    -- finitely many elements of the ball `{a | v a < v f}` generate an open ideal
    obtain ⟨T, hTball, hTopen⟩ := exists_finset_subset_isOpen_span
      (V := {a | v.valuation a < v.valuation f}) (by simpa only [sub_zero] using
        ((isContinuous_def v).mp ((mem_cont_iff v).mp (hXcont hv))).sub_lt_mem_nhds 0 (hfne hv))
    obtain ⟨n, hn⟩ := P.exists_forall_mem_idealImage_exists_sum_eq T
      (hTopen.mem_nhds (Ideal.span _).zero_mem) 1
    have hvT : ⋂ t ∈ T, basicOpen t f ∈ 𝓝 v :=
      (isOpen_biInter_finset fun t _ ↦ isOpen_basicOpen t f).mem_nhds <| Set.mem_iInter₂.mpr
        fun t ht ↦ (mem_basicOpen_iff_valuation _ _ _).mpr ⟨(hTball ht).le, hfne hv⟩
    filter_upwards [prod_mem_nhds (P.hasBasis_nhds_zero.mem_of_mem (i := n) trivial) hvT]
      with ⟨a, w⟩ ⟨ha, hwT⟩ hwX
    exact (valuation_lt_iff w a f).mp <| valuation_lt_of_mem_idealImage P hn
      ((mem_cont_iff w).mp (hXcont hwX)) (hfne hwX)
      (fun t ht ↦ ((mem_basicOpen_iff_valuation _ _ _).mp (Set.mem_iInter₂.mp hwT t ht)).1) ha
  exact ⟨_, htube, fun a ha v hv ↦ ha v hv hv⟩

/-- **Wedhorn Corollary 7.32.** For `X` a quasi-compact set of continuous points of a Tate ring at
which `f` does not vanish, there is a unit of `A` strictly dominated by `f` throughout `X`.

Lemma 7.31 supplies a neighbourhood of zero dominated by `f`, and the Tate hypothesis puts a unit
inside it (`TauCeti.HasZeroSequenceOfUnits.exists_unit_smul_mem` at `x = 1`). -/
theorem exists_unit_forall_vlt [IsTateRing A] {X : Set (Spv A)} (hXcont : X ⊆ cont A)
    (hX : IsCompact X) {f : A} (hf : ∀ v ∈ X, ¬ v.toValuativeRel.vle f 0) :
    ∃ ϖ : Aˣ, ∀ v ∈ X, v.toValuativeRel.vlt (ϖ : A) f := by
  obtain ⟨I, hI, hIf⟩ := exists_mem_nhds_zero_forall_vlt hXcont hX hf
  have hc : ContinuousAt (fun a : A ↦ a • (1 : A)) 0 := by fun_prop
  obtain ⟨ϖ, hϖ⟩ := HasZeroSequenceOfUnits.exists_unit_smul_mem (M := A) 1 (zero_smul A 1) hc hI
  exact ⟨ϖ, hIf _ (by simpa using hϖ)⟩

end

end TauCeti.ValuationSpectrum
