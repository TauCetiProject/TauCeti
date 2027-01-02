/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.SatoTate.NormOrder
import TauCeti.NumberTheory.LFunctions.DedekindZeta.EulerProduct
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Serre's equidistribution criterion over a number field

Let `F` be a number field, `S` a finite set of finite places of `F` and `G` a compact group.
Attach to each finite place `v ∉ S` a conjugacy class of `G`, represented by `x v`, and list the
places outside `S` by nondecreasing norm `N(v)`, each exactly once. For an irreducible unitary
representation `ρ` of `G`, the partial `L`-function is the Euler product

`L^S(ρ, s) = ∏_{v ∉ S} det(1 - N(v) ^ (-s) ρ(x v))⁻¹`,

convergent on `Re s > 1`. Suppose each of these, for `ρ` nontrivial, is `(s - 1) ^ (-c ρ)` times
a function analytic and nonvanishing on `Re s ≥ 1`. Then the classes are equidistributed for the
Haar probability measure of `G`, tested against continuous functions on its class space, exactly
when every `c ρ` vanishes. On `Re s > 1` each `L^S(ρ, s)` is analytic and nonvanishing anyway.
So if every nontrivial `L^S(ρ, s)` continues to a function analytic and nonvanishing on the line
`Re s = 1`, the classes are equidistributed
(J.-P. Serre, *Abelian ℓ-adic representations and elliptic curves*, Chapter I, Appendix).

This is `Monotone.tendsto_expect_conjClasses_iff_of_hasProd_det` for the places of `F`, whose
remaining hypotheses the number field supplies. The scalar Euler product over the places outside
`S` is `(s - 1)⁻¹` times a function analytic and nonvanishing on `Re s ≥ 1`
(`TauCeti.LFunctions.dedekindZeta_eulerProduct_compl_hasProd`). At most `[F : ℚ]` places share
a norm (`TauCeti.absNorm_lt_absNorm_add_finrank`). Enumerations of the places outside `S` in
nondecreasing norm order exist by
`IsDedekindDomain.HeightOneSpectrum.exists_equiv_compl_monotone_absNorm`.

## Main results

* `TauCeti.NumberField.tendsto_expect_conjClasses_iff_of_hasProd_det`: equidistribution holds
  exactly when the orders at `s = 1` of all nontrivial partial `L`-functions vanish.
* `TauCeti.NumberField.tendsto_expect_conjClasses_of_hasProd_det`: equidistribution follows when
  every nontrivial partial `L`-function is analytic and nonvanishing on the line `Re s = 1`.
-/

public section

open Filter MeasureTheory Finset IsDedekindDomain
open scoped Topology BigOperators NumberField

namespace TauCeti.NumberField

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {e : ℕ ≃ {v : HeightOneSpectrum (𝓞 F) // v ∉ S}}

/-- **Serre's equidistribution criterion over a number field.** List the finite places of `F`
outside a finite set `S` by nondecreasing norm, along the bijection `e`, and attach to each place
`v` the conjugacy class of `x v` in the compact group `G`. Suppose the partial `L`-function
`∏_{v ∉ S} det(1 - N(v) ^ (-s) ρ(x v))⁻¹` of every nontrivial irreducible representation `ρ`
is `(s - 1) ^ (-c ρ)` times a function analytic and nonvanishing on `Re s ≥ 1`. The classes are
then equidistributed for the Haar probability measure of `G` exactly when every `c ρ` vanishes. -/
theorem tendsto_expect_conjClasses_iff_of_hasProd_det
    (x : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → G)
    (he : Monotone fun i ↦ Ideal.absNorm (e i).val.asIdeal) {c : IrrepModel ℂ G → ℤ}
    (hprod : ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ →
      ∃ M : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) ∧
        (∀ s : ℂ, 1 ≤ s.re → M s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ (LinearMap.det
            (1 - (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s) • (m.rep (x v)).toLinearMap))⁻¹)
            ((s - 1) ^ (-c m) * M s)) :
    (∀ f : C(ConjClasses G, ℂ),
      Tendsto (fun n ↦ 𝔼 i ∈ range n, f (ConjClasses.mk (x (e i)))) atTop
        (𝓝 (∫ a, f a ∂(conjLaw G : Measure (ConjClasses G))))) ↔
    ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ → c m = 0 := by
  refine he.tendsto_expect_conjClasses_iff_of_hasProd_det
    (absNorm_lt_absNorm_add_finrank (Subtype.val_injective.comp e.injective) he)
    (fun i ↦ Ideal.absNorm_eq_zero_iff.not.mpr (e i).val.ne_bot)
    (fun s _ ↦ LFunctions.analyticAt_dedekindZetaPoleRemoved_mul_prod_one_sub_absNorm_cpow_neg S s)
    (fun _ ↦ LFunctions.dedekindZetaPoleRemoved_mul_prod_one_sub_absNorm_cpow_neg_ne_zero S)
    (fun s hs ↦ e.hasProd_iff.mpr (LFunctions.dedekindZeta_eulerProduct_compl_hasProd S hs))
    fun m hm ↦ ?_
  obtain ⟨M, hM, hM0, hp⟩ := hprod m hm
  exact ⟨M, hM, hM0, fun s hs ↦ e.hasProd_iff.mpr (hp s hs)⟩

/-- **Serre's equidistribution criterion over a number field**, sufficient condition. List the
finite places of `F` outside a finite set `S` by nondecreasing norm, along the bijection `e`, and
attach to each place `v` the conjugacy class of `x v` in the compact group `G`. Suppose that for
every nontrivial irreducible representation `ρ`, the partial `L`-function
`∏_{v ∉ S} det(1 - N(v) ^ (-s) ρ(x v))⁻¹` agrees on `Re s > 1` with a function `L` that is
analytic and nonvanishing at every point of the line `Re s = 1`. Then the classes are
equidistributed for the Haar probability measure of `G`.

On `Re s > 1` itself the partial `L`-functions are analytic and nonvanishing without further
hypotheses (`ContRepresentation.exists_analyticOnNhd_hasProd_det`). -/
theorem tendsto_expect_conjClasses_of_hasProd_det
    (x : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → G)
    (he : Monotone fun i ↦ Ideal.absNorm (e i).val.asIdeal)
    (hprod : ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ →
      ∃ L : ℂ → ℂ, (∀ s : ℂ, s.re = 1 → AnalyticAt ℂ L s) ∧
        (∀ s : ℂ, s.re = 1 → L s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ (LinearMap.det
            (1 - (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s) • (m.rep (x v)).toLinearMap))⁻¹) (L s))
    (f : C(ConjClasses G, ℂ)) :
    Tendsto (fun n ↦ 𝔼 i ∈ range n, f (ConjClasses.mk (x (e i)))) atTop
      (𝓝 (∫ a, f a ∂(conjLaw G : Measure (ConjClasses G)))) := by
  refine (tendsto_expect_conjClasses_iff_of_hasProd_det (c := 0) x he fun m hm ↦ ?_).mpr
    (fun _ _ ↦ rfl) f
  obtain ⟨L, hL, hL0, hp⟩ := hprod m hm
  -- On `Re s > 1` the partial `L`-function is analytic and nonvanishing; `L` agrees with it there.
  obtain ⟨P, hP, hP0, hPp⟩ := m.rep.exists_analyticOnNhd_hasProd_det m.continuous_rep
    m.isUnitary (x := x) (N := fun v ↦ Ideal.absNorm v.val.asIdeal)
    (fun v ↦ Ideal.absNorm_eq_zero_iff.not.mpr v.val.ne_bot)
    (fun _ ↦ LFunctions.dedekindZetaPoleRemoved_mul_prod_one_sub_absNorm_cpow_neg_ne_zero S)
    (fun _ hs ↦ LFunctions.dedekindZeta_eulerProduct_compl_hasProd S hs)
  have hLP (s : ℂ) (hs : 1 < s.re) : L s = P s := (hp s hs).unique (hPp s hs)
  refine ⟨L, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ by simpa using hp s hs⟩
  · rcases hs.eq_or_lt with h | h
    · exact hL s h.symm
    · refine (hP s h).congr ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with t ht
      exact (hLP t ht).symm
  · rcases hs.eq_or_lt with h | h
    · exact hL0 s h.symm
    · exact hLP s h ▸ hP0 s

end TauCeti.NumberField
