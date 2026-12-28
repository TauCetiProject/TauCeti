/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.Supported.Shifted
public import TauCeti.Algebra.PositiveDegrees.Completion
public import TauCeti.Algebra.PositiveDegrees.Grading

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Modules supported on a translate of a positive monoid

For a grading `ℳ`, a positive monoid `P`, and an ambient degree `p`,
`TauCeti.shiftedSubmodule ℳ P p` is the sum of the pieces `ℳ (p + n)` for `n ∈ P`.
Its relative-degree filtration `TauCeti.PositiveDegrees.shiftedFiltration` counts the degree of
`n`, rather than that of `p + n`. Thus its order-zero quotient retains the original piece `ℳ p`,
even when `p` has negative degree (`TauCeti.PositiveDegrees.shiftedQuotientZeroEquiv`). These
filtered modules provide coefficient spaces on which positive-degree operators can act.

The filtration restricts `TauCeti.DirectSum.degreeTail`; its membership and separatedness use
the ambient homogeneous decomposition. The relative decomposition uses
`TauCeti.DirectSum.Decomposition.restrict` and `DirectSum.IsInternal.comp_equiv`, and
`DirectSum.map_decompose_shift` identifies its projections with the ambient ones. Passing to the
order-`k` quotient tower connects directly to `TauCeti.ModuleTower.quotients`,
`TauCeti.IsCompleteFiltration`, and `TauCeti.PositiveDegrees.completionEquivPi`. No freeness or
finiteness of the homogeneous pieces is required.

Enlarging the support from `p + P` to `q + P`, for `p - q ∈ P`, completes to
`TauCeti.PositiveDegrees.shiftedCoefficientsSupportMap`, which moves relative degrees by `p - q`
(`TauCeti.PositiveDegrees.coe_shiftedCompletionEquivPi_shiftedCoefficientsSupportMap`).

## Attribution

Adapted from `Mei/LinearAlgebra/GradedModule/Shifted/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). Original notice:
Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1 and Definition 2.10.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  arXiv:1411.1394v2, §3.
-/

public section

noncomputable section

namespace TauCeti

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

namespace PositiveDegrees

variable {Γ : Type*} [AddCommGroup Γ]
  (d : PositiveDegrees Γ) (ℳ : Γ → Submodule R M) (p : Γ)

/-- The decreasing filtration on `p + P` by the relative degree `d.degree (q - p)`.
At order zero it is the whole shifted submodule, retaining `ℳ p` even when `p` has negative
degree; at order `k + 1` it restricts to the relative degree submodule above cutoff `k`. -/
def shiftedFiltration (k : ℕ) : Submodule R (shiftedSubmodule ℳ d.monoid p) :=
  (TauCeti.DirectSum.degreeTail ℳ (fun q => d.degree (q - p)) k).comap
    (shiftedSubmodule ℳ d.monoid p).subtype

/-- Each relative filtration term restricts the corresponding ambient degree tail. -/
theorem shiftedFiltration_def (k : ℕ) :
    d.shiftedFiltration ℳ p k =
      (TauCeti.DirectSum.degreeTail ℳ (fun q => d.degree (q - p)) k).comap
        (shiftedSubmodule ℳ d.monoid p).subtype := (rfl)

/-- The relative-degree filtration is decreasing. -/
theorem shiftedFiltration_antitone : Antitone (d.shiftedFiltration ℳ p) :=
  fun _ _ h => Submodule.comap_mono (TauCeti.DirectSum.degreeTail_antitone ℳ _ h)

/-- The shifted filtration remains decreasing after discarding its top term. -/
theorem shiftedFiltration_succ_antitone : Antitone fun k => d.shiftedFiltration ℳ p (k + 1) :=
  (d.shiftedFiltration_antitone ℳ p).comp_monotone (monotone_id.add_const 1)

/-- The order-zero relative filtration term is the whole shifted submodule. -/
@[simp]
theorem shiftedFiltration_zero : d.shiftedFiltration ℳ p 0 = ⊤ := by
  rw [shiftedFiltration_def, Submodule.comap_subtype_eq_top, shiftedSubmodule_def]
  exact iSup_le fun n => TauCeti.DirectSum.le_degreeTail ℳ _
    (by simpa using d.degree_nonneg n.property)

/-- Origin inclusion can only increase relative filtration order. -/
theorem shiftedFiltration_le_comap_shiftedSupportInclusion (q : Γ) (hpq : p - q ∈ d.monoid)
    (k : ℕ) :
    d.shiftedFiltration ℳ p k ≤
      (d.shiftedFiltration ℳ q k).comap
        (shiftedSupportInclusion ℳ d.monoid p q hpq) := by
  have htail : TauCeti.DirectSum.degreeTail ℳ (fun u => d.degree (u - p)) k ≤
      TauCeti.DirectSum.degreeTail ℳ (fun u => d.degree (u - q)) k := by
    apply TauCeti.DirectSum.degreeTail_mono_degree
    intro u
    have he : d.degree (u - q) = d.degree (u - p) + d.degree (p - q) := by
      rw [← map_add]
      congr 1
      abel
    have hnonneg := d.degree_nonneg hpq
    omega
  intro x hx
  rw [d.shiftedFiltration_def, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, coe_shiftedSupportInclusion]
  exact htail hx

section FiltrationDecomposition

variable [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ]

/-- Filtration membership means that all components of smaller relative degree vanish. -/
theorem mem_shiftedFiltration_iff {k : ℕ} {x : shiftedSubmodule ℳ d.monoid p} :
    x ∈ d.shiftedFiltration ℳ p k ↔
      ∀ q, d.degree (q - p) < k → (_root_.DirectSum.decompose ℳ (x : M) q : M) = 0 :=
  TauCeti.DirectSum.mem_degreeTail_iff ℳ _

/-- The relative-degree filtration is separated. -/
theorem iInf_shiftedFiltration_eq_bot :
    (⨅ k, d.shiftedFiltration ℳ p k) = ⊥ := by
  rw [funext (d.shiftedFiltration_def ℳ p), ← Submodule.comap_iInf,
    TauCeti.DirectSum.iInf_degreeTail_eq_bot]
  simp

/-- The successor relative filtration term is the degree submodule of the relative grading.
This identifies shifted completions with the existing degree-completion construction. -/
theorem shiftedFiltration_succ (k : ℕ) :
    d.shiftedFiltration ℳ p (k + 1) =
      d.degreeSubmodule (shiftedGrading ℳ d.monoid p) k := by
  ext x
  rw [mem_shiftedFiltration_iff, d.mem_degreeSubmodule_iff]
  constructor
  · intro hx n hn
    apply Subtype.ext
    have hn' : d.degree n < (k + 1 : ℕ) := by omega
    simpa only [coe_decompose_shiftedGrading, add_sub_cancel_left, ZeroMemClass.coe_zero] using
      hx (p + n) (by simpa only [add_sub_cancel_left] using hn')
  · intro hx q hq
    have he : p + (q - p) = q := by abel
    have hh := congrArg (fun x : shiftedSubmodule ℳ d.monoid p => (x : M))
      (hx (q - p) (by omega))
    simp only [coe_decompose_shiftedGrading, ZeroMemClass.coe_zero] at hh
    rwa [he] at hh

/-- Each successor term of the relative filtration is homogeneous. -/
theorem shiftedFiltration_succ_isHomogeneous (k : ℕ) :
    _root_.DirectSum.SetLike.IsHomogeneous (shiftedGrading ℳ d.monoid p)
      (d.shiftedFiltration ℳ p (k + 1)) := by
  rw [shiftedFiltration_succ]
  exact d.degreeSubmodule_isHomogeneous _ k

/-- A homogeneous coefficient has its specified relative order, unless it is zero. -/
theorem shiftedInclusion_mem_shiftedFiltration_iff
    (n : d.monoid) (x : ℳ (p + n)) (k : ℕ) :
    shiftedInclusion ℳ d.monoid p n x ∈ d.shiftedFiltration ℳ p k ↔
      x = 0 ∨ (k : ℤ) ≤ d.degree n := by
  cases k with
  | zero => simp [d.degree_nonneg n.property]
  | succ k =>
    rw [shiftedFiltration_succ, d.mem_degreeSubmodule_of_mem_iff
      (shiftedGrading ℳ d.monoid p) ((mem_shiftedGrading ℳ d.monoid p).mpr
        (by rw [coe_shiftedInclusion]; exact x.property))]
    have hz : shiftedInclusion ℳ d.monoid p n x = 0 ↔ x = 0 := by
      simp only [Subtype.ext_iff, coe_shiftedInclusion, ZeroMemClass.coe_zero]
    exact or_congr hz (by omega)

/-- A retained homogeneous coefficient belongs to the discarded filtration term
exactly when it is zero. This is the simplifier normal form of the quotient zero test. -/
@[simp]
theorem shiftedInclusion_mem_shiftedFiltration_succ_iff
    (n : d.monoid) (a : ℳ (p + n)) {k : ℕ} (hn : d.degree n ≤ k) :
    shiftedInclusion ℳ d.monoid p n a ∈ d.shiftedFiltration ℳ p (k + 1) ↔
      a = 0 := by
  rw [shiftedInclusion_mem_shiftedFiltration_iff]
  constructor
  · rintro (ha | hd)
    · exact ha
    · omega
  · exact Or.inl

end FiltrationDecomposition

end PositiveDegrees

section Completion

variable {R M Γ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup Γ] (d : PositiveDegrees Γ) (ℳ : Γ → Submodule R M) (p : Γ)

namespace PositiveDegrees

/-- The order-`k` truncation of the shifted submodule, retaining relative degrees at most `k`. -/
abbrev shiftedQuotient (k : ℕ) : Type _ :=
  shiftedSubmodule ℳ d.monoid p ⧸ d.shiftedFiltration ℳ p (k + 1)

/-- The tower of order-`k` truncations of the shifted submodule. -/
abbrev shiftedQuotientTower : ModuleTower R :=
  ModuleTower.quotients (fun k => d.shiftedFiltration ℳ p (k + 1))
    (d.shiftedFiltration_succ_antitone ℳ p)

/-- The completed module supported on `p + P`, with completion taken in relative degree. -/
abbrev ShiftedCoefficients : Type _ := (d.shiftedQuotientTower ℳ p).lim

/-- The induced filtration on the completed shifted module is complete and separated. -/
theorem isCompleteFiltration_shiftedCoefficients :
    IsCompleteFiltration (d.shiftedQuotientTower ℳ p).limFiltration :=
  (d.shiftedQuotientTower ℳ p).isCompleteFiltration_lim

variable [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ]

/-- The canonical map from the shifted submodule into its relative-degree completion is
injective, because the relative-degree filtration is separated. -/
theorem toLimQuotients_shiftedFiltration_injective :
    Function.Injective (ModuleTower.toLimQuotients
      (fun k => d.shiftedFiltration ℳ p (k + 1))
      (d.shiftedFiltration_succ_antitone ℳ p)) := by
  rw [ModuleTower.toLimQuotients_injective_iff]
  apply le_antisymm _ bot_le
  rw [← d.iInf_shiftedFiltration_eq_bot ℳ p]
  refine le_iInf fun k => ?_
  cases k with
  | zero => simp
  | succ k => exact iInf_le _ k

private def shiftedBaseProj : shiftedSubmodule ℳ d.monoid p →ₗ[R] ℳ p :=
  (homogeneousProj ℳ p).comp (shiftedSubmodule ℳ d.monoid p).subtype

private theorem ker_shiftedBaseProj :
    LinearMap.ker (d.shiftedBaseProj ℳ p) = d.shiftedFiltration ℳ p 1 := by
  ext x
  rw [LinearMap.mem_ker, shiftedBaseProj, LinearMap.comp_apply,
    Submodule.subtype_apply, homogeneousProj_apply, d.mem_shiftedFiltration_iff ℳ p]
  simp only [Subtype.ext_iff, ZeroMemClass.coe_zero]
  constructor
  · intro hx q hq
    by_cases hmem : q - p ∈ d.monoid
    · have h0 : q - p = 0 :=
        (d.degree_eq_zero_iff hmem).mp (le_antisymm (by omega) (d.degree_nonneg hmem))
      have hqp : q = p := sub_eq_zero.mp h0
      exact hqp ▸ hx
    · exact (mem_shiftedSubmodule_iff ℳ d.monoid p).mp x.property q hmem
  · intro hx
    exact hx p (by simp)

private theorem shiftedBaseProj_surjective :
    Function.Surjective (d.shiftedBaseProj ℳ p) := by
  intro a
  refine ⟨Submodule.inclusion (le_shiftedSubmodule_zero ℳ d.monoid p) a, ?_⟩
  rw [shiftedBaseProj, LinearMap.comp_apply,
    Submodule.subtype_apply, homogeneousProj_apply]
  apply Subtype.ext
  exact _root_.DirectSum.decompose_of_mem_same ℳ a.property

/-- The order-zero truncation of the shifted submodule recovers the base piece `ℳ p`,
even when `p` has negative degree. -/
def shiftedQuotientZeroEquiv : d.shiftedQuotient ℳ p 0 ≃ₗ[R] ℳ p :=
  (Submodule.quotEquivOfEq _ _ (d.ker_shiftedBaseProj ℳ p).symm).trans
    ((d.shiftedBaseProj ℳ p).quotKerEquivOfSurjective (d.shiftedBaseProj_surjective ℳ p))

/-- The order-zero equivalence evaluates on a class by taking the ambient `p`-component. -/
@[simp]
theorem shiftedQuotientZeroEquiv_mk (x : shiftedSubmodule ℳ d.monoid p) :
    d.shiftedQuotientZeroEquiv ℳ p (Submodule.Quotient.mk x) =
      _root_.DirectSum.decompose ℳ (x : M) p := by
  simp only [shiftedQuotientZeroEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [shiftedBaseProj, LinearMap.comp_apply, Submodule.subtype_apply, homogeneousProj_apply]

/-- The inverse order-zero equivalence embeds `ℳ p` into the order-zero truncation. -/
@[simp]
theorem shiftedQuotientZeroEquiv_symm_apply (a : ℳ p) :
    (d.shiftedQuotientZeroEquiv ℳ p).symm a =
      Submodule.Quotient.mk (Submodule.inclusion (le_shiftedSubmodule_zero ℳ d.monoid p) a) := by
  apply (d.shiftedQuotientZeroEquiv ℳ p).injective
  rw [LinearEquiv.apply_symm_apply, shiftedQuotientZeroEquiv_mk]
  apply Subtype.ext
  exact (_root_.DirectSum.decompose_of_mem_same ℳ a.property).symm

/-- The relative-degree completion of the shifted submodule is linearly equivalent to the
product of its relative homogeneous pieces. -/
def shiftedCompletionEquivPi :
    d.ShiftedCoefficients ℳ p ≃ₗ[R] ∀ n, shiftedGrading ℳ d.monoid p n :=
  d.completionEquivPi (shiftedGrading ℳ d.monoid p)
    (fun k => d.shiftedFiltration ℳ p (k + 1))
    (d.shiftedFiltration_succ_antitone ℳ p)
    (d.shiftedFiltration_succ ℳ p)
    (fun _ hn => shiftedGrading_eq_bot ℳ d.monoid p hn)

local notation "J" => (fun k : ℕ => d.shiftedFiltration ℳ p (k + 1))
local notation "hJ" => d.shiftedFiltration_succ_antitone ℳ p

/-- Coordinates are the completed homogeneous components in relative degree. -/
@[simp]
theorem shiftedCompletionEquivPi_apply (x : d.ShiftedCoefficients ℳ p) (n : Γ) :
    d.shiftedCompletionEquivPi ℳ p x n =
      d.completionComponent (shiftedGrading ℳ d.monoid p) J hJ
        (d.shiftedFiltration_succ ℳ p) n x := by
  rw [shiftedCompletionEquivPi, completionEquivPi_apply]

/-- The canonical map into the completion preserves every relative component. -/
theorem shiftedCompletionEquivPi_of (x : shiftedSubmodule ℳ d.monoid p) (n : Γ) :
    d.shiftedCompletionEquivPi ℳ p (ModuleTower.toLimQuotients J hJ x) n =
      _root_.DirectSum.decompose (shiftedGrading ℳ d.monoid p) x n := by
  rw [shiftedCompletionEquivPi_apply, completionComponent_of]

/-- Projection of the inverse sums exactly the coefficients retained by the cutoff. -/
@[simp↓]
theorem projection_shiftedCompletionEquivPi_symm
    (x : ∀ n, shiftedGrading ℳ d.monoid p n) (k : ℕ) :
    (d.shiftedQuotientTower ℳ p).limπ k ((d.shiftedCompletionEquivPi ℳ p).symm x) =
      ModuleTower.quotientsπ J hJ k
        (∑ n ∈ (d.finite_cutoff k).toFinset, (x n : shiftedSubmodule ℳ d.monoid p)) :=
  by rw [shiftedCompletionEquivPi, projection_completionEquivPi_symm]

section SupportMap

variable (q : Γ) (hpq : p - q ∈ d.monoid)

/-- Enlarging the support `p + P` to `q + P` induces a map of completed shifted coefficients.
It is the completion of the support inclusion, which shifts relative degree by `p - q` and so
never lowers the relative filtration order. -/
def shiftedCoefficientsSupportMap : d.ShiftedCoefficients ℳ p →ₗ[R] d.ShiftedCoefficients ℳ q :=
  ModuleTower.limQuotientsMap (d.shiftedFiltration_succ_antitone ℳ p)
    (d.shiftedFiltration_succ_antitone ℳ q) (shiftedSupportInclusion ℳ d.monoid p q hpq)
    fun k => ⟨k, d.shiftedFiltration_le_comap_shiftedSupportInclusion ℳ p q hpq (k + 1)⟩

omit [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ] in
/-- The completed support map is the completion of the support inclusion. -/
theorem shiftedCoefficientsSupportMap_def :
    d.shiftedCoefficientsSupportMap ℳ p q hpq =
      ModuleTower.limQuotientsMap (d.shiftedFiltration_succ_antitone ℳ p)
        (d.shiftedFiltration_succ_antitone ℳ q) (shiftedSupportInclusion ℳ d.monoid p q hpq)
        fun k => ⟨k, d.shiftedFiltration_le_comap_shiftedSupportInclusion ℳ p q hpq (k + 1)⟩ :=
  (rfl)

omit [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ] in
/-- The completed support map extends the support inclusion. -/
@[simp]
theorem shiftedCoefficientsSupportMap_toLimQuotients (x : shiftedSubmodule ℳ d.monoid p) :
    d.shiftedCoefficientsSupportMap ℳ p q hpq
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p) x) =
      ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ q)
        (shiftedSupportInclusion ℳ d.monoid p q hpq x) :=
  ModuleTower.limQuotientsMap_toLimQuotients _ _ _ _ x

/-- The completed support map shifts relative degrees by `p - q`: its relative degree `m`
coefficient is the relative degree `m - (p - q)` coefficient of the source. -/
theorem coe_shiftedCompletionEquivPi_shiftedCoefficientsSupportMap
    (x : d.ShiftedCoefficients ℳ p) (m : Γ) :
    ((d.shiftedCompletionEquivPi ℳ q (d.shiftedCoefficientsSupportMap ℳ p q hpq x) m :
        shiftedSubmodule ℳ d.monoid q) : M) =
      d.shiftedCompletionEquivPi ℳ p x (m - (p - q)) := by
  have h := d.completionComponent_limQuotientsMap_of_injective (shiftedGrading ℳ d.monoid p)
    J hJ (d.shiftedFiltration_succ ℳ p) d (shiftedGrading ℳ d.monoid q)
    (fun k => d.shiftedFiltration ℳ q (k + 1)) (d.shiftedFiltration_succ_antitone ℳ q)
    (d.shiftedFiltration_succ ℳ q) (shiftedSupportInclusion ℳ d.monoid p q hpq)
    (fun n => p - q + n)
    (fun n y hy => by
      rw [mem_shiftedGrading, coe_shiftedSupportInclusion,
        show q + (p - q + n) = p + n by abel]
      exact (mem_shiftedGrading ℳ d.monoid p).mp hy)
    (fun k => ⟨k, d.shiftedFiltration_le_comap_shiftedSupportInclusion ℳ p q hpq (k + 1)⟩)
    (add_right_injective (p - q)) (m - (p - q)) x
  rw [add_sub_cancel] at h
  rw [shiftedCompletionEquivPi_apply, shiftedCompletionEquivPi_apply,
    shiftedCoefficientsSupportMap_def, h, coe_shiftedSupportInclusion]

end SupportMap

end PositiveDegrees

end Completion

end TauCeti
