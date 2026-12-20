/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.DirectSum.Supported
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

section Monoid

variable {Γ : Type*} [AddZeroClass Γ]
  (ℳ : Γ → Submodule R M) (P : AddSubmonoid Γ) (p : Γ)

/-- The submodule supported in the translate `p + P`. -/
def shiftedSubmodule : Submodule R M := ⨆ n : P, ℳ (p + n)

/-- The shifted submodule is the sum of its allowed homogeneous pieces. -/
theorem shiftedSubmodule_def :
    shiftedSubmodule ℳ P p = ⨆ n : P, ℳ (p + n) := (rfl)

/-- The support is the image of the monoid under translation by the base degree. -/
theorem shiftedSubmodule_eq_iSup_image :
    shiftedSubmodule ℳ P p = ⨆ q : (fun n => p + n) '' (P : Set Γ), ℳ q := by
  simp only [shiftedSubmodule_def, iSup_subtype, iSup_image, SetLike.mem_coe]

/-- Every allowed homogeneous piece lies in the shifted module. -/
theorem le_shiftedSubmodule {n : Γ} (hn : n ∈ P) : ℳ (p + n) ≤ shiftedSubmodule ℳ P p :=
  le_iSup (fun n : P => ℳ (p + n)) ⟨n, hn⟩

/-- The base homogeneous piece at degree `p` lies in the shifted module. -/
theorem le_shiftedSubmodule_zero : ℳ p ≤ shiftedSubmodule ℳ P p := by
  simpa only [add_zero] using le_shiftedSubmodule ℳ P p P.zero_mem

/-- Include an allowed homogeneous coefficient in the shifted module. -/
def shiftedInclusion (n : P) : ℳ (p + n) →ₗ[R] shiftedSubmodule ℳ P p :=
  Submodule.inclusion (le_shiftedSubmodule ℳ P p n.property)

@[simp]
theorem coe_shiftedInclusion (n : P) (x : ℳ (p + n)) :
    (shiftedInclusion ℳ P p n x : M) = x := (rfl)

/-- Relative degree `n` is ambient degree `p + n` in the shifted submodule. -/
def shiftedGrading (n : Γ) : Submodule R (shiftedSubmodule ℳ P p) :=
  (ℳ (p + n)).comap (shiftedSubmodule ℳ P p).subtype

/-- Each relative homogeneous piece is the inverse image of its ambient piece. -/
theorem shiftedGrading_def (n : Γ) :
    shiftedGrading ℳ P p n =
      (ℳ (p + n)).comap (shiftedSubmodule ℳ P p).subtype := (rfl)

/-- Relative homogeneity is ambient homogeneity after adding `p`. -/
@[simp]
theorem mem_shiftedGrading {n : Γ} {x : shiftedSubmodule ℳ P p} :
    x ∈ shiftedGrading ℳ P p n ↔ (x : M) ∈ ℳ (p + n) := (Iff.rfl)

/-- The shifted submodule is stable under every ambient homogeneous projection. -/
theorem shiftedSubmodule_isHomogeneous [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ] :
    _root_.DirectSum.SetLike.IsHomogeneous ℳ (shiftedSubmodule ℳ P p) := by
  rw [shiftedSubmodule_eq_iSup_image]
  exact
    TauCeti.DirectSum.isHomogeneous_iSup ℳ ((fun n => p + n) '' (P : Set Γ))

/-- Relative homogeneous pieces outside the allowed monoid vanish. -/
@[simp]
theorem shiftedGrading_eq_bot [IsLeftCancelAdd Γ] [DecidableEq Γ]
    [_root_.DirectSum.Decomposition ℳ] {n : Γ} (hn : n ∉ P) :
    shiftedGrading ℳ P p n = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (Submodule.mem_bot R).mpr
  apply Subtype.ext
  have hmem : (x : M) ∈ ⨆ q : (fun m => p + m) '' (P : Set Γ), ℳ q := by
    rw [← shiftedSubmodule_eq_iSup_image]; exact x.property
  have hnot : p + n ∉ (fun m => p + m) '' (P : Set Γ) := by
    rintro ⟨m, hm, hmn⟩
    exact hn ((add_left_cancel hmn) ▸ hm)
  have hz := (TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero ℳ _).mp hmem (p + n) hnot
  simpa only [_root_.DirectSum.decompose_of_mem_same ℳ ((mem_shiftedGrading ℳ P p).mp hx),
    ZeroMemClass.coe_zero] using hz

end Monoid

section Decomposition

variable {Γ : Type*} [AddGroup Γ]
  (ℳ : Γ → Submodule R M) (P : AddSubmonoid Γ) (p : Γ)
  [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ]

/-- The ambient direct-sum decomposition induces the relative grading on `p + P`. -/
instance instDecompositionShiftedGrading :
    _root_.DirectSum.Decomposition (shiftedGrading ℳ P p) := by
  let 𝓝 := fun q => (ℳ q).comap (shiftedSubmodule ℳ P p).subtype
  letI : _root_.DirectSum.Decomposition 𝓝 := TauCeti.DirectSum.Decomposition.restrict ℳ 𝓝
    (shiftedSubmodule ℳ P p).subtype Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun q x => ⟨⟨_, shiftedSubmodule_isHomogeneous ℳ P p q x.property⟩, rfl⟩)
  apply _root_.DirectSum.IsInternal.chooseDecomposition
  rw [funext (shiftedGrading_def ℳ P p)]
  exact (_root_.DirectSum.Decomposition.isInternal 𝓝).comp_equiv (Equiv.addLeft p)

/-- Relative homogeneous projections agree with ambient projections. -/
@[simp]
theorem coe_decompose_shiftedGrading (x : shiftedSubmodule ℳ P p) (n : Γ) :
    ((_root_.DirectSum.decompose (shiftedGrading ℳ P p) x n : shiftedSubmodule ℳ P p) : M) =
      _root_.DirectSum.decompose ℳ (x : M) (p + n) :=
  _root_.DirectSum.map_decompose_shift (shiftedGrading ℳ P p) ℳ
    (shiftedSubmodule ℳ P p).subtype.toAddMonoidHom (fun n => p + n)
    (add_right_injective p) (fun _ _ hx => (mem_shiftedGrading ℳ P p).mp hx) n x

end Decomposition

section SupportInclusion

variable {Γ : Type*} [AddCommGroup Γ]
  (ℳ : Γ → Submodule R M) (P : AddSubmonoid Γ) (p : Γ)

/-- Containment of translates gives containment of their supported modules. -/
theorem shiftedSubmodule_le_of_sub_mem (q : Γ) (hpq : p - q ∈ P) :
    shiftedSubmodule ℳ P p ≤ shiftedSubmodule ℳ P q := by
  rw [shiftedSubmodule_def]
  refine iSup_le fun n => ?_
  have he : q + (p - q + n) = p + n := by abel
  simpa only [he] using le_shiftedSubmodule ℳ P q (P.add_mem hpq n.property)

/-- Include a smaller translated support without changing its ambient coefficients. -/
abbrev shiftedSupportInclusion (q : Γ) (hpq : p - q ∈ P) :
    shiftedSubmodule ℳ P p →ₗ[R] shiftedSubmodule ℳ P q :=
  Submodule.inclusion (shiftedSubmodule_le_of_sub_mem ℳ P p q hpq)

/-- The support inclusion is the identity on ambient coefficients. -/
@[simp]
theorem coe_shiftedSupportInclusion (q : Γ) (hpq : p - q ∈ P) (x : shiftedSubmodule ℳ P p) :
    (shiftedSupportInclusion ℳ P p q hpq x : M) = x := (rfl)

/-- The ambient components outside `p + P` vanish exactly on the shifted module. -/
theorem mem_shiftedSubmodule_iff [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ] {x : M} :
    x ∈ shiftedSubmodule ℳ P p ↔
      ∀ q, q - p ∉ P → (_root_.DirectSum.decompose ℳ x q : M) = 0 := by
  classical
  have h := TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero ℳ
    ((fun n => p + n) '' (P : Set Γ)) (x := x)
  simpa only [shiftedSubmodule_eq_iSup_image, Set.mem_image, SetLike.mem_coe,
    ← eq_sub_iff_add_eq', exists_eq_right] using h

end SupportInclusion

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
  apply top_unique
  intro x _
  have hs : shiftedSubmodule ℳ d.monoid p ≤
      TauCeti.DirectSum.degreeTail ℳ (fun q => d.degree (q - p)) 0 :=
    iSup_le fun n => TauCeti.DirectSum.le_degreeTail ℳ _
      (by simpa using d.degree_nonneg n.property)
  exact hs x.property

/-- Origin inclusion can only increase relative filtration order. -/
theorem shiftedFiltration_le_comap_shiftedSupportInclusion (q : Γ) (hpq : p - q ∈ d.monoid)
    (k : ℕ) :
    d.shiftedFiltration ℳ p k ≤
      (d.shiftedFiltration ℳ q k).comap
        (shiftedSupportInclusion ℳ d.monoid p q hpq) := by
  have htail : TauCeti.DirectSum.degreeTail ℳ (fun u => d.degree (u - p)) k ≤
      TauCeti.DirectSum.degreeTail ℳ (fun u => d.degree (u - q)) k := by
    rw [TauCeti.DirectSum.degreeTail_def]
    refine iSup_le fun u => iSup_le fun hu => ?_
    apply TauCeti.DirectSum.le_degreeTail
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
      (shiftedGrading ℳ d.monoid p) ((mem_shiftedGrading ℳ d.monoid p).mpr x.property)]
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

end PositiveDegrees

end Completion

end TauCeti
