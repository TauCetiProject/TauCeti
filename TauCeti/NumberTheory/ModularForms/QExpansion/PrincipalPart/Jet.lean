/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart.Basic
public import TauCeti.RingTheory.LaurentSeries.Module.JetAction
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-!
# Principal parts at a cusp as finite jets

Let `f : ℍ → ℂ` have an `h`-periodic meromorphic cusp germ whose Laurent expansion
`laurentQExpansion h f` has no term below `q^a`, `a ≤ 0`. Its *principal jet*
`principalJet h a f _` is the class of that expansion in the finite-jet module
`latticeQuotient ℂ ℂ a 1 = q^a ℂ⟦q⟧ / q ℂ⟦q⟧`. The window `[a, 1)` keeps the degree-`0`
coefficient, matching the inclusive convention of `principalPart`, which records the
coefficients in degrees `-n` for `n ≥ 0`. Its coordinates are exactly those principal
coefficients (`latticeQuotientEquiv_principalJet`), and two principal jets agree exactly when the
principal parts agree (`principalJet_eq_principalJet_iff`).

* **Holomorphic multipliers.** If the cusp function of `g` is analytic at `0`, then the principal
  jet of `g f` is `qExpansion h g` acting on the principal jet of `f` (`principalJet_mul`). The
  action factors through the jets modulo `q ^ (1 - a)`, so the principal part of `g f` depends
  only on the principal part of `f` and the first `1 - a` coefficients of `g`
  (`principalPart_mul_eq_of_trunc_eq`). With the degree-`0` coefficient kept, `1 - a` coefficients
  are needed, not `-a`. This is a statement about holomorphic multipliers only: the principal
  part of a product of two series with poles also depends on their positive coefficients.
* **Translation.** Translating by `x` rescales the principal jet by `𝕢 h x`
  (`principalJet_vadd`).
* **Refining the period.** Passing from period `h` to `d h` expands the principal jet,
  `q ↦ qᵈ`, into the window `[d a, 1)` (`principalJet_pnat_mul`).

## Main definitions

* `TauCeti.UpperHalfPlane.principalJet`: the class of the Laurent expansion in the window
  `[a, 1)`.

## Main results

* `TauCeti.UpperHalfPlane.latticeQuotientEquiv_principalJet`,
  `TauCeti.UpperHalfPlane.principalJet_eq_principalJet_iff`: coordinates and principal parts.
* `TauCeti.UpperHalfPlane.principalJet_mul`,
  `TauCeti.UpperHalfPlane.principalPart_mul_eq_of_trunc_eq`: holomorphic multipliers.
* `TauCeti.UpperHalfPlane.principalJet_vadd`, `TauCeti.UpperHalfPlane.principalJet_pnat_mul`:
  translation and change of period.
-/

public noncomputable section

open UpperHalfPlane Function PowerSeries
open scoped LaurentSeries PowerSeries

namespace TauCeti.UpperHalfPlane

open TauCeti.HahnModule _root_.HahnModule

variable {h : ℝ} {f g : ℍ → ℂ} {a : ℤ}

/-- The pole bound `a`: the Laurent expansion, read in the Hahn module, lies in the lattice at
`a` exactly when its order is at least `a`. -/
theorem of_laurentQExpansion_mem_lattice_iff :
    of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a ↔
      (a : WithTop ℤ) ≤ (laurentQExpansion h f).orderTop := by
  rw [mem_lattice_iff_le_orderTop, Equiv.symm_apply_apply]

/-- The **principal jet** of `f` at period `h`, for a pole bound `a`: the class of the Laurent
expansion in the window `[a, 1)`, which keeps the degree-`0` coefficient. -/
def principalJet (h : ℝ) (a : ℤ) (f : ℍ → ℂ)
    (hf : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a) :
    latticeQuotient ℂ ℂ a 1 :=
  Submodule.Quotient.mk ⟨_, hf⟩

/-- The coordinates of the principal jet are the principal coefficients: the coordinate in degree
`k ≤ 0` is `principalPart h f (-k)`. -/
theorem latticeQuotientEquiv_principalJet (hf : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a)
    (k : Finset.Ico a 1) :
    latticeQuotientEquiv ℂ ℂ a 1 (principalJet h a f hf) k =
      principalPart h f (-(k : ℤ)).toNat := by
  have hk : (k : ℤ) < 1 := (Finset.mem_Ico.mp k.property).2
  rw [principalJet, latticeQuotientEquiv_mk, principalPart_apply, Equiv.symm_apply_apply,
    Int.toNat_of_nonneg (by omega), neg_neg]

/-- Two principal jets with the same pole bound agree exactly when the principal parts agree. -/
theorem principalJet_eq_principalJet_iff {f' : ℍ → ℂ}
    (hf : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a)
    (hf' : of ℂ (laurentQExpansion h f') ∈ lattice ℂ ℂ a) :
    principalJet h a f hf = principalJet h a f' hf' ↔ principalPart h f = principalPart h f' := by
  rw [← (latticeQuotientEquiv ℂ ℂ a 1).injective.eq_iff, funext_iff]
  simp only [latticeQuotientEquiv_principalJet]
  constructor
  · intro H
    ext n
    by_cases hn : a ≤ -(n : ℤ)
    · have := H ⟨-(n : ℤ), Finset.mem_Ico.mpr ⟨hn, by omega⟩⟩
      simpa using this
    · have h1 := ((mem_lattice_iff ℂ ℂ).mp hf) (-(n : ℤ)) (by omega)
      have h2 := ((mem_lattice_iff ℂ ℂ).mp hf') (-(n : ℤ)) (by omega)
      rw [Equiv.symm_apply_apply] at h1 h2
      rw [principalPart_apply, principalPart_apply, h1, h2]
  · intro H k
    rw [H]

/-! ### Holomorphic multipliers -/

/-- For `g` holomorphic at the cusp, the Laurent expansion of `g f`, read in the Hahn module, is
`qExpansion h g` acting on that of `f`. -/
theorem of_laurentQExpansion_mul (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    of ℂ (laurentQExpansion h (g * f)) = qExpansion h g • of ℂ (laurentQExpansion h f) := by
  apply (of ℂ).symm.injective
  rw [of_symm_powerSeries_smul, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    laurentQExpansion_mul hg.meromorphicAt hf, laurentQExpansion_of_analyticAt hg]

/-- Multiplying by a function holomorphic at the cusp keeps the pole bound. -/
theorem of_laurentQExpansion_mul_mem_lattice (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (hf : MeromorphicAt (cuspFunction h f) 0) (ha : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a) :
    of ℂ (laurentQExpansion h (g * f)) ∈ lattice ℂ ℂ a := by
  rw [of_laurentQExpansion_mul hg hf]
  exact (mem_powerSeriesLattice ℂ ℂ).mp
    ((powerSeriesLattice ℂ ℂ a).smul_mem _ ((mem_powerSeriesLattice ℂ ℂ).mpr ha))

/-- **Holomorphic multipliers act on principal jets.** If the cusp function of `g` is analytic at
`0`, the principal jet of `g f` is `qExpansion h g` acting on the principal jet of `f`. -/
theorem principalJet_mul (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (hf : MeromorphicAt (cuspFunction h f) 0) (ha : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a) :
    principalJet h a (g * f) (of_laurentQExpansion_mul_mem_lattice hg hf ha) =
      qExpansion h g • principalJet h a f ha := by
  rw [principalJet, principalJet, smul_latticeQuotient_mk]
  congr 1
  exact Subtype.ext (of_laurentQExpansion_mul hg hf)

/-- **The principal part of a holomorphic multiple.** Let `f` and `f'` have pole order at most
`-a` and the same principal part, and let `g` and `g'` be holomorphic at the cusp with the same
first `1 - a` expansion coefficients. Then `g f` and `g' f'` have the same principal part. -/
theorem principalPart_mul_eq_of_trunc_eq {f' g' : ℍ → ℂ} (hg : AnalyticAt ℂ (cuspFunction h g) 0)
    (hg' : AnalyticAt ℂ (cuspFunction h g') 0) (hf : MeromorphicAt (cuspFunction h f) 0)
    (hf' : MeromorphicAt (cuspFunction h f') 0)
    (ha : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a)
    (ha' : of ℂ (laurentQExpansion h f') ∈ lattice ℂ ℂ a)
    (hpp : principalPart h f = principalPart h f')
    (htr : trunc (1 - a).toNat (qExpansion h g) = trunc (1 - a).toNat (qExpansion h g')) :
    principalPart h (g * f) = principalPart h (g' * f') := by
  have hb : (1 : ℤ) ≤ a + ((1 - a).toNat : ℕ) := by omega
  refine (principalJet_eq_principalJet_iff (of_laurentQExpansion_mul_mem_lattice hg hf ha)
    (of_laurentQExpansion_mul_mem_lattice hg' hf' ha')).mp ?_
  calc principalJet h a (g * f) _ = qExpansion h g • principalJet h a f ha :=
        principalJet_mul hg hf ha
    _ = qExpansion h g • principalJet h a f' ha' := by
        rw [(principalJet_eq_principalJet_iff ha ha').mpr hpp]
    _ = (trunc (1 - a).toNat (qExpansion h g) : ℂ⟦X⟧) • principalJet h a f' ha' :=
        (trunc_smul_latticeQuotient hb _ _).symm
    _ = (trunc (1 - a).toNat (qExpansion h g') : ℂ⟦X⟧) • principalJet h a f' ha' := by rw [htr]
    _ = qExpansion h g' • principalJet h a f' ha' := trunc_smul_latticeQuotient hb _ _
    _ = principalJet h a (g' * f') _ := (principalJet_mul hg' hf' ha').symm

/-! ### Translation and change of period -/

/-- Translating `f` by `x` keeps the pole bound. -/
theorem of_laurentQExpansion_vadd_mem_lattice (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ)
    (ha : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a) :
    of ℂ (laurentQExpansion h fun τ ↦ f (x +ᵥ τ)) ∈ lattice ℂ ℂ a := by
  rw [laurentQExpansion_vadd hh hfper hf x, ← rescale_of]
  exact (rescale_mem_lattice_iff _ _ a).mpr ha

/-- **Translation rescales the principal jet** by `𝕢 h x`. -/
theorem principalJet_vadd (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ)
    (ha : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a) :
    principalJet h a (fun τ ↦ f (x +ᵥ τ))
        (of_laurentQExpansion_vadd_mem_lattice hh hfper hf x ha) =
      latticeQuotientRescale ℂ (Units.mk0 (Periodic.qParam h x) (Periodic.qParam_ne_zero _)) a 1
        (principalJet h a f ha) := by
  rw [principalJet, principalJet, latticeQuotientRescale_mk]
  congr 1
  apply Subtype.ext
  change of ℂ (laurentQExpansion h fun τ ↦ f (x +ᵥ τ)) =
    _root_.HahnModule.rescale ℂ _ (of ℂ (laurentQExpansion h f))
  rw [rescale_of, laurentQExpansion_vadd hh hfper hf x]

/-- Refining the period from `h` to `d h` moves the pole bound from `a` to `d a`. -/
theorem of_laurentQExpansion_pnat_mul_mem_lattice (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (d : ℕ+)
    (ha : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a) :
    of ℂ (laurentQExpansion ((d : ℕ) * h) f) ∈ lattice ℂ ℂ ((d : ℤ) * a) := by
  rw [laurentQExpansion_pnat_mul hfper hf d, ← expandHahn_of]
  exact expandHahn_mem_lattice d ha

/-- **Refining the period expands the principal jet**, `q ↦ qᵈ`, into the window `[d a, 1)`. -/
theorem principalJet_pnat_mul (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (d : ℕ+)
    (ha : of ℂ (laurentQExpansion h f) ∈ lattice ℂ ℂ a) :
    principalJet ((d : ℕ) * h) ((d : ℤ) * a) f
        (of_laurentQExpansion_pnat_mul_mem_lattice hfper hf d ha) =
      latticeQuotientExpand d a (by rw [mul_one]; exact_mod_cast d.pos)
        (principalJet h a f ha) := by
  rw [principalJet, principalJet, latticeQuotientExpand_mk]
  congr 1
  apply Subtype.ext
  change of ℂ (laurentQExpansion ((d : ℕ) * h) f) = expandHahn d (of ℂ (laurentQExpansion h f))
  rw [expandHahn_of, laurentQExpansion_pnat_mul hfper hf d]

end TauCeti.UpperHalfPlane
