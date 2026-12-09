/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.FiniteEtale.FiniteNormal
import TauCeti.AlgebraicGeometry.FiniteEtale.Completion
import TauCeti.AlgebraicGeometry.FiniteEtale.Lefschetz
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.Purity
import TauCeti.RingTheory.Unramified.Normal

/-!
# Purity for regular local rings

A regular local ring `A` of dimension at least two is pure: every finite étale cover of its
punctured spectrum extends to a finite étale scheme over `Spec A`.

A regular local ring is a Noetherian integrally closed domain, so purity for `A` is equivalent to
the algebraic statement that every finite normal torsion-free `A`-algebra which is étale at every
prime not lying over the maximal ideal is étale over `A`
(`TauCeti.IsLocalRing.purityHolds_iff_forall_etale`). In dimension two, such an algebra is free
over `A` by miracle flatness, and a finite free algebra over a Noetherian local ring of dimension
at least two which is unramified away from the closed point is étale by the discriminant criterion
(`TauCeti.Algebra.etale_of_finiteNormal_of_ringKrullDim_eq_two`).

In dimension `d ≥ 3` the proof is by induction on `d`. Purity is detected on the `𝔪`-adic
completion `Â` (`TauCeti.IsLocalRing.extends_iff_completion_extends_of_two_le_depth`), which is
regular of dimension `d`. For `f ∈ 𝔪 \ 𝔪²` the quotient `Â ⧸ (f)` is regular of dimension
`d - 1 ≥ 2`, so purity holds for it by induction, while `Â` has depth `d ≥ 3` and is complete
along the regular element `f`. The local Lefschetz extension theorem for such rings
(`TauCeti.IsLocalRing.purityHolds_of_purityHolds_quotient_of_isAdicComplete`) then gives purity
for `Â`.

The algebraic form follows: a finite torsion-free `A`-algebra `B` whose localizations at maximal
ideals are normal domains, and which is unramified at every prime not lying over the maximal ideal,
is étale over `A`. At such a prime `𝔮`, the heights of `𝔮` and of the prime below it agree by going
down, so `B` is étale over `A` at `𝔮` (`Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`), and
purity for `A` in its algebraic form (`TauCeti.Algebra.etale_of_finiteNormal_of_purityHolds`)
applies.

## Main results

* `TauCeti.IsLocalRing.purityHolds_of_ringKrullDim_eq_two`: purity holds for a regular local ring
  of dimension two.
* `TauCeti.IsLocalRing.purityHolds_of_isRegularLocalRing`: purity holds for every regular local
  ring of dimension at least two.
* `TauCeti.Algebra.etale_of_finiteNormal_of_isRegularLocalRing`: over a regular local ring of
  dimension at least two, a finite torsion-free algebra with normal localizations, unramified at
  every prime not lying over the maximal ideal, is étale.

## References

* [The Stacks Project, Lemma 58.21.3](https://stacks.math.columbia.edu/tag/0BMA), parts (1) and
  (2); part (2) needs `B` torsion free over `A`.
* A. Grothendieck, *Cohomologie locale des faisceaux cohérents et théorèmes de Lefschetz locaux et
  globaux* (SGA 2), Exposé X, Théorème 3.4.
-/

public section

universe u

open IsLocalRing

namespace TauCeti.IsLocalRing

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- **Purity for a two-dimensional regular local ring.** If `A` is a regular local ring of
dimension two, every finite étale cover of the punctured spectrum of `A` extends to a finite étale
scheme over `Spec A`. -/
@[stacks 0BMA "(1) in dimension two"]
theorem purityHolds_of_ringKrullDim_eq_two (hdim : ringKrullDim A = 2) : PurityHolds A := by
  refine (purityHolds_iff_forall_etale hdim.ge).mpr fun B ↦ ?_
  obtain ⟨_, _, hnormal, het⟩ := (finiteNormalPuncturedEtale_iff A _).mp B.property
  exact TauCeti.Algebra.etale_of_finiteNormal_of_ringKrullDim_eq_two hdim (fun 𝔮 _ ↦ hnormal 𝔮)
    fun q _ hq ↦ have := het q hq; inferInstance

/-- The inductive step of purity for regular local rings: if purity holds for regular local rings
of dimension `n + 2`, it holds for those of dimension `n + 3`. -/
private lemma purityHolds_of_ringKrullDim_eq_add_three {n : ℕ}
    (ih : ∀ (B : Type u) [CommRing B] [IsRegularLocalRing B],
      ringKrullDim B = (n + 2 : ℕ) → PurityHolds B)
    (A : Type u) [CommRing A] [IsRegularLocalRing A] (hA : ringKrullDim A = (n + 3 : ℕ)) :
    PurityHolds A := by
  have hdepth (B : Type u) [CommRing B] [IsRegularLocalRing B]
      (hB : ringKrullDim B = (n + 3 : ℕ)) : (n + 3 : ℕ∞) ≤ depth (ModuleCat.of B B) := by
    have := TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim (R := B)
    rw [hB] at this
    exact (WithBot.coe_inj.mp this).ge
  -- The completion `Â` is regular of the same dimension; cut it by a parameter `f ∈ 𝔪 \ 𝔪²`.
  let Â := AdicCompletion (maximalIdeal A) A
  have hÂ : ringKrullDim Â = (n + 3 : ℕ) :=
    (TauCeti.AdicCompletion.ringKrullDim_eq le_rfl).trans hA
  obtain ⟨f, hfm, hf2, -⟩ :=
    TauCeti.IsLocalRing.exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := Â)
      (by rw [hÂ]; exact_mod_cast n.succ_pos.trans_le (by omega))
  have := TauCeti.IsRegularLocalRing.quotient_span_singleton hfm hf2
  have hf : IsSMulRegular Â f := IsSMulRegular.of_ne_zero fun h ↦ hf2 (h ▸ zero_mem _)
  have : IsAdicComplete (Ideal.span {f}) Â := IsAdicComplete.span_singleton_of_mem hfm
  -- `Â ⧸ (f)` is regular of dimension `n + 2`, so purity holds for it, hence for `Â`.
  have hÂf : ringKrullDim (Â ⧸ Ideal.span {f}) = (n + 2 : ℕ) := by
    have := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hf
      ((ringJacobson_eq_maximalIdeal Â).ge hfm)
    rw [hÂ, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at this
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    norm_cast at this ⊢
    omega
  have hpure := purityHolds_of_purityHolds_quotient_of_isAdicComplete hf
    (le_trans (by norm_cast; omega) (hdepth Â hÂ)) (ih _ hÂf)
  -- Purity for `A` is detected on its completion.
  exact (purityHolds_iff A).mpr fun V ↦ (extends_iff_completion_extends_of_two_le_depth
    (le_trans (by norm_cast; omega) (hdepth A hA)) V).mpr ((purityHolds_iff Â).mp hpure _)

/-- **Purity for regular local rings.** If `A` is a regular local ring of dimension at least two,
every finite étale cover of the punctured spectrum of `A` extends to a finite étale scheme over
`Spec A`. -/
@[stacks 0BMA "(1)"]
theorem purityHolds_of_isRegularLocalRing (hdim : 2 ≤ ringKrullDim A) : PurityHolds A := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = d :=
    ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by rw [hd] at hdim; norm_cast at hdim; omega⟩
  induction n generalizing A with
  | zero => exact purityHolds_of_ringKrullDim_eq_two (by simpa using hd)
  | succ n ih =>
    exact purityHolds_of_ringKrullDim_eq_add_three
      (fun B _ _ hB ↦ ih (by rw [hB]; norm_cast; omega) hB) A hd

end TauCeti.IsLocalRing

namespace TauCeti.Algebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsRegularLocalRing A]
  [Module.Finite A B] [Module.IsTorsionFree A B]

/-- **Purity for regular local rings**, algebraic form. Let `A` be a regular local ring of
dimension at least two and `B` a finite torsion-free `A`-algebra whose localizations at maximal
ideals are normal domains. If `B` is unramified over `A` at every prime not lying over the maximal
ideal, then `B` is étale over `A`.

Torsion freeness cannot be dropped: `A × κ(A)` satisfies the other hypotheses and is not étale
(`TauCeti.IsLocalRing.not_etale_prod_residueField`). Nor can the bound on the dimension be lowered:
for `p` odd, `ℤ_(p)[√p]` is unramified over `ℤ_(p)` at its zero ideal, the only prime not lying
over the maximal ideal, but it is not étale over `ℤ_(p)`. -/
@[stacks 0BMA "(2), with B torsion free over A"]
theorem etale_of_finiteNormal_of_isRegularLocalRing (hdim : 2 ≤ ringKrullDim A)
    (hnormal : ∀ (𝔮 : Ideal B) [𝔮.IsMaximal],
      IsDomain (Localization.AtPrime 𝔮) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔮))
    (hunram : ∀ (q : Ideal B) [q.IsPrime], q.under A ≠ maximalIdeal A →
      Algebra.IsUnramifiedAt A q) : Algebra.Etale A B := by
  refine etale_of_finiteNormal_of_purityHolds (IsLocalRing.purityHolds_of_isRegularLocalRing hdim)
    hdim hnormal fun q _ hq ↦ ?_
  -- Off the closed point, unramified is étale, since heights agree by going down.
  have := hunram q hq
  have : IsIntegrallyClosed (Localization.AtPrime (q.under A)) :=
    isIntegrallyClosed_of_isLocalization _ _ (q.under A).primeCompl_le_nonZeroDivisors
  have : q.LiesOver (q.under A) := ⟨rfl⟩
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le (q.under A) q
    (q.height_eq_height_under_of_isIntegral_of_hasGoingDown (R := A)).ge

end TauCeti.Algebra
