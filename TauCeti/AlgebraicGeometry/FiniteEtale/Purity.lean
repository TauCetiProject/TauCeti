/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.FiniteEtale.FiniteNormal
import TauCeti.AlgebraicGeometry.FiniteEtale.Lefschetz
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.Purity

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

In dimension `d ≥ 3` the proof is by induction on `d`. For `f ∈ 𝔪 \ 𝔪²` the quotient `A ⧸ (f)`
is regular of dimension `d - 1 ≥ 2`, so purity holds for it by induction, while `A` has depth
`d ≥ 3` and `f` is `A`-regular. The local Lefschetz extension theorem
(`TauCeti.IsLocalRing.purityHolds_of_purityHolds_quotient_span_singleton`) then gives purity for
`A`.

## Main results

* `TauCeti.IsLocalRing.purityHolds_of_ringKrullDim_eq_two`: purity holds for a regular local ring
  of dimension two.
* `TauCeti.IsLocalRing.purityHolds_of_isRegularLocalRing`: purity holds for every regular local
  ring of dimension at least two.

## References

* [The Stacks Project, Lemma 58.21.3](https://stacks.math.columbia.edu/tag/0BMA), part (1).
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
  have hdepth : (n + 3 : ℕ∞) ≤ depth (ModuleCat.of A A) := by
    have := TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim (R := A)
    rw [hA] at this
    exact (WithBot.coe_inj.mp this).ge
  -- Cut `A` by a parameter `f ∈ 𝔪 \ 𝔪²`.
  obtain ⟨f, hfm, hf2, -⟩ :=
    TauCeti.IsLocalRing.exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := A)
      (by rw [hA]; exact_mod_cast n.succ_pos.trans_le (by omega))
  have := TauCeti.IsRegularLocalRing.quotient_span_singleton hfm hf2
  have hf : IsSMulRegular A f := IsSMulRegular.of_ne_zero fun h ↦ hf2 (h ▸ zero_mem _)
  -- `A ⧸ (f)` is regular of dimension `n + 2`, so purity holds for it, hence for `A`.
  have hAf : ringKrullDim (A ⧸ Ideal.span {f}) = (n + 2 : ℕ) := by
    have := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hf
      ((ringJacobson_eq_maximalIdeal A).ge hfm)
    rw [hA, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at this
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    norm_cast at this ⊢
    omega
  exact purityHolds_of_purityHolds_quotient_span_singleton hf
    (le_trans (by norm_cast; omega) hdepth) (ih _ hAf)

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
