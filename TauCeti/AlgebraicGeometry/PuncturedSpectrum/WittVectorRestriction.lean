/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PuncturedSpectrum
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.RingTheory.WittVector.PuncturedSpectrum
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Restrict

/-!
# Vector bundles on the punctured spectrum of a ring of Witt vectors

Let `R` be a perfect local domain of characteristic `p` and Krull dimension at most one, for
instance the tilt `O_C♭` of the ring of integers of a perfectoid field `C`, in which case
`A_inf = W(R)`. A finitely generated `W(R)`-module `M` without `p`-torsion such that `M[1/p]` is
projective defines a vector bundle on the punctured spectrum of `W(R)`, the complement of the closed
point in `Spec W(R)`.

The ring `W(R)` is usually not Noetherian and `M` is not assumed to be finitely presented; see
`TauCeti.RingTheory.WittVector.PuncturedSpectrum` for the module-theoretic argument.

## Main results

* `TauCeti.AlgebraicGeometry.isFiniteLocallyFree_restrict_tilde_puncturedSpectrum_wittVector`: the
  restriction of the sheaf associated with `M` to the punctured spectrum is finite locally free.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 4.10.
-/

public section

open AlgebraicGeometry IsLocalRing TauCeti.IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Vector bundles on the punctured spectrum of `W(R)`.** Let `R` be a perfect local domain of
characteristic `p` and Krull dimension at most one, for instance `O_C♭`, and let `M` be a finitely
generated `W(R)`-module without `p`-torsion such that `M[1/p]` is projective over `W(R)[1/p]`. Then
the sheaf on `Spec W(R)` associated with `M` restricts to a finite locally free sheaf on the
punctured spectrum. -/
theorem isFiniteLocallyFree_restrict_tilde_puncturedSpectrum_wittVector (p : ℕ) [Fact p.Prime]
    (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [IsDomain R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] (M : ModuleCat.{u} (WittVector p R)) [Module.Finite (WittVector p R) M]
    (hM : IsSMulRegular M (p : WittVector p R))
    [Module.Projective (Localization.Away (p : WittVector p R))
      (LocalizedModule.Away (p : WittVector p R) M)] :
    Scheme.Modules.isFiniteLocallyFree (puncturedSpectrum (WittVector p R)).toScheme
      ((tilde (R := .of (WittVector p R)) M).restrict (puncturedSpectrum (WittVector p R)).ι) := by
  refine isFiniteLocallyFree_restrict_tilde (R := .of (WittVector p R)) M _ fun x hx ↦ ?_
  -- A point other than the closed one lies in `D(f)` for some `f` in the maximal ideal.
  obtain ⟨f, hf, hfx⟩ : ∃ f ∈ maximalIdeal (WittVector p R), f ∉ x.asIdeal := by
    by_contra! h
    exact (mem_puncturedSpectrum_iff _ x).mp hx
      (PrimeSpectrum.ext ((le_maximalIdeal x.isPrime.ne_top).antisymm h))
  refine ⟨f, hfx, fun y hy ↦ (mem_puncturedSpectrum_iff _ y).mpr ?_, inferInstance,
    WittVector.projective_localizedModule_away_of_mem_maximalIdeal hM hf⟩
  rintro rfl
  exact hy hf

end TauCeti.AlgebraicGeometry

end
