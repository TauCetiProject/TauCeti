/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
public import TauCeti.NumberTheory.NumberField.PlacesOver.LocalDegree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree

/-!
# Local degree and the degree of a completion

For a finite place `v` of a number field `K` above `p`,
`AbsoluteValue.Place.localDegree_eq_ofNat_finrank_padic` identifies the supernatural local
degree at `v` with the local field degree `[K_v : ℚ_p]`.

This degree is unchanged if we take the completion of `ℚ` at `(p)` as the base field
(`IsDedekindDomain.HeightOneSpectrum.finrank_padic_eq_finrank_adicCompletion`) and equals the
product of the ramification index and the residue degree
(`IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion`).
-/

public section

open NumberField
open TauCeti (Supernatural)

namespace AbsoluteValue.Place

open scoped AdicCompletionExtension

variable {K : Type*} [Field K] [NumberField K] (v : Place K) (hv : IsNonarchimedean v.val)
  {p : ℕ} [Fact p.Prime]

/-- At a place of a number field above `p`, the absolute local degree is the dimension of
the completion over the `p`-adic numbers. -/
theorem localDegree_eq_ofNat_finrank_padic (hp : v.val.under ℚ = Rat.AbsoluteValue.padic p) :
    let u := (finitePlaceEquiv K ⟨v, hv⟩).maximalIdeal
    have := (v.maximalIdeal_liesOver_iff_under_eq_padic hv).mpr hp
    letI := u.finitePadicExtensionOfLiesOver p
    v.localDegree hv = Supernatural.ofNat
      ⟨Module.finrank ℚ_[p] (u.adicCompletion K), Module.finrank_pos⟩ := by
  let u := (finitePlaceEquiv K ⟨v, hv⟩).maximalIdeal
  have : Finite (𝓞 K ⧸ u.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
  have := (v.maximalIdeal_liesOver_iff_under_eq_padic hv).mpr hp
  rw [localDegree_eq_ofNat_localDegree_finitePlaceEquiv]
  apply congrArg Supernatural.ofNat
  apply Subtype.ext
  simp only [FinitePlace.localDegree_def,
    IsDedekindDomain.HeightOneSpectrum.finrank_padic_eq_finrank_adicCompletion,
    IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion]

end AbsoluteValue.Place
