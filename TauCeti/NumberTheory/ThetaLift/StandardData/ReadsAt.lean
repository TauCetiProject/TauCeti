/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt

/-!
# The standard row datum read at a set of places

Let `π : 𝔸_f → F` read a set `A` of finite places (`TauCeti.ReadsAt O A π`), where every local
integer ring is compact. Then `F` is a topological ring and `O` is a compact open subring, so the
standard row datum of an integral `b × n` matrix `s` and a locally constant character `χ` of `O`
is a compactly supported locally constant function on `F^{a × n}`
(`Subring.standardRowSchwartzBruhat`). This file packages it with these facts supplied by `π`.

## Main definitions

* `TauCeti.ReadsAt.standardRowSchwartzBruhat`: the standard row datum read at `A`.

## Main results

* `TauCeti.ReadsAt.standardRowSchwartzBruhat_apply`: its value at `x` is the standard row datum of
  `s` at `x`, both read in the coordinates `σ : b ⊕ a ≃ n`.
-/

public section

noncomputable section

open IsDedekindDomain Matrix

namespace TauCeti

namespace ReadsAt

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {F : Type*} [CommRing F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum R)} {π : FiniteAdeleRing R K →+* F}
  [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The **standard row datum read at `A`**: for `π` reading `A`, the standard row datum of an
integral `b × n` matrix `s` and a locally constant character `χ` of `O`, as a compactly supported
locally constant function on `F^{a × n}`. It sends `x` to `χ(det (s; x))⁻¹` if `x` is integral
and `(s; x)` is invertible over `O`, and to `0` otherwise, the columns being ordered by
`σ : b ⊕ a ≃ n`. -/
def standardRowSchwartzBruhat (h : ReadsAt O A π) (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)
    (σ : b ⊕ a ≃ n) (s : Matrix b n O) : LocallyConstant.compactlySupported ℂ (a × n → F) ℂ :=
  haveI := h.isTopologicalRing
  O.standardRowSchwartzBruhat h.isOpen h.isCompact χ hχ σ s

/-- The standard row datum read at `A` at `x` is the standard row datum of `s` at `x`, both read
in the coordinates `σ`. -/
@[simp]
theorem standardRowSchwartzBruhat_apply (h : ReadsAt O A π) (χ : MulChar O ℂ)
    (hχ : IsLocallyConstant χ) (σ : b ⊕ a ≃ n) (s : Matrix b n O) (x : a × n → F) :
    (h.standardRowSchwartzBruhat χ hχ σ s : LocallyConstant (a × n → F) ℂ) x =
      O.standardRowDatum χ (s.submatrix id σ) (of fun i j ↦ x (i, σ j)) := by
  have := h.isTopologicalRing
  exact Subring.standardRowSchwartzBruhat_apply O h.isOpen h.isCompact χ hχ σ s x

end ReadsAt

end TauCeti
