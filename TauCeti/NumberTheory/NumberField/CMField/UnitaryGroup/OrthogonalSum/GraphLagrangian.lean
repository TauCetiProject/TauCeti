/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Doubling
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Signature

/-!
# Lagrangians of a doubled space that are graphs

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s` on `ι`,
and `V⁻` its negative, so that the doubled space `V ⊕ V⁻` has Gram matrix `diag(J, −J)`
(`TauCeti.FramedHermitianSpace.neg`). A rational isometry `δ` of `V` gives the graph splitting of
`V ⊕ V⁻`, whose Lagrangian is the graph `{(δ y, y)}`
(`TauCeti.FramedHermitianSpace.graphSplitting`).

This file records when a Lagrangian `L` of `V ⊕ V⁻` is such a graph. The criterion is
linear-algebraic: `L` is the Lagrangian of a graph splitting exactly when the only vector of `L`
supported on `V` is zero
(`TauCeti.FramedHermitianSpace.exists_graphSplitting_lagrangian_eq_iff`). It is the adelic form of
the abstract matrix statement `TauCeti.IsotropicSplitting.exists_lagrangian_graph_eq_iff`, read
through the frame.

This is the structural half of the statement that, for a clean datum, only the Lagrangians of
`V ⊕ V⁻` that are graphs of isometries contribute to the Siegel–Weil formula for the doubled pair:
there the non-graph Lagrangians are discarded by showing they meet `V` nontrivially and so have a
vanishing zero term, which this lemma turns into the graph itself.

## Main results

* `TauCeti.FramedHermitianSpace.exists_graphSplitting_lagrangian_eq_iff`: `L` is the Lagrangian of
  a graph splitting of a rational isometry iff the only vector of `L` supported on `V` is zero.
* `TauCeti.FramedHermitianSpace.exists_graphSplitting_lagrangian_eq_of_forall_sign_eq`: when the
  signs of `s` all agree, `J` is definite, so every Lagrangian of `V ⊕ V⁻` is such a graph.

## Attribution

Adapted from the reduction through `New.IsotropicSplitting.exists_lagrangian_graph_eq_iff` used in
`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero` in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the graph is `{(δ y, −y)}` on a space `S ⊕ S⁻`;
here it is `{(δ y, y)}` (`TauCeti.IsotropicSplitting.graph`) and the isometry is packaged as an
element of `Matrix.unitaryGroupOf V.gram`.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {c : 𝔸ᶠ[E]}
  (hc : star c * c = -1)

/-- **A Lagrangian of `V ⊕ V⁻` is a graph iff it meets `V` trivially.** The Lagrangian `L` of the
doubled space is the Lagrangian of the graph splitting of a rational isometry `δ` of `V` exactly
when the only vector of `L` supported on the `V` summand, `Sum.elim x 0`, is zero. -/
theorem exists_graphSplitting_lagrangian_eq_iff {L : Submodule E (ι ⊕ ι → E)}
    (hL : (V.sum (V.neg hc)).gram.IsLagrangian L) :
    (∃ δ : unitaryGroupOf V.gram, (V.graphSplitting hc δ).lagrangian = L) ↔
      ∀ x : ι → E, Sum.elim x 0 ∈ L → x = 0 := by
  have : Invertible (2 : E) := invertibleOfNonzero (by norm_num)
  have hgram : (V.sum (V.neg hc)).gram = fromBlocks V.gram 0 0 (-V.gram) := by
    rw [gram_sum, gram_neg]
  rw [hgram] at hL
  constructor
  · rintro ⟨δ, rfl⟩ x hx
    rw [mem_lagrangian_graphSplitting_iff] at hx
    simpa using hx
  · intro hx
    obtain ⟨δ, hδ, hδL⟩ :=
      (IsotropicSplitting.exists_lagrangian_graph_eq_iff V.isHermitian_gram V.isUnit_gram hL).2 hx
    -- `δ` is invertible: `star δ * J * δ = J` with `J` a unit forces `det δ ≠ 0`.
    have hJ0 : V.gram.det ≠ 0 :=
      isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det V.gram).1 V.isUnit_gram)
    have hdet : δ.det ≠ 0 := by
      intro h0
      apply hJ0
      have h := congrArg Matrix.det hδ
      rw [det_mul, det_mul, h0, mul_zero] at h
      exact h.symm
    have hunit : IsUnit δ := (isUnit_iff_isUnit_det δ).2 (isUnit_iff_ne_zero.2 hdet)
    have hcoe : ((hunit.unit : GL ι E) : Matrix ι ι E) = δ := hunit.unit_spec
    have hmem : (hunit.unit : GL ι E) ∈ unitaryGroupOf V.gram := by
      rw [mem_unitaryGroupOf_iff, hcoe]; exact hδ
    refine ⟨⟨hunit.unit, hmem⟩, ?_⟩
    apply Submodule.ext
    intro v
    rw [mem_lagrangian_graphSplitting_iff, ← hδL, IsotropicSplitting.mem_lagrangian_graph_iff]
    rw [show (((⟨hunit.unit, hmem⟩ : unitaryGroupOf V.gram) : GL ι E) : Matrix ι ι E) = δ from hcoe]

/-- **For equal signs every Lagrangian of `V ⊕ V⁻` is a graph.** When the signs of `s` all agree
the form `J` is definite, hence anisotropic over `E`, so no Lagrangian of `V ⊕ V⁻` meets `V`
nontrivially and each is the Lagrangian of the graph splitting of a rational isometry of `V`. -/
theorem exists_graphSplitting_lagrangian_eq_of_forall_sign_eq (hs : ∀ i j, s i = s j)
    {L : Submodule E (ι ⊕ ι → E)} (hL : (V.sum (V.neg hc)).gram.IsLagrangian L) :
    ∃ δ : unitaryGroupOf V.gram, (V.graphSplitting hc δ).lagrangian = L := by
  refine (V.exists_graphSplitting_lagrangian_eq_iff hc hL).2 fun x hx ↦
    V.eq_zero_of_isotropic_of_forall_sign_eq hs ?_
  -- A vector `(x, 0)` of `L` is isotropic for `diag(J, −J)`, so `x` is isotropic for `J`.
  have hiso := hL.dotProduct_eq_zero hx hx
  rw [gram_sum, gram_neg] at hiso
  simpa [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hiso

end FramedHermitianSpace

end TauCeti
