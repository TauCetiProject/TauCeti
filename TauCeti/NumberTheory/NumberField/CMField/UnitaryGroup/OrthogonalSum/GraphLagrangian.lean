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
(`TauCeti.FramedHermitianSpace.exists_lagrangian_graphSplitting_eq_iff`). It is the adelic form of
the abstract matrix statement `TauCeti.IsotropicSplitting.exists_lagrangian_graph_eq_iff`, read
through the frame.

In the doubling method the Siegel–Weil formula for `V ⊕ V⁻` is a sum over its Lagrangians. By this
criterion a Lagrangian that is not a graph contains a nonzero vector `(x, 0)` of `V`, and suitable
test data make its term vanish.

## Main results

* `TauCeti.FramedHermitianSpace.exists_lagrangian_graphSplitting_eq_iff`: `L` is the Lagrangian of
  a graph splitting of a rational isometry iff the only vector of `L` supported on `V` is zero.
* `TauCeti.FramedHermitianSpace.exists_lagrangian_graphSplitting_eq_of_forall_sign_eq`: when the
  signs of `s` all agree, `J` is definite, so every Lagrangian of `V ⊕ V⁻` is such a graph.

## Attribution

The criterion is adapted from the linear algebra inside the proof of
`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero`, and the case of equal signs from the definite
branch of `New.SiegelWeil.mul_eq_zero_of_zeroTerm_ne_zero`, both in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the graph is `{(δ y, −y)}`; here it is `{(δ y, y)}`
(`TauCeti.IsotropicSplitting.graph`), the abstract form of the criterion is
`TauCeti.IsotropicSplitting.exists_lagrangian_graph_eq_iff`, and the isometry is packaged as an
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
theorem exists_lagrangian_graphSplitting_eq_iff {L : Submodule E (ι ⊕ ι → E)}
    (hL : (V.sum (V.neg hc)).gram.IsLagrangian L) :
    (∃ δ : unitaryGroupOf V.gram, (V.graphSplitting hc δ).lagrangian = L) ↔
      ∀ x : ι → E, Sum.elim x 0 ∈ L → x = 0 := by
  rw [gram_sum, gram_neg] at hL
  constructor
  · rintro ⟨δ, rfl⟩ x hx
    rw [mem_lagrangian_graphSplitting_iff] at hx
    simpa using hx
  · intro hx
    obtain ⟨δ, hδ, hδL⟩ :=
      (IsotropicSplitting.exists_lagrangian_graph_eq_iff V.isHermitian_gram V.isUnit_gram hL).2 hx
    refine ⟨unitaryGroupOf.ofMatrix V.isUnit_gram δ hδ, ?_⟩
    ext v
    rw [mem_lagrangian_graphSplitting_iff, unitaryGroupOf.val_ofMatrix, ← hδL,
      IsotropicSplitting.mem_lagrangian_graph_iff]

/-- **For equal signs every Lagrangian of `V ⊕ V⁻` is a graph.** When the signs of `s` all agree
the form `J` is definite, hence anisotropic over `E`, so no Lagrangian of `V ⊕ V⁻` meets `V`
nontrivially and each is the Lagrangian of the graph splitting of a rational isometry of `V`. -/
theorem exists_lagrangian_graphSplitting_eq_of_forall_sign_eq (hs : ∀ i j, s i = s j)
    {L : Submodule E (ι ⊕ ι → E)} (hL : (V.sum (V.neg hc)).gram.IsLagrangian L) :
    ∃ δ : unitaryGroupOf V.gram, (V.graphSplitting hc δ).lagrangian = L := by
  refine (V.exists_lagrangian_graphSplitting_eq_iff hc hL).2 ?_
  rw [gram_sum, gram_neg] at hL
  exact (IsotropicSplitting.exists_lagrangian_graph_eq_iff V.isHermitian_gram V.isUnit_gram hL).1
    (IsotropicSplitting.exists_lagrangian_graph_eq_of_anisotropic V.isHermitian_gram
      (fun _ ↦ V.eq_zero_of_forall_sign_eq_of_isotropic hs) hL)

end FramedHermitianSpace

end TauCeti
