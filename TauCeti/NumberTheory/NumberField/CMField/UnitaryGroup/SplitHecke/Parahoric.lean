/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Parahoric
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic

/-!
# Split-place Hecke operators in parahoric coordinates

At a split place of a CM unitary group, the minuscule Hecke operator on spherical vectors
is a sum indexed by the two-block parahoric cosets of the local integral general linear
group. This form keeps the integral change of basis at each edge explicit.

This indexing is used in `New.Columns.HeckeEdges.heckeSplit_apply_rep` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/HeckeEdges.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean
-/

public section

open HeckeRing.GLn IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
  Matrix NumberField TauCeti TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} {A V : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- On spherical vectors at `w`, the split-place Hecke operator is the sum over parahoric
cosets of the translates by `g ηⱼ`, for any choice of integral representatives `g`. -/
theorem splitHeckeOperator_apply_eq_finsum_parahoric
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V) (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} {v : V}
    (hv : v ∈ ρ.splitSphericalVectors w hw)
    (g : GL (Fin n) (w.adicCompletionIntegers E) ⧸
      parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E)) →
        GL (Fin n) (w.adicCompletionIntegers E)) (hg : ∀ q, QuotientGroup.mk (g q) = q) :
    ρ.splitHeckeOperator w hw j v =
      ∑ᶠ q, ρ (ofSplitPlace E (Fin n) w hw
        (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) (g q) *
          minusculeDiag π n j)) v := by
  exact splitHeckeOperator_apply_eq_finsum_of_isCosetSystem hw hϖ hπ
    (isCosetSystem_minusculeDiag_of_parahoric hϖ hπ hg) hv

end Representation
