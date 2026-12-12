/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
import TauCeti.RepresentationTheory.Coinduced.Spanning

/-!
# Spanning by short forms at a free unitary level

At an open level with finitely many classes and trivial stabilizer action, algebraic modular
forms satisfying a covariant pointwise constraint containing zero at each representative
span if the allowed vectors there span the coefficient space. The constraint can impose
integrality in the lattice of the representative and archimedean bounds
simultaneously. The resulting forms obey the constraint on the entire finite adelic group, not
just at the representatives.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6, for the double-coset
  model.
* `New.isShort_deltaForm` and `New.span_isShort_eq_top` in
  [grh-lean, `New/UpperBound/Size/ShortColumns.lean` at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean),
  for the passage from short vectors to spanning short forms.
-/

public section

open Matrix NumberField Representation

namespace TauCeti.FramedHermitianSpace

/-- At an open level with finitely many classes, a covariant pointwise constraint containing
zero yields a spanning family of algebraic modular forms if it gives spanning sets of
coefficients at all the representatives and their stabilizers act trivially on the coefficients.
The last condition holds in particular at a free level. -/
theorem span_algebraicModularFormsOfLevel_eq_top_of_span_values
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    (ρ : Representation R (infiniteAdelicUnitaryGroup E s) W)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    [Finite (DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)))]
    {c : DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
      Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)) →
      finiteAdelicUnitaryGroup E ι}
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalEmbedding.range K (c q) = q)
    (hstab : ∀ q (γ : unitaryGroupOf V.gram) (k : K),
      V.finiteRationalEmbedding γ * c q * k = c q →
        ∀ w : W, ρ (V.infiniteRationalEmbedding γ) w = w)
    (A : finiteAdelicUnitaryGroup E ι → Set W) (hzero : ∀ q, 0 ∈ A (c q))
    (hcov : ∀ q (γ : unitaryGroupOf V.gram) (k : K),
      Set.MapsTo (ρ (V.infiniteRationalEmbedding γ)) (A (c q))
        (A (V.finiteRationalEmbedding γ * c q * k)))
    (hspan : ∀ q, Submodule.span R (A (c q)) = ⊤) :
    Submodule.span R {f : V.algebraicModularFormsOfLevel ρ K 1 | ∀ g, f.val.val g ∈ A g} = ⊤ := by
  rw [V.algebraicModularFormsOfLevel_one_of_isOpen ρ hK]
  refine (V.coefficientRep ρ).span_weightSpaceCoind_eq_top_of_span_values_eq_top
    V.finiteRationalEmbedding 1 hc A hzero (fun q γ k ↦ ?_) (fun q γ k he w ↦ ?_) hspan
  · simpa only [MonoidHom.one_apply, one_smul, coefficientRep_apply] using hcov q γ k
  · simpa only [MonoidHom.one_apply, one_smul, coefficientRep_apply] using hstab q γ k he w

end TauCeti.FramedHermitianSpace
