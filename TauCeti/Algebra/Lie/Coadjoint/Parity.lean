/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.Regular
public import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Coadjoint tangent spaces and adjoint images have even dimension

Let `L` be a Lie algebra over a field `K`. For `ν ∈ L*`, the quotient `L ⧸ L_ν` of `L` by the
coadjoint stabilizer of `ν`, the algebraic tangent model of the coadjoint orbit through `ν`,
carries the nondegenerate alternating Kirillov–Kostant–Souriau form `ν ⁅ξ, η⁆`
(`Module.Dual.kksForm`), so it has even dimension
(`Module.Dual.even_finrank_quotient_lieAnnihilator`).

When `L` carries an invariant bilinear form `B` with trivial left radical, such as the Killing form
of a semisimple Lie algebra in characteristic zero, `x ↦ B x` identifies the adjoint action with the
coadjoint action, and the stabilizer of `B x` is the centralizer `ker (ad x)` of `x`. Hence the
image `[L, x] ≅ L ⧸ ker (ad x)` of `ad x`, the tangent space of the adjoint orbit of `x`, has even
dimension (`LieAlgebra.even_finrank_range_ad_of_lieInvariant`).

When `L` is finite-dimensional, every centralizer therefore has the dimension of `L` modulo two,
and the possible centralizer dimensions jump by two: an element that is not regular, in the sense
that its centralizer does not have minimal dimension (`LieAlgebra.IsCentralizerRegular`), has a
centralizer of dimension at least two more than that of a regular element
(`LieAlgebra.IsCentralizerRegular.finrank_ker_ad_add_two_le_of_lieInvariant`). For a Lie algebra
with nondegenerate Killing form the minimal dimension is the rank, which gives the bound
`rank L + 2` for the centralizers of nonregular elements; the subregular nilpotent elements are
those whose centralizer has exactly this dimension.

No hypothesis on the characteristic of `K` is needed.

## Main results

* `TauCeti.toSubmodule_lieAnnihilator_eq_ker_ad`: the annihilator of `x` for the adjoint action is
  the centralizer `ker (ad x)`.
* `Module.Dual.even_finrank_quotient_lieAnnihilator`: `L ⧸ L_ν` has even dimension.
* `LieAlgebra.even_finrank_range_ad_of_lieInvariant`: for an invariant form with trivial left
  radical, `[L, x]` has even dimension.
* `LieAlgebra.IsCentralizerRegular.finrank_ker_ad_add_two_le_of_lieInvariant`: for such a form on a
  finite-dimensional `L`, the centralizer of a nonregular element is at least two dimensions larger
  than that of a regular one.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, Chapter 1 (the Kirillov–Kostant form on an adjoint orbit) and Chapter 4
  (regular and subregular orbits).
-/

public section

open Module LinearMap

namespace TauCeti

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **The adjoint annihilator is the centralizer.** The elements `y` with `⁅y, x⁆ = 0`, the
annihilator of `x` for the adjoint action of `L` on itself, form the kernel of `ad x`. -/
theorem toSubmodule_lieAnnihilator_eq_ker_ad (x : L) :
    (lieAnnihilator R L x).toSubmodule = ker (LieAlgebra.ad R L x) := by
  ext y
  rw [LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator, mem_ker, LieAlgebra.ad_apply, ← lie_skew,
    neg_eq_zero]

end TauCeti

namespace Module.Dual

open TauCeti

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- **Coadjoint tangent spaces have even dimension.** For a Lie algebra `L` over a field and
`ν ∈ L*`, the quotient `L ⧸ L_ν` of `L` by the coadjoint stabilizer of `ν`, the algebraic tangent
model of the coadjoint orbit through `ν`, has even dimension: it carries the nondegenerate
alternating form `[ξ], [η] ↦ ν ⁅ξ, η⁆`. (When `L ⧸ L_ν` is infinite-dimensional its `finrank` is
`0`.) -/
theorem even_finrank_quotient_lieAnnihilator (ν : Dual K L) :
    Even (finrank K (L ⧸ (lieAnnihilator K L ν).toSubmodule)) := by
  by_cases h : FiniteDimensional K (L ⧸ (lieAnnihilator K L ν).toSubmodule)
  · exact LinearMap.BilinForm.IsAlt.even_finrank ν.isAlt_kksForm ν.kksForm_nondegenerate
  · rw [finrank_of_not_finite h]
    exact ⟨0, rfl⟩

end Module.Dual

namespace LieAlgebra

open TauCeti

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {B : LinearMap.BilinForm K L}

/-- **Adjoint orbits have even dimension.** If a Lie algebra `L` over a field carries an invariant
bilinear form with trivial left radical, then for every `x : L` the image `[L, x]` of `ad x` has
even dimension. When `L` is the Lie algebra of an algebraic group in characteristic zero, this
image is the tangent space of the adjoint orbit of `x`. -/
theorem even_finrank_range_ad_of_lieInvariant (hB : B.lieInvariant L) (hB' : B.SeparatingLeft)
    (x : L) : Even (finrank K (range (ad K L x))) := by
  rw [← (ad K L x).quotKerEquivRange.finrank_eq, ← toSubmodule_lieAnnihilator_eq_ker_ad,
    ← lieAnnihilator_bilinForm_apply_eq_of_lieInvariant hB hB' x]
  exact Module.Dual.even_finrank_quotient_lieAnnihilator (B x)

/-- **Nonregular centralizers are at least two dimensions larger.** If a finite-dimensional Lie
algebra `L` over a field carries an invariant bilinear form with trivial left radical, `x₀` is
regular and `x` is not, then `dim ker (ad x₀) + 2 ≤ dim ker (ad x)`: all centralizers have the
dimension of `L` modulo two, so no centralizer has dimension one more than the minimal one. -/
theorem IsCentralizerRegular.finrank_ker_ad_add_two_le_of_lieInvariant [FiniteDimensional K L]
    (hB : B.lieInvariant L) (hB' : B.SeparatingLeft) {x₀ x : L}
    (hx₀ : IsCentralizerRegular K x₀) (hx : ¬ IsCentralizerRegular K x) :
    finrank K (ker (ad K L x₀)) + 2 ≤ finrank K (ker (ad K L x)) := by
  have hle := isCentralizerRegular_iff_forall_finrank_ker_le.mp hx₀
  have hne : finrank K (ker (ad K L x₀)) ≠ finrank K (ker (ad K L x)) := fun heq ↦
    hx (isCentralizerRegular_iff_forall_finrank_ker_le.mpr fun y ↦ heq.symm.le.trans (hle y))
  -- Both centralizers complement an even-dimensional image in `L`.
  obtain ⟨a, ha⟩ := even_finrank_range_ad_of_lieInvariant hB hB' x₀
  obtain ⟨b, hb⟩ := even_finrank_range_ad_of_lieInvariant hB hB' x
  have hsum₀ := (ad K L x₀).finrank_range_add_finrank_ker
  have hsum := (ad K L x).finrank_range_add_finrank_ker
  have := hle x
  omega

end LieAlgebra
