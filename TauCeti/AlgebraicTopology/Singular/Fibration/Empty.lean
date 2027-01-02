/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients

/-!
# The Serre spectral sequence of a fibration with empty total space

A map `p : ∅ ⟶ B` from the empty space is a Serre fibration
(`TopCat.Hom.mem_serreFibrations_of_isEmpty`), and all its fibres are empty. This file records
that its Serre spectral sequence is zero from beginning to end. Neither the construction of the
spectral sequence nor the identification of its first two pages asks `p` to be surjective or its
fibres to be nonempty, so the empty map is covered by both.

## Main results

* **The pages.** Every object of every page of the Serre spectral sequence over a relative CW
  complex vanishes (`TopCat.Hom.isZero_serreSpectralSequence_page_X_of_isEmpty`), and so does
  every object of every page of the Serre spectral sequence over an arbitrary base
  (`TopCat.Hom.isZero_arbitraryBaseSerreSpectralSequence_page_X_of_isEmpty`).
* **The coefficients of the second page.** For a commutative ring `R`, and spaces and `R` in the
  lowest universe, the second page of the Serre spectral sequence of a Serre fibration is the
  homology `H_n(B; H_q(F; R))` of the base with coefficients in the local system
  `b ↦ H_q(p⁻¹(b); R)` of the homology of the fibres
  (`TauCeti.TopCat.nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology`,
  in `TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.ArbitraryBase`).
  In every universe, over every ring and with coefficients in any module `M`, this twisted
  homology vanishes when the fibres have no homology in degree `q`
  (`TauCeti.TopCat.isZero_twistedHomology_serreFiberLocalSystem_of_forall_isZero`), in particular
  when the total space is empty
  (`TauCeti.TopCat.isZero_twistedHomology_serreFiberLocalSystem_of_isEmpty`).
* **The abutment** is the homology of the empty total space, which vanishes
  (`TopCat.Hom.isZero_serreSpectralObject_abutment_of_isEmpty`,
  `TopCat.Hom.isZero_arbitraryBaseSerreSpectralObject_abutment_of_isEmpty`).

So the coefficients of the second page have to be the homology of the actual fibres: a second page
`H_n(B; H_q(F₀))` computed from a fixed nonempty model fibre `F₀` would not vanish when `B` is
nonempty and `R` is nontrivial, although the homology of the total space does.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

open CategoryTheory Limits Topology

universe w u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}}

section LocalSystem

variable {p : E ⟶ B} (hp : serreFibrations p) {R : Type w} [Ring R] (M : ModuleCat.{u} R)

/-- **`H_n(B; H_q(F; M)) = 0` when the fibres have no homology in degree `q`**: the homology of the
base of a Serre fibration with coefficients in the local system of the homology of the fibres
vanishes when the fibres of that system do. -/
theorem isZero_twistedHomology_serreFiberLocalSystem_of_forall_isZero (q : ℕ)
    (h : ∀ b, IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj M).obj
      (p.fiber b))) (n : ℕ) :
    IsZero ((serreFiberLocalSystem hp M q).twistedHomology n) :=
  LocalCoefficientSystem.isZero_twistedHomology_of_forall_isZero _
    (fun b ↦ (h b.as).of_iso (serreFiberLocalSystemObjIso hp M q b)) n

/-- **`H_n(B; H_q(∅; M)) = 0`** for a Serre fibration with empty total space, whose fibres are all
empty. -/
theorem isZero_twistedHomology_serreFiberLocalSystem_of_isEmpty [IsEmpty E] (q n : ℕ) :
    IsZero ((serreFiberLocalSystem hp M q).twistedHomology n) :=
  isZero_twistedHomology_serreFiberLocalSystem_of_forall_isZero hp M q
    (fun b ↦ isZero_singularHomology_of_isEmpty M (p.fiber b) q) n

end LocalSystem

end TauCeti.TopCat

namespace TopCat.Hom

open TauCeti TauCeti.TopCat

variable {E B : TopCat.{u}}

section RelativeCWComplex

variable (p : E ⟶ B) {R : Type*} [Ring R] (M : ModuleCat.{u} R) [IsEmpty E] [T2Space B]
    (C : Set B) {D : Set B}
  [RelCWComplex C D]

/-- **The Serre spectral sequence of a map from the empty space vanishes.** For `p : E ⟶ B` with `E`
empty and any relative CW complex `C ⊆ B`, every object of every page is zero. -/
theorem isZero_serreSpectralSequence_page_X_of_isEmpty (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    IsZero (((serreSpectralSequence C p M).page r).X pq) :=
  isZero_filteredSpaceSpectralSequence_page_X_of_isEmpty _ _ r hr pq

/-- The abutment of the Serre spectral sequence of a map from the empty space vanishes
in every integer degree. -/
theorem isZero_serreSpectralObject_abutment_of_isEmpty (m : ℤ) :
    IsZero ((serreSpectralObject C p M).abutment m) :=
  isZero_filteredSpaceSpectralObject_abutment_of_isEmpty _ _ m

end RelativeCWComplex

variable (p : E ⟶ B) (R : Type u) [Ring R] [IsEmpty E]

/-- **The Serre spectral sequence over an arbitrary base of a map from the empty space vanishes**:
every object of every page is zero. -/
theorem isZero_arbitraryBaseSerreSpectralSequence_page_X_of_isEmpty (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ)
        : IsZero (((p.arbitraryBaseSerreSpectralSequence (ModuleCat.of R R)).page r).X pq) :=
  TopCat.Hom.isZero_serreSpectralSequence_page_X_of_isEmpty _ (ModuleCat.of R R) _ r hr pq

/-- The abutment of the Serre spectral sequence over an arbitrary base of a map from the empty space
vanishes
in every integer degree. -/
theorem isZero_arbitraryBaseSerreSpectralObject_abutment_of_isEmpty (m : ℤ) :
    IsZero ((p.arbitraryBaseSerreSpectralObject (ModuleCat.of R R)).abutment m) :=
  TopCat.Hom.isZero_serreSpectralObject_abutment_of_isEmpty _ (ModuleCat.of R R) _ m

end TopCat.Hom
