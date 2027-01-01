/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
public import TauCeti.Topology.Circle.InclusionOne
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.TotallyDisconnected

/-!
# The second page of the inclusion of a point into the circle

For a Serre fibration `p : E → B` over a CW complex with fibre `F`, the second page of the spectral
sequence of the filtration of `E` by the preimages of the skeleta of `B` is
`E²_{k,q} = H_k(B; H_q(F))`, with local coefficients. This file shows that the page built in this
way from one fibre is wrong for the inclusion `{1} → S¹` of the base point of the unit circle
(`Circle.inclusionOne`), which is not a Serre fibration
(`Circle.notMem_serreFibrations_inclusionOne`).

* The second page built from the fibre `F = {1}` over `1` would have
  `E²_{1,0} = H₁(S¹; H₀(F; R)) ≅ R`
  (`TauCeti.Circle.singularHomologyOneSingularHomologyZeroFiberInclusionOneIso`).
* The spectral sequence of the filtration of `{1}` by the preimages of the skeleta vanishes in every
  total degree other than `0` because `{1}` is totally disconnected
  (`TauCeti.Circle.isZero_serreSpectralSequence_inclusionOne_page_X`). For a CW structure on the
  circle this agrees with convergence to the homology of a point. So for `R ≠ 0`
  its `E²_{1,0}` is not `H₁(S¹; H₀(F; R))`
  (`TauCeti.Circle.isEmpty_serreSpectralSequence_inclusionOne_page_three_X_iso`).

The statements hold for every relative CW complex `C` in the circle. They bear on the fibration
hypothesis when `C` is the whole circle with an absolute CW structure (`D = ∅`): over a relative
complex the second page of a Serre fibration is `H_k(C, D; H_q(F))`.

The fibres of `{1} → S¹` over the other points of the circle are empty, whereas all fibres of a
Serre fibration over a path-connected base are weakly equivalent. The identification of the row
`q = 0` of the second page with the homology of the base,
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSingularHomology`, assumes path-connected fibres
as well as a Serre fibration, and both hypotheses fail here. So this example does not isolate the
fibration hypothesis there.

The numbering is that of `TauCeti.filteredSpaceSpectralSequence`: the classical second page is the
page numbered `3`, the classical position `(k, q)` is `(a, b) = (1 - q - 2k, k - 1)`, of total
degree `k + q = -(a + b)`, and `E²_{1,0}` sits at `(-1, 0)`.

## References

* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Theorem 1.3.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology AlgebraicTopology

universe u v

namespace TauCeti.Circle

open _root_.Circle

/-- **The spectral sequence of the inclusion of a point into the circle is concentrated in total
degree `0`.** For every relative CW complex `C` in the circle, the spectral sequence of the
filtration of `{1}` by the preimages of the skeleta of `C` under `{1} → S¹` is zero at every
position `(a, b)` with `a + b ≠ 0` of every page, since `{1}` is totally disconnected. -/
theorem isZero_serreSpectralSequence_inclusionOne_page_X {C D : Set Circle} [RelCWComplex C D]
    {R : Type*} [Ring R] (M : ModuleCat.{0} R) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
      (hpq : pq.1 + pq.2 ≠ 0) :
    IsZero (((TauCeti.TopCat.serreSpectralSequence C inclusionOne
      M).page r).X pq) :=
  TauCeti.isZero_filteredSpaceSpectralSequence_page_X_of_totallyDisconnectedSpace _ _ r hr pq hpq

section Coefficients

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (M : A)

/-- For the fibre `F` over the base point of the circle, the naive term
`H₁(S¹; H₀(F; M))` is isomorphic to `M`. -/
def singularHomologyOneSingularHomologyZeroFiberInclusionOneIso :
    ((singularHomologyFunctor A 1).obj
      (((singularHomologyFunctor A 0).obj M).obj (inclusionOne.fiber 1))).obj
        (_root_.TopCat.of Circle) ≅ M :=
  have : Nonempty (inclusionOne.fiber 1) := ⟨⟨⟨1, rfl⟩, inclusionOne_apply _⟩⟩
  singularHomologyOneIso _ ≪≫ asIso (_root_.TopCat.singularHomology₀ε (inclusionOne.fiber 1) _)

/-- The comparison is the circle isomorphism followed by the augmentation of the fibre. -/
lemma singularHomologyOneSingularHomologyZeroFiberInclusionOneIso_hom :
    (singularHomologyOneSingularHomologyZeroFiberInclusionOneIso M).hom =
      (singularHomologyOneIso _).hom ≫ _root_.TopCat.singularHomology₀ε (inclusionOne.fiber 1) M :=
  (rfl)

end Coefficients

/-- **The term `E²_{1,0}` of the inclusion of a point into the circle is not the naive one.** For
every nonzero ring `R` and every relative CW complex `C` in the circle, the term `E²_{1,0}` of the
spectral sequence of the filtration of `{1}` by the preimages of the skeleta of `C` under `{1} → S¹`
is not isomorphic to `H₁(S¹; H₀(F; R))`, for the fibre `F = {1}` over `1`: the first is zero, the
second is `R`.

This bears on the fibration hypothesis when `C` is the whole circle with an absolute CW structure
(`D = ∅`): over a relative complex the second page of a Serre fibration is `H_k(C, D; H_q(F))`. -/
theorem isEmpty_serreSpectralSequence_inclusionOne_page_three_X_iso
    {C D : Set Circle} [RelCWComplex C D]
    (R : Type) [Ring R] [Nontrivial R] :
    IsEmpty (((TauCeti.TopCat.serreSpectralSequence C inclusionOne
      (ModuleCat.of R R)).page 3).X (-1, 0) ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
        (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)).obj
          (inclusionOne.fiber 1))).obj (TopCat.of Circle)) := by
  refine ⟨fun e ↦ not_subsingleton R (ModuleCat.subsingleton_of_isZero (M := ModuleCat.of R R) ?_)⟩
  exact (isZero_serreSpectralSequence_inclusionOne_page_X (C := C)
      (ModuleCat.of R R) 3 (by norm_num) (-1, 0)
    (by norm_num)).of_iso
      (e ≪≫ singularHomologyOneSingularHomologyZeroFiberInclusionOneIso
        (ModuleCat.of R R)).symm

end TauCeti.Circle
