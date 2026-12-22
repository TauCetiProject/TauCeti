/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Sphere2
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space

/-!
# The cohomological Serre spectral sequence of the Hopf fibration

The Hopf map `S³ → S²` (`TauCeti.hopfSphere2Hom`) is a Serre fibration with fibre the circle
(`TauCeti.hopfSphere2Hom_mem_serreFibrations`, `TauCeti.hopfSphere2FiberHomeomorph`). Its
cohomological Serre spectral sequence (`TauCeti.TopCat.hopfSerreCohomologySpectralSequence`), with
coefficients in a module `M` over a commutative ring `R` and over the CW structure of `S²` with one
`0`-cell and one `2`-cell, is computed here from the general shape of the cohomological spectral
sequence of a fibration over a sphere
(`TauCeti.AlgebraicTopology.Cohomology.Fibration.Sphere`). In the classical cohomological
indexing:

* the second page is the cohomology of the circle in the columns `0` and `2`,
  `E₂^{0,q} ≅ H^q(S¹; M)` and `E₂^{2,q} ≅ H^q(S¹; M)`
  (`TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoPole`,
  `TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCell`), and vanishes in
  every other column (`TauCeti.TopCat.isZero_hopfSerreCohomologySpectralSequence_page_two_X`);
* so its row `t = 1` is `M` in both columns, read on the fundamental class of the circle
  (`TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoPoleOne`,
  `TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCellOne`), its rows `t ≥ 2`
  vanish (`TauCeti.TopCat.isZero_hopfSerreCohomologySpectralSequence_page_two_X_of_two_le`), and
  its row `t = 0` is `H⁰(S¹; M)` in both columns;
* the differential `d₂ : E₂^{0,1} ⟶ E₂^{2,0}`, from the fibre generator `x` to the base
  generator `y`, is an isomorphism
  (`TauCeti.TopCat.isIso_hopfSerreCohomologySpectralSequence_page_two_d`), since its kernel and
  cokernel are graded pieces of `H¹(S³; M)` and `H²(S³; M)`, which vanish;
* so the last page `E₃ = E_∞` is the cohomology of `S³`: it vanishes outside the positions
  `(0, 0)` and `(2, 1)` (`TauCeti.TopCat.isZero_hopfSerreCohomologySpectralSequence_page_three_X`),
  where it is `H⁰(S³; M)` and `H³(S³; M)`
  (`TauCeti.TopCat.hopfSerreCohomologySpectralSequenceLastPageXIsoZero`,
  `TauCeti.TopCat.hopfSerreCohomologySpectralSequenceLastPageXIsoTop`).

This is the cohomological form of the homological computation
`TauCeti.TopCat.isIso_hopfSerreSpectralSequence_page_three_d`, with the differential reversed. The
object `E₂^{2,1}` survives to `E_∞^{2,1} ≅ H³(S³; M)`; that it is spanned by the product `xy` of
the two generators needs the multiplicative structure of the spectral sequence, which is not
treated here.

## References

* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2.
* H. Hopf, *Über die Abbildungen der dreidimensionalen Sphäre auf die Kugelfläche*, Math. Ann.
  104 (1931), 637–665.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Metric

namespace TauCeti

namespace TopCat

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R)

/-- **The cohomological Serre spectral sequence of the Hopf fibration** `S¹ → S³ → S²`, with
coefficients in a module `M` over a commutative ring `R`, for the CW structure on `S²` with one
`0`-cell and one `2`-cell. -/
abbrev hopfSerreCohomologySpectralSequence :=
  sphereSerreCohomologySpectralSequence (rfl : Fintype.card (Fin 3) = 2 + 1) hopfSphere2Hom R R M

/-- **The transgression of the Hopf fibration in cohomology is an isomorphism.** In the
cohomological Serre spectral sequence of the Hopf fibration `S¹ → S³ → S²`, the differential
`d₂ : E₂^{0,1} ⟶ E₂^{2,0}` is an isomorphism: its kernel and cokernel are graded pieces of
`H¹(S³; M)` and `H²(S³; M)`, which vanish. -/
theorem isIso_hopfSerreCohomologySpectralSequence_page_two_d :
    IsIso (((hopfSerreCohomologySpectralSequence R M).page 2).d (0, 1) (2, 0)) := by
  have := mono_sphereSerreCohomologySpectralSequence_page_d (ι := Fin 3) (n := 2) rfl
    hopfSphere2Hom R R M (by norm_num) 2 (by norm_num) (0, 1) (2, 0) rfl (by ext <;> norm_num)
    (m := 1) (by norm_num)
    ((ContinuousMap.HomotopyEquiv.refl _).isZero_singularCohomology_of_sphere_of_ne R M
      (finrank_real_euclideanSpace_complex 1) (by lia) (by lia))
  have := epi_sphereSerreCohomologySpectralSequence_page_d (ι := Fin 3) (n := 2) rfl
    hopfSphere2Hom R R M (by norm_num) 2 (by norm_num) (0, 1) (2, 0) rfl (by ext <;> norm_num)
    (m := 2) (by norm_num)
    ((ContinuousMap.HomotopyEquiv.refl _).isZero_singularCohomology_of_sphere_of_ne R M
      (finrank_real_euclideanSpace_complex 1) (by lia) (by lia))
  exact isIso_of_mono_of_epi _

/-- **The column `0` of the second page of the cohomological Serre spectral sequence of the Hopf
fibration** is the cohomology of the circle: `E₂^{0,q} ≅ H^q(S¹; M)`, through the fibre over the
pole, identified with the circle by the orbit map of a point `v` of that fibre. -/
@[expose, simps! hom]
def hopfSerreCohomologySpectralSequenceSecondPageXIsoPole
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = spherePolePoint (rfl : Fintype.card (Fin 3) = 2 + 1)) (q : ℕ)
    (s t : ℤ) (hs : s = 0) (ht : t = q) :
    ((hopfSerreCohomologySpectralSequence R M).page 2).X (s, t) ≅
      (_root_.TopCat.of (sphere (0 : ℂ) 1)).singularCohomology (ModuleCat.of R R) R M q :=
  sphereSerreCohomologySpectralSequencePageXIsoFirstPageX (ι := Fin 3) (n := 2) rfl
      hopfSphere2Hom R R M 2 (by lia) (by lia) s t (Or.inl hs) ≪≫
    sphereSerreCohomologySpectralSequenceFirstPageXIsoPole (ι := Fin 3) (n := 2) rfl
      hopfSphere2Hom R R M (by norm_num) q s t hs ht ≪≫
    (singularCohomologyFunctor (ModuleCat.of R R) R M q).mapIso
      -- `hopfSphere2Hom ⁻¹' {x}` is `hopfSphere2 ⁻¹' {x}` by definition, since `hopfSphere2Hom`
      -- is the abbreviation `TopCat.ofHom hopfSphere2`.
      (_root_.TopCat.isoOfHomeo (hopfSphere2FiberHomeomorph v hv)).op

/-- **The column `2` of the second page of the cohomological Serre spectral sequence of the Hopf
fibration** is the cohomology of the circle: `E₂^{2,q} ≅ H^q(S¹; M)`, through the fibre over the
centre of the `2`-cell, identified with the circle by the orbit map of a point `v` of that
fibre. -/
@[expose, simps! hom]
def hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCell
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = sphereTopCellCenter (rfl : Fintype.card (Fin 3) = 2 + 1)) (q : ℕ)
    (s t : ℤ) (hs : s = 2) (ht : t = q) :
    ((hopfSerreCohomologySpectralSequence R M).page 2).X (s, t) ≅
      (_root_.TopCat.of (sphere (0 : ℂ) 1)).singularCohomology (ModuleCat.of R R) R M q :=
  sphereSerreCohomologySpectralSequencePageXIsoFirstPageX (ι := Fin 3) (n := 2) rfl
      hopfSphere2Hom R R M 2 (by lia) (by lia) s t (Or.inr hs) ≪≫
    sphereSerreCohomologySpectralSequenceFirstPageXIsoTopCell (ι := Fin 3) (n := 2) rfl R R M
      hopfSphere2Hom_mem_serreFibrations (by norm_num) q s t hs ht ≪≫
    (singularCohomologyFunctor (ModuleCat.of R R) R M q).mapIso
      -- `hopfSphere2Hom ⁻¹' {x}` is `hopfSphere2 ⁻¹' {x}` by definition, since `hopfSphere2Hom`
      -- is the abbreviation `TopCat.ofHom hopfSphere2`.
      (_root_.TopCat.isoOfHomeo (hopfSphere2FiberHomeomorph v hv)).op

/-- **The second page of the cohomological Serre spectral sequence of the Hopf fibration has two
columns**: the object at `(s, t)` vanishes unless `s = 0` or `s = 2`. -/
theorem isZero_hopfSerreCohomologySpectralSequence_page_two_X (s t : ℤ) (h₀ : s ≠ 0)
    (h₂ : s ≠ 2) : IsZero (((hopfSerreCohomologySpectralSequence R M).page 2).X (s, t)) :=
  (hopfSerreCohomologySpectralSequence R M).isZero_page_X_of_le le_rfl
    (isZero_sphereSerreCohomologySpectralSequence_page_one_X (ι := Fin 3) (n := 2) rfl
      hopfSphere2Hom R R M s t h₀ h₂) 2 (by norm_num)

/-- **The rows `t ≥ 2` of the second page of the cohomological Serre spectral sequence of the Hopf
fibration vanish**, since the circle has no cohomology above degree `1`. -/
theorem isZero_hopfSerreCohomologySpectralSequence_page_two_X_of_two_le (s t : ℤ) (ht : 2 ≤ t) :
    IsZero (((hopfSerreCohomologySpectralSequence R M).page 2).X (s, t)) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, t = (q + 1 : ℕ) := ⟨t.toNat - 1, by lia⟩
  have hS : IsZero ((_root_.TopCat.of (sphere (0 : ℂ) 1)).singularCohomology (ModuleCat.of R R) R
      M (q + 1)) :=
    (ContinuousMap.HomotopyEquiv.refl _).isZero_singularCohomology_of_sphere_of_ne R M (n := 1)
      Complex.finrank_real_complex (by lia) (by lia)
  by_cases h₀ : s = 0
  · obtain ⟨v, hv⟩ := hopfSphere2_surjective (spherePolePoint (rfl : Fintype.card (Fin 3) = 2 + 1))
    exact hS.of_iso (hopfSerreCohomologySpectralSequenceSecondPageXIsoPole R M v hv (q + 1) s _
      h₀ rfl)
  by_cases h₂ : s = 2
  · obtain ⟨v, hv⟩ :=
      hopfSphere2_surjective (sphereTopCellCenter (rfl : Fintype.card (Fin 3) = 2 + 1))
    exact hS.of_iso (hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCell R M v hv (q + 1) s _
      h₂ rfl)
  exact isZero_hopfSerreCohomologySpectralSequence_page_two_X R M s _ h₀ h₂

/-- **The fibre generator of the Hopf fibration**: the object `E₂^{0,1}` of the cohomological Serre
spectral sequence of the Hopf fibration is `M`, through the cohomology `H¹(S¹; M)` of the fibre
over the pole, read on the fundamental class of the circle. Here `v` is a point of that fibre. -/
def hopfSerreCohomologySpectralSequenceSecondPageXIsoPoleOne
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = spherePolePoint (rfl : Fintype.card (Fin 3) = 2 + 1)) (s t : ℤ)
    (hs : s = 0) (ht : t = 1) :
    ((hopfSerreCohomologySpectralSequence R M).page 2).X (s, t) ≅ M :=
  hopfSerreCohomologySpectralSequenceSecondPageXIsoPole R M v hv 1 s t hs (by lia) ≪≫
    ((ContinuousMap.HomotopyEquiv.refl _).singularCohomologySphereEquiv R M (n := 0)
      Complex.finrank_real_complex).toModuleIso

/-- The forward map of `TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoPoleOne` is
`TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoPole` followed by evaluation of
`H¹(S¹; M)` on the fundamental class of the circle
(`ContinuousMap.HomotopyEquiv.singularCohomologySphereEquiv`). -/
@[simp]
lemma hopfSerreCohomologySpectralSequenceSecondPageXIsoPoleOne_hom
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = spherePolePoint (rfl : Fintype.card (Fin 3) = 2 + 1)) (s t : ℤ)
    (hs : s = 0) (ht : t = 1) :
    (hopfSerreCohomologySpectralSequenceSecondPageXIsoPoleOne R M v hv s t hs ht).hom =
      (hopfSerreCohomologySpectralSequenceSecondPageXIsoPole R M v hv 1 s t hs (by lia)).hom ≫
        ModuleCat.ofHom ((ContinuousMap.HomotopyEquiv.refl _).singularCohomologySphereEquiv R M
          (n := 0) Complex.finrank_real_complex).toLinearMap :=
  (rfl)

/-- **The object `E₂^{2,1}` of the cohomological Serre spectral sequence of the Hopf fibration**
is `M`, through the cohomology `H¹(S¹; M)` of the fibre over the centre of the `2`-cell, read on
the fundamental class of the circle. Here `v` is a point of that fibre. -/
def hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCellOne
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = sphereTopCellCenter (rfl : Fintype.card (Fin 3) = 2 + 1)) (s t : ℤ)
    (hs : s = 2) (ht : t = 1) :
    ((hopfSerreCohomologySpectralSequence R M).page 2).X (s, t) ≅ M :=
  hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCell R M v hv 1 s t hs (by lia) ≪≫
    ((ContinuousMap.HomotopyEquiv.refl _).singularCohomologySphereEquiv R M (n := 0)
      Complex.finrank_real_complex).toModuleIso

/-- The forward map of
`TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCellOne` is
`TauCeti.TopCat.hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCell` followed by evaluation of
`H¹(S¹; M)` on the fundamental class of the circle
(`ContinuousMap.HomotopyEquiv.singularCohomologySphereEquiv`). -/
@[simp]
lemma hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCellOne_hom
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = sphereTopCellCenter (rfl : Fintype.card (Fin 3) = 2 + 1)) (s t : ℤ)
    (hs : s = 2) (ht : t = 1) :
    (hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCellOne R M v hv s t hs ht).hom =
      (hopfSerreCohomologySpectralSequenceSecondPageXIsoTopCell R M v hv 1 s t hs (by lia)).hom ≫
        ModuleCat.ofHom ((ContinuousMap.HomotopyEquiv.refl _).singularCohomologySphereEquiv R M
          (n := 0) Complex.finrank_real_complex).toLinearMap :=
  (rfl)

/-! ### The last page -/

/-- **The last page of the cohomological Serre spectral sequence of the Hopf fibration has two
nonzero objects.** On the page `3`, the classical `E₃ = E_∞`, the object at `(s, t)` vanishes
unless `(s, t)` is `(0, 0)` or `(2, 1)`. The rows `t ≥ 2` vanish because the circle has no
cohomology above degree `1`, and the positions `(0, 1)` and `(2, 0)` are killed by the
transgression (`TauCeti.TopCat.isIso_hopfSerreCohomologySpectralSequence_page_two_d`). -/
theorem isZero_hopfSerreCohomologySpectralSequence_page_three_X (s t : ℤ)
    (h₀ : (s, t) ≠ (0, 0)) (h₁ : (s, t) ≠ (2, 1)) :
    IsZero (((hopfSerreCohomologySpectralSequence R M).page 3).X (s, t)) := by
  let _ := sphereRelCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1)
  let S := hopfSerreCohomologySpectralSequence R M
  simp only [ne_eq, Prod.mk.injEq, not_and] at h₀ h₁
  -- Below the row `0` the first page vanishes.
  by_cases ht : t < 0
  · exact S.isZero_page_X_of_le le_rfl (isZero_serreCohomologySpectralSequence_page_one_X
      hopfSphere2Hom_mem_serreFibrations R R M _ s t ht) 3 (by norm_num)
  -- Outside the columns `0` and `2`, and in the rows `t ≥ 2`, the second page vanishes.
  by_cases hs : s ≠ 0 ∧ s ≠ 2
  · exact S.isZero_page_X_of_le (by norm_num)
      (isZero_hopfSerreCohomologySpectralSequence_page_two_X R M s t hs.1 hs.2) 3 (by norm_num)
  by_cases ht₂ : 2 ≤ t
  · exact S.isZero_page_X_of_le (by norm_num)
      (isZero_hopfSerreCohomologySpectralSequence_page_two_X_of_two_le R M s t ht₂) 3
        (by norm_num)
  -- The two remaining positions `(0, 1)` and `(2, 0)` have total degree `1` and `2`, where `S³`
  -- has no cohomology.
  obtain ⟨m, hm, hm₀, hm₃⟩ : ∃ m : ℕ, s + t = m ∧ m ≠ 0 ∧ m ≠ 3 := by
    rcases (by lia : s = 0 ∨ s = 2) with rfl | rfl
    · exact ⟨1, by lia, by lia, by lia⟩
    · exact ⟨2, by lia, by lia, by lia⟩
  exact isZero_sphereSerreCohomologySpectralSequence_page_X_of_isZero (ι := Fin 3) (n := 2) rfl
    hopfSphere2Hom R R M s t hm
    ((ContinuousMap.HomotopyEquiv.refl _).isZero_singularCohomology_of_sphere_of_ne R M
      (finrank_real_euclideanSpace_complex 1) hm₀ hm₃)

/-- **The corner `E_∞^{0,0}` of the cohomological Serre spectral sequence of the Hopf fibration**
is `H⁰(S³; M)`: on the page `3`, the last one, the object at `(0, 0)` is the cohomology of the
total space in degree `0`. -/
def hopfSerreCohomologySpectralSequenceLastPageXIsoZero :
    ((hopfSerreCohomologySpectralSequence R M).page 3).X (0, 0) ≅
      (_root_.TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).singularCohomology
        (ModuleCat.of R R) R M 0 :=
  sphereSerreCohomologySpectralSequencePageXIsoCohomologyZero (ι := Fin 3) (n := 2) rfl R R M
    hopfSphere2Hom_mem_serreFibrations 0 0 rfl rfl

/-- **The corner `E_∞^{2,1}` of the cohomological Serre spectral sequence of the Hopf fibration**
is `H³(S³; M)`: on the page `3`, the last one, the object at `(2, 1)`, the position of the product
of the fibre generator and the base generator, is the cohomology of the total space in degree `3`,
since the fibre over the pole, a circle, has no cohomology in degree `3`. Together with
`TauCeti.TopCat.hopfSerreCohomologySpectralSequenceLastPageXIsoZero` and
`TauCeti.TopCat.isZero_hopfSerreCohomologySpectralSequence_page_three_X`, the last page is the
cohomology of `S³`. -/
def hopfSerreCohomologySpectralSequenceLastPageXIsoTop :
    ((hopfSerreCohomologySpectralSequence R M).page 3).X (2, 1) ≅
      (_root_.TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).singularCohomology
        (ModuleCat.of R R) R M 3 :=
  sphereSerreCohomologySpectralSequencePageXIsoCohomologyTop (ι := Fin 3) (n := 2) rfl
    hopfSphere2Hom R R M (by norm_num) (m := 3) (by
      obtain ⟨v, hv⟩ :=
        hopfSphere2_surjective (spherePolePoint (rfl : Fintype.card (Fin 3) = 2 + 1))
      exact (hopfSphere2FiberHomeomorph v hv).symm.toHomotopyEquiv
        |>.isZero_singularCohomology_of_sphere_of_ne R M Complex.finrank_real_complex
          (by norm_num) (by norm_num)) 2 1 rfl (by norm_num)

end TopCat

end TauCeti
