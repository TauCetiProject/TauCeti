/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.FiniteConvergence
public import TauCeti.Algebra.Homology.SpectralSequence.ZeroDifferentials
public import TauCeti.Examples.CategoryTheory.Filtration.ZModFour

/-!
# Check: the comparison theorem for finite filtrations, computed

Fix a total degree `n`. The cohomological spectral sequence with zero differentials
(`CategoryTheory.SpectralSequence.ofZeroDifferentials`), starting at page `1`, with `ℤ/2` at the
positions `(0, n)` and `(1, n − 1)` and zero elsewhere (`twoPointSpectralSequence n`), has
`E_∞ = E_1`. It converges weakly in degree `n` to `ℤ/4` with `F^0 = ℤ/4`, `F^1 = 2ℤ/4ℤ`,
`F^2 = 0` (`zmodFourConverging n`), and to `ℤ/2 ⊕ ℤ/2` with `F^0` everything, `F^1` the first
summand and `F^2 = 0` (`kleinConverging n`). Both filtrations are finite, so both structures
converge strongly in degree `n` (`zmodFourStrongConvergence`, `kleinStrongConvergence`).

By the comparison theorem for finite filtrations
(`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_h_of_isFinite`), a morphism
`zmodFourConverging n ⟶ kleinConverging n` that is an isomorphism at every position of page `1`
would make `h_n` an isomorphism `ℤ/4 ≅ ℤ/2 ⊕ ℤ/2`, which does not exist
(`TauCeti.Examples.ZModFourFiltration.not_nonempty_iso`). So there is no such morphism
(`not_exists_hom_isIso_page_one`), and in particular no morphism with the identity as its
spectral sequence component (`not_exists_hom_id`).
-/

@[expose] public section

open CategoryTheory Limits FilteredObject SpectralSequence TauCeti.Examples.ZModFourFiltration

namespace TauCeti.Examples.ZModFourComparison

/-- The bidegree assignment `(p, q) ↦ (p, p + q)` of a cohomological spectral sequence starting at
page `1`. -/
abbrev assignment : BidegreeAssignment (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 :=
  BidegreeAssignment.cohomological 1

/-- The positions `(0, n)` and `(1, n − 1)`: total degree `n` and filtration degree `0` or `1`. -/
def IsTwoPoint (n : ℤ) (pq : ℤ × ℤ) : Prop :=
  pq.1 + pq.2 = n ∧ (pq.1 = 0 ∨ pq.1 = 1)

instance instDecidableIsTwoPoint (n : ℤ) (pq : ℤ × ℤ) : Decidable (IsTwoPoint n pq) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `ℤ/2` at the positions `(0, n)` and `(1, n − 1)`, and `0` elsewhere. -/
noncomputable def twoPointObj (n : ℤ) (pq : ℤ × ℤ) : ModuleCat.{0} ℤ :=
  if IsTwoPoint n pq then ModuleCat.of ℤ (ZMod 2) else ModuleCat.of ℤ PUnit

lemma twoPointObj_of_isTwoPoint {n : ℤ} {pq : ℤ × ℤ} (h : IsTwoPoint n pq) :
    twoPointObj n pq = ModuleCat.of ℤ (ZMod 2) :=
  ite_eq_left h

lemma isZero_twoPointObj {n : ℤ} {pq : ℤ × ℤ} (h : ¬ IsTwoPoint n pq) :
    IsZero (twoPointObj n pq) := by
  rw [twoPointObj, ite_eq_right h]
  exact ModuleCat.isZero_of_subsingleton _

/-- The cohomological spectral sequence, from page `1`, with zero differentials and with `ℤ/2` at
`(0, n)` and `(1, n − 1)` on every page, every other object zero. -/
noncomputable abbrev twoPointSpectralSequence (n : ℤ) :
    SpectralSequence (ModuleCat.{0} ℤ) (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 :=
  ofZeroDifferentials _ 1 (twoPointObj n)

/-- `twoPointSpectralSequence n` converges weakly in degree `n` to every filtered object whose
graded pieces are `ℤ/2` in degrees `0` and `1` and zero otherwise, placed in every degree. -/
noncomputable def converging (n : ℤ) (F : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ)
    (h₀₁ : ∀ p, p = 0 ∨ p = 1 → Nonempty ((gr p).obj F ≅ ModuleCat.of ℤ (ZMod 2)))
    (hz : ∀ p, ¬ (p = 0 ∨ p = 1) → IsZero ((gr p).obj F)) :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ) assignment {n} where
  E := twoPointSpectralSequence n
  H _ := F
  V :=
    { hasLimitPageAt pq _ := inferInstance
      comparison pq h :=
        if hpq : pq.1 = 0 ∨ pq.1 = 1 then
          limitPageIsoOfZeroDifferentials (twoPointObj n) pq ≪≫
            eqToIso (twoPointObj_of_isTwoPoint ⟨by simpa using h, hpq⟩) ≪≫
            (h₀₁ pq.1 hpq).some.symm
        else
          IsZero.iso (isZero_limitPage_of_isZero_page_X _ pq 1 le_rfl
            (isZero_twoPointObj fun h' ↦ hpq h'.2)) (hz pq.1 hpq)
      isZero_gr m _ s h := (h ⟨(s, m - s), rfl, by simp⟩).elim }

/-- `twoPointSpectralSequence n`, converging weakly in degree `n` to `ℤ/4` with `F^0 = ℤ/4`,
`F^1 = 2ℤ/4ℤ` and `F^2 = 0`. -/
noncomputable def zmodFourConverging (n : ℤ) :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ) assignment {n} :=
  converging n zmodFourFiltration (fun _ ↦ nonempty_gr_zmodFour_iso) fun _ ↦ isZero_gr_zmodFour

/-- `twoPointSpectralSequence n`, converging weakly in degree `n` to `ℤ/2 ⊕ ℤ/2` with `F^0` the
whole module, `F^1` the first summand and `F^2 = 0`. -/
noncomputable def kleinConverging (n : ℤ) :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ) assignment {n} :=
  converging n kleinFiltration (fun _ ↦ nonempty_gr_klein_iso) fun _ ↦ isZero_gr_klein

/-- The convergence of `zmodFourConverging n` is strong: the filtration of `ℤ/4` is finite. -/
noncomputable def zmodFourStrongConvergence (n : ℤ) :
    (zmodFourConverging n).E.StrongConvergence assignment {n} (zmodFourConverging n).H :=
  (zmodFourConverging n).V.toStrongConvergence fun _ _ ↦ isFinite_zmodFourFiltration

/-- The convergence of `kleinConverging n` is strong: the filtration of `ℤ/2 ⊕ ℤ/2` is finite. -/
noncomputable def kleinStrongConvergence (n : ℤ) :
    (kleinConverging n).E.StrongConvergence assignment {n} (kleinConverging n).H :=
  (kleinConverging n).V.toStrongConvergence fun _ _ ↦ isFinite_kleinFiltration

/-- **The comparison theorem for finite filtrations, computed.** No morphism
`zmodFourConverging n ⟶ kleinConverging n` is an isomorphism at every position of page `1`: by the
comparison theorem its abutment component in degree `n` would be an isomorphism
`ℤ/4 ≅ ℤ/2 ⊕ ℤ/2`. -/
theorem not_exists_hom_isIso_page_one (n : ℤ) :
    ¬ ∃ φ : zmodFourConverging n ⟶ kleinConverging n, ∀ pq, IsIso ((φ.f.hom 1 le_rfl).f pq) := by
  rintro ⟨φ, hφ⟩
  have := φ.isIso_h_of_isFinite 1 le_rfl hφ (Set.mem_singleton n) isFinite_zmodFourFiltration
    isFinite_kleinFiltration
  exact not_nonempty_iso ⟨FilteredObject.forget.mapIso (asIso (φ.h n))⟩

/-- There is no morphism `(id, h) : zmodFourConverging n ⟶ kleinConverging n`. -/
theorem not_exists_hom_id (n : ℤ) :
    ¬ ∃ φ : zmodFourConverging n ⟶ kleinConverging n, φ.f = 𝟙 (twoPointSpectralSequence n) := by
  rintro ⟨φ, hφ⟩
  refine not_exists_hom_isIso_page_one n ⟨φ, fun pq ↦ ?_⟩
  rw [hφ, SpectralSequence.id_hom, HomologicalComplex.id_f]
  exact IsIso.id _

end TauCeti.Examples.ZModFourComparison
