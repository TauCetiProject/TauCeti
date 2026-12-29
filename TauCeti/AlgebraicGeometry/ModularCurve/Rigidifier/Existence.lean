/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sigma
import TauCeti.AlgebraicGeometry.ModularCurve.YFull
import TauCeti.CategoryTheory.Yoneda

/-!
# Rigidifiers over an arbitrary base

Over every scheme `B` there is a moduli problem over `Ell/B` which is representable, and étale,
surjective and quasi-compact over `Ell/B`
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_representableBy_etale_surjective_quasiCompact`).
The naive problem `[Γ(N)]` with `N ≥ 3` is such a problem if `N` is invertible on `B`. In general,
the problem represented by the disjoint union of the moduli schemes of `[Γ(3)]` and `[Γ(4)]` is,
since at every point of `B` one of `3` and `4` is invertible.

The representing morphisms of such a problem are fpqc coverings, so properties of morphisms of
schemes which satisfy fpqc descent descend along them
(`exists_representableBy_etale_surjective_inf_flat_inf_quasiCompact`).

Representable étale surjective problems are those over which Katz and Mazur test whether a moduli
problem is the quotient of another by a finite group
(`TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData`). By the theorem of this file, that
condition is not vacuous over any base.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.7 and 7.1.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u})

/-- **Rigidifiers exist over every base**: there is a moduli problem over `Ell/B` which is
representable, and étale, surjective and quasi-compact over `Ell/B`. -/
theorem exists_representableBy_etale_surjective_quasiCompact :
    ∃ (Q : ModuliProblem B) (U : EllObj B) (D : Q.RelRepData), Nonempty (Q.RepresentableBy U) ∧
      D.HasProperty @Etale ∧ D.HasProperty @Surjective ∧ D.HasProperty @QuasiCompact := by
  let N (i : ULift.{u} Bool) : ℕ := if i.down then 3 else 4
  have h3 (i) : 3 ≤ N i := by dsimp only [N]; split <;> norm_num
  have hN (i) : NeZero (N i) := ⟨by have := h3 i; omega⟩
  let D (i) := gammaNaiveRelRepData (B := B) (N := N i)
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  let R (i) := gammaNaiveRepresentableBy B (h3 i)
  refine ⟨_, _, RelRepData.sigma D R, ⟨.uliftYoneda _⟩,
    RelRepData.hasProperty_sigma R fun _ ↦ hasProperty_etale_gammaNaiveRelRepData,
    RelRepData.hasProperty_surjective_sigma R fun X s ↦ ?_,
    RelRepData.hasProperty_quasiCompact_sigma R fun _ ↦
      hasProperty_isAffineHom_gammaNaiveRelRepData.mono fun _ _ f (_ : IsAffineHom f) ↦
        inferInstance⟩
  -- a field in which `3` and `4` both vanish is trivial
  obtain ⟨i, hi⟩ : ∃ i, (N i : X.base.residueField s) ≠ 0 := by
    by_contra! h
    have h₃ := h ⟨true⟩
    have h₄ := h ⟨false⟩
    simp only [N] at h₃ h₄
    push_cast at h₃ h₄
    exact one_ne_zero (α := X.base.residueField s) (by linear_combination h₄ - h₃)
  exact ⟨i, mem_range_naiveLevel_rep_hom (D i) (ψ := MonoidHom.id _) Function.injective_id X hi⟩

/-- Over every base there is a representable étale moduli problem whose representing morphisms are
surjective, flat and quasi-compact, so that properties of morphisms of schemes which satisfy fpqc
descent descend along them (`RelRepData.hasProperty_iff_of_representableBy`). -/
theorem exists_representableBy_etale_surjective_inf_flat_inf_quasiCompact :
    ∃ (Q : ModuliProblem B) (U : EllObj B) (D : Q.RelRepData), Nonempty (Q.RepresentableBy U) ∧
      D.HasProperty @Etale ∧ D.HasProperty (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  obtain ⟨Q, U, D, hR, he, hs, hq⟩ := exists_representableBy_etale_surjective_quasiCompact B
  exact ⟨Q, U, D, hR, he, D.hasProperty_iff.mpr fun X ↦
    have := D.hasProperty_iff.mp he X
    ⟨⟨D.hasProperty_iff.mp hs X, inferInstance⟩, D.hasProperty_iff.mp hq X⟩⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
