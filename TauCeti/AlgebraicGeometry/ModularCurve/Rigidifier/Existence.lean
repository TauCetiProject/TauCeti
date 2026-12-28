/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.FlatObject
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sigma
import TauCeti.AlgebraicGeometry.ModularCurve.YFull
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.CategoryTheory.Yoneda

/-!
# Rigidifiers over an arbitrary base

Over every scheme `B` there is a moduli problem over `Ell/B` which is representable, and étale and
surjective over `Ell/B`
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_representableBy_etale_surjective`). The naive
problem `[Γ(N)]` with `N ≥ 3` is such a problem if `N` is invertible on `B`. In general, the problem
represented by the disjoint union of the moduli schemes of `[Γ(3)]` and `[Γ(4)]` is, since at every
point of `B` one of `3` and `4` is invertible.

Representable étale surjective problems are those over which Katz and Mazur test whether a moduli
problem is the quotient of another by a finite group
(`TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData`). By the theorem of this file, that
condition is not vacuous over any base.

The members of the disjoint union are affine over `Ell/B`, so the problem is moreover quasi-compact
over `Ell/B`. Consequently every object of `Ell/B` has an fpqc cover by an object with an arrow to
an object flat over `Ell/B` (`TauCeti.AlgebraicGeometry.ModuliProblem.exists_hom_isFlat`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.7 and 7.1.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u})

/-- The rigidifier given by the disjoint union of the moduli schemes of `[Γ(3)]` and `[Γ(4)]`. -/
private theorem exists_rigidifier :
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
    (RelRepData.hasProperty_iff _).mpr fun X ↦ ?_⟩
  · -- a field in which `3` and `4` both vanish is trivial
    obtain ⟨i, hi⟩ : ∃ i, (N i : X.base.residueField s) ≠ 0 := by
      by_contra! h
      have h₃ := h ⟨true⟩
      have h₄ := h ⟨false⟩
      simp only [N] at h₃ h₄
      push_cast at h₃ h₄
      exact one_ne_zero (α := X.base.residueField s) (by linear_combination h₄ - h₃)
    exact ⟨i, mem_range_naiveLevel_rep_hom (D i) (ψ := MonoidHom.id _) Function.injective_id X hi⟩
  · -- the disjoint union is finite, and its members are affine over the base of `X`
    have h (i : ULift.{u} Bool) : QuasiCompact ((D i).rep X).hom :=
      have : IsAffineHom ((D i).rep X).hom :=
        (RelRepData.hasProperty_iff _).mp hasProperty_isAffineHom_gammaNaiveRelRepData X
      inferInstance
    rw [RelRepData.sigma_rep]
    have : Finite (sigmaOpenCover fun i ↦ ((D i).rep X).left).I₀ :=
      inferInstanceAs (Finite (ULift Bool))
    exact QuasiCompact.of_openCover _ (sigmaOpenCover fun i ↦ ((D i).rep X).left) fun i ↦
      (congrArg QuasiCompact (Limits.Sigma.ι_comp_desc _ i)).mpr (h i)

/-- **Rigidifiers exist over every base**: there is a moduli problem over `Ell/B` which is
representable, and étale and surjective over `Ell/B`. -/
theorem exists_representableBy_etale_surjective :
    ∃ (Q : ModuliProblem B) (U : EllObj B) (D : Q.RelRepData), Nonempty (Q.RepresentableBy U) ∧
      D.HasProperty @Etale ∧ D.HasProperty @Surjective :=
  have ⟨Q, U, D, hU, he, hs, _⟩ := exists_rigidifier B
  ⟨Q, U, D, hU, he, hs⟩

variable {B}

/-- **Every elliptic curve is fpqc locally pulled back from a flat object of `Ell/B`**: every object
`X` of `Ell/B` has an arrow `X' ⟶ X`, surjective, flat and quasi-compact on bases, such that `X'`
has an arrow to an object flat over `Ell/B`. -/
theorem exists_hom_isFlat (X : EllObj B) :
    ∃ (X' V : EllObj B) (f : X' ⟶ X) (_ : X' ⟶ V), V.IsFlat ∧
      Surjective f.base ∧ Flat f.base ∧ QuasiCompact f.base := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, hq⟩ := exists_rigidifier B
  have hf : D.HasProperty @Flat :=
    D.hasProperty_iff.mpr fun X ↦ have := D.hasProperty_iff.mp he X; inferInstance
  refine ⟨_, U, X.baseChangeFunctorHom (D.rep X), R.homEquiv.symm (D.universal X), hf.isFlat R, ?_⟩
  rw [EllObj.baseChangeFunctorHom_base]
  exact ⟨D.hasProperty_iff.mp hs X, D.hasProperty_iff.mp hf X, D.hasProperty_iff.mp hq X⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
