/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange

/-!
# Smoothness of projective space

Let `M` be a free module with a finite basis `b : κ → M` over a commutative ring `R`. The
projective spectrum `Proj (Sym M)` of its symmetric algebra is the projective space `ℙⁿ_R` with
`n + 1 = #κ` when `κ` is nonempty, and is empty when `κ` is empty. It is covered by the standard
charts `D₊(b k)`, and dehomogenization at `b k` identifies the ring of `D₊(b k)` with the
polynomial ring `R[Xⱼ : j ≠ k]` (`Module.Basis.symmetricAlgebraAwayEquiv`), and the functions on
`D₊(b k)` form this polynomial ring as an `R`-algebra, with `Xⱼ` the ratio `b j / b k`
(`Module.Basis.mvPolynomialEquivBasicOpen`). Hence every chart is an affine space of relative
dimension `n` over `Spec R`, and `Proj (Sym M)` is smooth of relative dimension `n` over `Spec R`.

Together with properness (`TauCeti.SymmetricAlgebra.instIsProperProjToSpec`), this makes
`ℙⁿ_R` a smooth proper scheme over `Spec R`; for instance `ℙⁿ_ℤ` is a smooth proper model over `ℤ`
of `ℙⁿ_ℚ`.

## Main results

* `Module.Basis.mvPolynomialEquivBasicOpen`: the `R`-algebra of functions on the standard chart
  `D₊(b k)` is `R[Xⱼ : j ≠ k]`, with `Xⱼ` the ratio `b j / b k`
  (`Module.Basis.mvPolynomialEquivBasicOpen_X`).
* `TauCeti.SymmetricAlgebra.smoothOfRelativeDimension_projToSpec`: for a finite basis indexed by
  `κ`, `Proj (Sym M)` is smooth of relative dimension `#κ - 1` over `Spec R`.
* `TauCeti.SymmetricAlgebra.instSmoothProjToSpec`, `TauCeti.SymmetricAlgebra.instSmoothOver`:
  `Proj (Sym M)` is smooth over `Spec R` for every finite free module `M`.
* `TauCeti.SymmetricAlgebra.instSmoothOfRelativeDimensionProjToSpecFin`,
  `TauCeti.SymmetricAlgebra.instSmoothOfRelativeDimensionOverFin`: the projective space
  `ℙⁿ_R = Proj (Sym (R^{n+1}))` is smooth of relative dimension `n` over `Spec R`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition II.2.5 (the standard
  charts `D₊(f)` of `Proj`).
* The Stacks Project, Section 27.8 (the projective spectrum of a graded ring).
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u

namespace TauCeti.SymmetricAlgebra

variable (R : Type u) {M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The ring of the standard chart `D₊(b k)` of `Proj (Sym M)` at a vector of a finite basis `b`
indexed by `κ` is standard smooth of relative dimension `#κ - 1` over `R`: it is a polynomial ring
in `#κ - 1` variables (`Module.Basis.symmetricAlgebraAwayEquiv`). -/
theorem isStandardSmoothOfRelativeDimension_away {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M) (k : κ) :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card κ - 1) R
      (Away (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b k))) := by
  have hcard : Nat.card {j // j ≠ k} = Nat.card κ - 1 := by
    classical
    have := Nat.card_congr (Equiv.optionSubtypeNe k)
    rw [Finite.card_option] at this
    omega
  have := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R {j // j ≠ k}
  rw [hcard] at this
  exact .of_algEquiv _ (b.symmetricAlgebraAwayEquiv k).symm

/-- **Projective space is smooth.** For a free module `M` with a finite basis indexed by `κ`, the
projective spectrum `Proj (Sym M)` is smooth of relative dimension `#κ - 1` over `Spec R`: it is
covered by the standard charts `D₊(b k)`, each an affine space of that dimension over `Spec R`. -/
theorem smoothOfRelativeDimension_projToSpec {κ : Type*} [Finite κ] (b : Module.Basis κ R M) :
    SmoothOfRelativeDimension (Nat.card κ - 1) (projToSpec R M) := by
  -- on each standard chart `D₊(b k)` the structure morphism is that of an affine space
  have hchart (k : κ) : SmoothOfRelativeDimension (Nat.card κ - 1)
      (Proj.awayι _ _ (ι_mem_homogeneousSubmodule R M (b k)) one_pos ≫ projToSpec R M) := by
    have := isStandardSmoothOfRelativeDimension_away R b k
    rw [awayι_projToSpec, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr this)
  -- the standard charts of the basis vectors cover, as the basis spans `M`
  let 𝒰 : (Proj (homogeneousSubmodule R M)).OpenCover :=
    Scheme.Cover.mkOfCovers κ _
      (fun k ↦ Proj.awayι _ _ (ι_mem_homogeneousSubmodule R M (b k)) one_pos) fun p ↦ by
        have hp : p ∈ (⊤ : (Proj (homogeneousSubmodule R M)).Opens) := trivial
        rw [← iSup_basicOpen_ι_eq_top R M b b.span_eq, TopologicalSpace.Opens.mem_iSup] at hp
        obtain ⟨k, hk⟩ := hp
        rw [← Proj.opensRange_awayι _ _ (ι_mem_homogeneousSubmodule R M (b k)) one_pos] at hk
        exact ⟨k, hk⟩
  have (k : 𝒰.I₀) : IsAffine (𝒰.X k) := inferInstanceAs (IsAffine (Spec _))
  exact HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension _) 𝒰 fun k ↦
    (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension _)).mp (hchart k)

/-- The projective spectrum of the symmetric algebra of a finite free module is smooth over the
coefficient ring. -/
instance instSmoothProjToSpec [Module.Free R M] [Module.Finite R M] :
    Smooth (projToSpec R M) :=
  (smoothOfRelativeDimension_projToSpec R (Module.Free.chooseBasis R M)).smooth

/-- The projective spectrum of the symmetric algebra of a finite free module is smooth over the
coefficient ring, as a scheme over it. -/
instance instSmoothOver [Module.Free R M] [Module.Finite R M] :
    Smooth (Proj (homogeneousSubmodule R M) ↘ Spec (.of R)) :=
  instSmoothProjToSpec R

/-- **The projective space `ℙⁿ_R = Proj (Sym (R^{n+1}))` is smooth of relative dimension `n`**
over `Spec R`. -/
instance instSmoothOfRelativeDimensionProjToSpecFin (n : ℕ) :
    SmoothOfRelativeDimension n (projToSpec R (Fin (n + 1) → R)) := by
  simpa using smoothOfRelativeDimension_projToSpec R (Pi.basisFun R (Fin (n + 1)))

/-- The projective space `ℙⁿ_R` is smooth of relative dimension `n` over `Spec R`, as a scheme over
it. -/
instance instSmoothOfRelativeDimensionOverFin (n : ℕ) :
    SmoothOfRelativeDimension n (Proj (homogeneousSubmodule R (Fin (n + 1) → R)) ↘ Spec (.of R)) :=
  instSmoothOfRelativeDimensionProjToSpecFin R n

/-- `Proj (Sym V)` with `dim V = d + 1` is smooth of relative dimension `d` over `Spec k`. -/
theorem smoothOfRelativeDimension_proj_of_finrank_eq_succ {k V : Type u} [Field k]
    [AddCommGroup V] [Module k V] {d : ℕ} (hV : Module.finrank k V = d + 1) :
    SmoothOfRelativeDimension d (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)) := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  let b : Module.Basis (Fin (d + 1)) k V := Module.finBasisOfFinrankEq k V hV
  rw [over_eq_projToSpec]
  simpa using smoothOfRelativeDimension_projToSpec k b

end TauCeti.SymmetricAlgebra

namespace Module.Basis

open Opposite TauCeti.SymmetricAlgebra

variable {R : Type u} {M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*}
  (b : Module.Basis κ R M) (k : κ)

/-- **The functions on a standard chart of projective space.** For a basis `b` of `M`, the functions
on the standard chart `D₊(b k)` of `Proj (Sym M)` form the polynomial ring `R[Xⱼ : j ≠ k]` as an
`R`-algebra, with `Xⱼ` the ratio `b j / b k` (`Module.Basis.mvPolynomialEquivBasicOpen_X`). Here `R`
acts on the functions through the structure morphism to `Spec R`. -/
noncomputable def mvPolynomialEquivBasicOpen :
    letI : Algebra R Γ(Proj (homogeneousSubmodule R M),
        Proj.basicOpen _ (SymmetricAlgebra.ι R M (b k))) :=
      (((Proj (homogeneousSubmodule R M)).baseRingToStructurePresheaf R).app
        (op (Proj.basicOpen _ (SymmetricAlgebra.ι R M (b k))))).hom.toAlgebra
    MvPolynomial {j // j ≠ k} R ≃ₐ[R]
      Γ(Proj (homogeneousSubmodule R M), Proj.basicOpen _ (SymmetricAlgebra.ι R M (b k))) :=
  letI : Algebra R Γ(Proj (homogeneousSubmodule R M),
      Proj.basicOpen _ (SymmetricAlgebra.ι R M (b k))) :=
    (((Proj (homogeneousSubmodule R M)).baseRingToStructurePresheaf R).app
      (op (Proj.basicOpen _ (SymmetricAlgebra.ι R M (b k))))).hom.toAlgebra
  .ofCommutes ((b.symmetricAlgebraAwayEquiv k).symm.toRingEquiv.trans
    (Proj.basicOpenIsoAway _ _ (ι_mem_homogeneousSubmodule R M (b k))
      one_pos).commRingCatIsoToRingEquiv)
    fun r ↦ by
      have h := (b.symmetricAlgebraAwayEquiv k).symm.commutes r
      rw [MvPolynomial.algebraMap_eq] at h
      -- the constant `r` goes to the fraction `r / 1`, the pullback of `r` from `Spec R`
      refine (congrArg (Proj.awayToSection _ _) h).trans ?_
      rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        CommRingCat.comp_apply, Proj.over_eq_toSpecCoeff_homogeneousSubmodule,
        Proj.toSpecCoeff_appLE_basicOpen _ (ι_mem_homogeneousSubmodule R M (b k)) one_pos]

/-- The chart isomorphism `Module.Basis.mvPolynomialEquivBasicOpen` sends `Xⱼ` to the ratio
`b j / b k`. -/
@[simp]
theorem mvPolynomialEquivBasicOpen_X (j : {j // j ≠ k}) :
    b.mvPolynomialEquivBasicOpen k (MvPolynomial.X j) =
      Proj.awayToSection _ _ (awayLinearMap R (b k) (b j)) := by
  rw [← symmetricAlgebraAwayEquiv_symm_X]
  -- by definition, the chart isomorphism is the inverse of `symmetricAlgebraAwayEquiv` followed by
  -- `Proj.awayToSection`
  rfl

end Module.Basis
