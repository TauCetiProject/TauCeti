/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Card
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections.BaseLinear
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# Zeroth cohomology of the twisting sheaves on projective space

Let `M` be a free `R`-module with a basis `b` indexed by a type `κ`, and let
`A = Sym M ≅ R[Xᵢ | i ∈ κ]`, so that `Proj A` is projective space over `R`. This file computes
the zeroth cohomology of the twisting sheaves `𝒪(n)` on `Proj A` as an `R`-module, over any
commutative ring `R`:

* for `j : ℕ` and `κ` nonempty, `H⁰(Proj A, 𝒪(j)) ≅ A_j`, the forms of degree `j`, which is free
  with the basis of monomials of degree `j` in the coordinates, indexed by the degree-`j` multisets
  of `κ`;
* for `n < 0` and `κ` with at least two elements, `H⁰(Proj A, 𝒪(n)) = 0`;
* for `κ` with one element, `H⁰(Proj A, 𝒪(n)) ≅ R` for every `n : ℤ`;
* for `κ` empty, `Proj A` is empty and `H⁰(Proj A, 𝒪(n)) = 0` for every `n : ℤ`.

So `H⁰(Proj A, 𝒪(n))` is a free `R`-module for every `n : ℤ`, finitely generated when `κ` is
finite. If `κ` is finite and nonempty and `R` is nontrivial, its rank for `n = j ≥ 0` is
`(card κ).multichoose j`. This is the `H⁰` part of Hartshorne, Theorem III.5.1, and follows
from the computation of global sections (`TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top`)
through the identification of zeroth cohomology with global sections.

Projective space of dimension zero, `M` free of rank one, is the exception to the vanishing for
`n < 0`: the coordinate is invertible there, so if `R` is nontrivial, every twisting sheaf has a
nonzero global section; in particular `H⁰(ℙ⁰_R, 𝒪(-1)) ≠ 0`.

## Main definitions

Both constructions assume that `κ` is nonempty.

* `TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafLinearEquiv`:
  `H⁰(Proj A, 𝒪(j)) ≃ₗ[R] A_j`.
* `TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafBasis`: the basis of `H⁰(Proj A, 𝒪(j))`
  given by the monomials of degree `j`.

## Main results

* `TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg`:
  `H⁰(Proj A, 𝒪(n)) = 0` for `n < 0`, when `κ` has at least two elements.
* `TauCeti.SymmetricAlgebra.free_cohomology_zero_twistingSheaf`,
  `TauCeti.SymmetricAlgebra.finite_cohomology_zero_twistingSheaf`: `H⁰(Proj A, 𝒪(n))` is free for
  every `n`, and finitely generated when `κ` is finite.
* `Module.Basis.nonempty_linearEquiv_cohomology_zero_twistingSheaf_of_unique`: on
  projective space of dimension zero, `H⁰(Proj A, 𝒪(m)) ≅ R` for every `m : ℤ`.
* `TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf`: the rank of
  `H⁰(Proj A, 𝒪(j))` is `(card κ).multichoose j` for `j : ℕ`, when `κ` is finite and nonempty and
  `R` is nontrivial.
* `TauCeti.SymmetricAlgebra.nontrivial_cohomology_zero_twistingSheaf_of_unique`: on projective
  space of dimension zero over a nonzero ring, `H⁰(Proj A, 𝒪(m)) ≠ 0` for every `m : ℤ`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.1(a).
* [Stacks, Lemma 30.8.1 (01XS)](https://stacks.math.columbia.edu/tag/01XS)
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.SymmetricAlgebra

universe u v

variable {R : Type u} {M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*}

local notation "𝒜" => homogeneousSubmodule R M

/-- **The zeroth cohomology of `𝒪(j)` on projective space is the module of forms of degree `j`**:
`H⁰(Proj A, 𝒪(j)) ≃ₗ[R] A_j` for `A = Sym M` and `M` free with a nonempty basis. The inverse sends
a form `r` to the class of the global section `r / 1`. -/
def cohomologyZeroTwistingSheafLinearEquiv (j : ℕ) (b : Module.Basis κ R M) [Nonempty κ] :
    Cohomology (Proj.twistingSheaf 𝒜 j) 0 ≃ₗ[R] 𝒜 j :=
  (cohomologyZeroBaseLinearEquiv R _ _).trans
    (Proj.linearEquivTwistingSheafTop (Proj.over_eq_toSpecCoeff_homogeneousSubmodule R M)
      (bijective_toTwistingSheaf_top j b)).symm

@[simp]
theorem cohomologyZeroTwistingSheafLinearEquiv_symm_apply (j : ℕ) (b : Module.Basis κ R M)
    [Nonempty κ] (r : 𝒜 j) :
    (cohomologyZeroTwistingSheafLinearEquiv j b).symm r =
      (cohomologyZeroBaseLinearEquiv R _ _).symm
        (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤ r) := by
  rw [cohomologyZeroTwistingSheafLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Proj.linearEquivTwistingSheafTop_apply]

/-- The basis of `H⁰(Proj A, 𝒪(j))` given by the monomials of degree `j` in the coordinates,
indexed by the degree-`j` multisets of basis indices. -/
def cohomologyZeroTwistingSheafBasis (j : ℕ) (b : Module.Basis κ R M) [Nonempty κ] :
    Module.Basis (Sym κ j) R (Cohomology (Proj.twistingSheaf 𝒜 j) 0) :=
  (b.symmetricAlgebraHomogeneous j).map (cohomologyZeroTwistingSheafLinearEquiv j b).symm

/-- The monomial basis vector of `H⁰(Proj A, 𝒪(j))` indexed by `s` corresponds to the monomial
`∏_{i ∈ s} Xᵢ`. -/
@[simp]
theorem cohomologyZeroTwistingSheafLinearEquiv_basis (j : ℕ) (b : Module.Basis κ R M)
    [Nonempty κ] (s : Sym κ j) :
    cohomologyZeroTwistingSheafLinearEquiv j b (cohomologyZeroTwistingSheafBasis j b s) =
      b.symmetricAlgebraHomogeneous j s := by
  rw [cohomologyZeroTwistingSheafBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- **Twisting sheaves of negative degree have no zeroth cohomology** on projective space:
`H⁰(Proj A, 𝒪(n)) = 0` for `n < 0`, with `A = Sym M` and `M` free of rank at least two. -/
theorem subsingleton_cohomology_zero_twistingSheaf_of_neg {n : ℤ} (hn : n < 0)
    (b : Module.Basis κ R M) [Nontrivial κ] :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 n) 0) :=
  have : Subsingleton Γ(Proj.twistingSheaf 𝒜 n, ⊤) :=
    ⟨fun s t ↦ (twistingSheaf_top_eq_zero_of_neg hn b s).trans
      (twistingSheaf_top_eq_zero_of_neg hn b t).symm⟩
  (cohomologyZeroBaseLinearEquiv R _ _).toEquiv.subsingleton

/-- **The twisting sheaves on projective space of dimension zero.** For `M` free of rank one over
`R`, `H⁰(Proj (Sym M), 𝒪(m))` is isomorphic to `R` as an `R`-module for every `m : ℤ`. -/
theorem _root_.Module.Basis.nonempty_linearEquiv_cohomology_zero_twistingSheaf_of_unique [Unique κ]
    (b : Module.Basis κ R M) (m : ℤ) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[R] R) := by
  have hspan : Submodule.span R {b default} = ⊤ := by simpa [Set.range_unique] using b.span_eq
  -- The coordinate does not vanish anywhere on `Proj (Sym M)`, so its powers trivialize every
  -- `𝒪(n)`. This reduces the claim to `𝒪(0)`, whose sections have the basis `{1}`.
  let e (n : ℤ) := Proj.twistingSheaf.chartSectionsLinearEquiv n
    (_root_.SymmetricAlgebra.ι R M (b default)) (ι_mem_homogeneousSubmodule R M _) ⊤
    (basicOpen_ι_eq_top R M hspan).ge
  let f : Γ(Proj.twistingSheaf 𝒜 m, ⊤) ≃ₗ[R] Γ(Proj.twistingSheaf 𝒜 (0 : ℕ), ⊤) :=
    { (e m).symm.trans (e (0 : ℕ)) with
      map_smul' r s := by
        simp only [base_smul_globalSections]
        exact ((e m).symm.trans (e (0 : ℕ))).map_smul _ s }
  exact ⟨(cohomologyZeroBaseLinearEquiv R _ _).trans <| f.trans <|
    (cohomologyZeroBaseLinearEquiv R _ _).symm.trans <|
    (cohomologyZeroTwistingSheafBasis 0 b).repr.trans (Finsupp.uniqueLinearEquiv R R default)⟩

/-- For `M` free on a basis indexed by `κ`, the zeroth cohomology `H⁰(Proj A, 𝒪(n))` has a basis for
every `n : ℤ`, which is finite if `κ` is finite. -/
private theorem exists_basis_cohomology_zero_twistingSheaf {κ : Type v} (n : ℤ)
    (b : Module.Basis κ R M) :
    ∃ (ι : Type v) (_ : Module.Basis ι R (Cohomology (Proj.twistingSheaf 𝒜 n) 0)),
      Finite κ → Finite ι := by
  rcases isEmpty_or_nonempty κ with _ | _
  · -- `Proj A` is empty.
    have : Subsingleton M := b.repr.toEquiv.subsingleton
    have := subsingleton_cohomology_of_isEmpty (Proj.twistingSheaf 𝒜 n) 0
    exact ⟨PEmpty, .empty _, fun _ ↦ inferInstance⟩
  rcases subsingleton_or_nontrivial κ with _ | _
  · obtain ⟨_⟩ := nonempty_unique κ
    obtain ⟨e⟩ := b.nonempty_linearEquiv_cohomology_zero_twistingSheaf_of_unique n
    exact ⟨PUnit, (Module.Basis.singleton PUnit R).map e.symm, fun _ ↦ inferInstance⟩
  rcases lt_or_ge n 0 with hn | hn
  · have := subsingleton_cohomology_zero_twistingSheaf_of_neg (R := R) hn b
    exact ⟨PEmpty, .empty _, fun _ ↦ inferInstance⟩
  · lift n to ℕ using hn
    exact ⟨Sym κ n, cohomologyZeroTwistingSheafBasis n b, fun _ ↦ inferInstance⟩

/-- The zeroth cohomology `H⁰(Proj A, 𝒪(n))` on projective space is a free `R`-module for every
`n : ℤ`. -/
theorem free_cohomology_zero_twistingSheaf (n : ℤ) (b : Module.Basis κ R M) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) :=
  have ⟨_, c, _⟩ := exists_basis_cohomology_zero_twistingSheaf n b
  .of_basis c

/-- The zeroth cohomology `H⁰(Proj A, 𝒪(n))` on projective space of finite dimension is a finitely
generated `R`-module for every `n : ℤ`. -/
theorem finite_cohomology_zero_twistingSheaf (n : ℤ) (b : Module.Basis κ R M) [Finite κ] :
    Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) :=
  have ⟨_, c, h⟩ := exists_basis_cohomology_zero_twistingSheaf n b
  have := h inferInstance
  .of_basis c

/-- **The rank of `H⁰(Proj A, 𝒪(j))`** on projective space over a nontrivial ring `R`, with
homogeneous coordinates indexed by a finite nonempty type `κ`, is the number
`(card κ).multichoose j` of monomials of degree `j`. -/
theorem finrank_cohomology_zero_twistingSheaf [Nontrivial R] (j : ℕ) (b : Module.Basis κ R M)
    [Nonempty κ] [Fintype κ] :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 j) 0) = (Fintype.card κ).multichoose j := by
  classical
  rw [Module.finrank_eq_card_basis (cohomologyZeroTwistingSheafBasis j b),
    Sym.card_sym_eq_multichoose]

/-- **Twisting sheaves on projective space of dimension zero have nonzero sections.** For `M` free
of rank one over a nonzero ring `R`, `H⁰(Proj (Sym M), 𝒪(m))` is nontrivial for every `m : ℤ`.
In particular `H⁰(ℙ⁰_R, 𝒪(-1)) ≠ 0`. -/
theorem nontrivial_cohomology_zero_twistingSheaf_of_unique [Nontrivial R] [Unique κ]
    (b : Module.Basis κ R M) (m : ℤ) :
    Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 m) 0) := by
  obtain ⟨e⟩ := b.nonempty_linearEquiv_cohomology_zero_twistingSheaf_of_unique m
  exact e.toEquiv.nontrivial

end TauCeti.SymmetricAlgebra
