/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Complex
public import TauCeti.AlgebraicTopology.DoldKan.Cosimplicial.Normalized

/-!
# Normalized Hochschild cochains of a comodule

Let `H` be a bialgebra over a commutative ring `R` and `M` a right `H`-comodule. A Hochschild
cochain in `M ⊗ H ⊗ ⋯ ⊗ H` is *normalized* when applying the counit to any one of the factors `H`
gives zero. For the coordinate ring of an affine group scheme `G`, where the cochains are the
functions on `Gⁿ` with values in `M` and the counit evaluates at the identity, these are the
functions that vanish as soon as one argument is the identity.

The Hochschild differential preserves the normalized cochains, so they form a subcomplex of the
Hochschild complex. This file proves the normalization theorem: the inclusion of that subcomplex
is a homotopy equivalence, hence a quasi-isomorphism. Elementwise, every Hochschild cocycle of
positive degree differs from a normalized cocycle by a coboundary, and a normalized cochain that
is a coboundary is the coboundary of a normalized cochain. Neither `M` nor `H` is assumed flat or
finite.

Normalized cocycles are the ones that occur in practice: a section of an extension of a group
scheme by a vector group is usually chosen to preserve the identity, and the factor set of such a
section is a normalized `2`-cocycle. The theorem says that restricting to them does not change
the cohomology.

The results are those of the normalized cochain complex of a cosimplicial module
(`TauCeti.AlgebraicTopology.DoldKan.Cosimplicial.Normalized`), applied to the cosimplicial module
`TauCeti.Comodule.hochschildCosimplicial` of Hochschild cochains, whose codegeneracies are the
maps `TauCeti.Comodule.hochschildCodegeneracy` applying the counit.

## Main declarations

* `TauCeti.Comodule.hochschildNormalizedCochains`: the submodule of normalized cochains.
* `TauCeti.Comodule.mem_hochschildNormalizedCochains_succ`: a cochain of positive degree is
  normalized exactly when every codegeneracy kills it.
* `TauCeti.Comodule.hochschildDifferential_mem_hochschildNormalizedCochains`: the differential
  preserves the normalized cochains.
* `TauCeti.Comodule.hochschildNormalizedComplex`: the normalized Hochschild complex.
* `TauCeti.Comodule.homotopyEquivHochschildNormalizedComplex`: its inclusion in the Hochschild
  complex is a homotopy equivalence.
* `TauCeti.Comodule.exists_hochschildDifferential_add_mem_hochschildNormalizedCochains`,
  `TauCeti.Comodule.exists_mem_hochschildNormalizedCochains_hochschildDifferential_eq`: the
  comparison on cocycles and coboundaries.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §§4.14–4.16, for the Hochschild
  complex.
* S. Mac Lane, *Homology*, Chapter VIII, Section 6, for the normalization theorem.
-/

public section

open CategoryTheory AlgebraicTopology

open scoped TensorProduct Simplicial

namespace TauCeti.Comodule

universe u v w

variable (R : Type u) (H : Type v) (M : Type (max v w))
variable [CommRing R] [Semiring H] [Bialgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M]

/-- The normalized Hochschild `n`-cochains of a comodule `M`: the cochains in
`M ⊗ H ⊗ ⋯ ⊗ H` that vanish when the counit is applied to any one of the `n` factors `H`. They
are the normalized cochains of the cosimplicial module of Hochschild cochains. -/
-- Exposed so that the terms of the normalized Hochschild complex unfold to these submodules.
@[expose] noncomputable def hochschildNormalizedCochains (n : ℕ) :
    Submodule R (hochschildCochains R H M n) :=
  (hochschildCosimplicial R H M).normalizedCochains n

/-- Every Hochschild cochain of degree zero is normalized. -/
@[simp]
theorem hochschildNormalizedCochains_zero : hochschildNormalizedCochains R H M 0 = ⊤ :=
  (hochschildCosimplicial R H M).normalizedCochains_zero

variable {R H M} in
/-- A Hochschild cochain of positive degree is normalized exactly when every codegeneracy kills
it. -/
theorem mem_hochschildNormalizedCochains_succ {n : ℕ} {x : hochschildCochains R H M (n + 1)} :
    x ∈ hochschildNormalizedCochains R H M (n + 1) ↔
      ∀ i : Fin (n + 1), hochschildCodegeneracy R H M n i x = 0 :=
  (hochschildCosimplicial R H M).mem_normalizedCochains_succ.trans <| forall_congr' fun i ↦ by
    have h := hochschildCosimplicial_σ R H M i
    exact Eq.congr_left (ConcreteCategory.congr_hom h x)

variable {R H M} in
/-- A Hochschild `1`-cochain `x : M ⊗ H` is normalized exactly when applying the counit to its
factor `H` gives zero. -/
theorem mem_hochschildNormalizedCochains_one {x : hochschildCochains R H M 1} :
    x ∈ hochschildNormalizedCochains R H M 1 ↔ cofreeCounit R H M x = 0 :=
  mem_hochschildNormalizedCochains_succ.trans
    ⟨fun h ↦ (congrArg (· x) (hochschildCodegeneracy_last R H M 0)).symm.trans (h (Fin.last 0)),
      fun h i ↦ by
        obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg (· x) (hochschildCodegeneracy_last R H M 0)).trans h⟩

/-- The alternating sum of the cofaces of the cosimplicial module of Hochschild cochains is the
Hochschild differential. -/
private lemma objD_hochschildCosimplicial_apply (n : ℕ) (x : hochschildCochains R H M n) :
    AlternatingCofaceMapComplex.objD (hochschildCosimplicial R H M) n x =
      hochschildDifferential R H M n x := by
  have h := (alternatingCofaceMapComplex_obj_d (hochschildCosimplicial R H M) n).symm.trans
    (hochschildComplex_d R H M n)
  exact ConcreteCategory.congr_hom h x

variable {R H M} in
/-- The Hochschild differential of a normalized cochain is normalized. -/
theorem hochschildDifferential_mem_hochschildNormalizedCochains {n : ℕ}
    {x : hochschildCochains R H M n} (hx : x ∈ hochschildNormalizedCochains R H M n) :
    hochschildDifferential R H M n x ∈ hochschildNormalizedCochains R H M (n + 1) :=
  objD_hochschildCosimplicial_apply R H M n x ▸
    (hochschildCosimplicial R H M).objD_apply_mem_normalizedCochains hx

/-! ### The normalized Hochschild complex -/

/-- The normalized Hochschild complex of a comodule `M` over a bialgebra `H`: the subcomplex of
the Hochschild complex formed by the normalized cochains. -/
-- Exposed so that its terms unfold to modules of cochains in the statements below.
@[expose] noncomputable def hochschildNormalizedComplex :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  (hochschildCosimplicial R H M).normalizedCochainComplex

/-- The term of degree `n` of the normalized Hochschild complex is the module of normalized
`n`-cochains. -/
@[simp]
theorem hochschildNormalizedComplex_X (n : ℕ) :
    (hochschildNormalizedComplex R H M).X n =
      ModuleCat.of R (hochschildNormalizedCochains R H M n) :=
  (rfl)

/-- The differential of the normalized Hochschild complex is the restriction of the Hochschild
differential. -/
@[simp]
theorem hochschildNormalizedComplex_d (n : ℕ) :
    (hochschildNormalizedComplex R H M).d n (n + 1) =
      ModuleCat.ofHom ((hochschildDifferential R H M n).restrict fun _ ↦
        hochschildDifferential_mem_hochschildNormalizedCochains) :=
  ((hochschildCosimplicial R H M).normalizedCochainComplex_d n).trans <|
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      Subtype.ext (objD_hochschildCosimplicial_apply R H M n x.val)

/-- The inclusion of the normalized Hochschild complex in the Hochschild complex. -/
noncomputable def inclusionOfHochschildNormalizedComplex :
    hochschildNormalizedComplex R H M ⟶ hochschildComplex R H M :=
  (hochschildCosimplicial R H M).inclusionOfNormalizedCochainComplex

/-- The inclusion of the normalized Hochschild complex is the inclusion of the normalized
cochains in each degree. -/
@[simp]
theorem inclusionOfHochschildNormalizedComplex_f (n : ℕ) :
    (inclusionOfHochschildNormalizedComplex R H M).f n =
      ModuleCat.ofHom (hochschildNormalizedCochains R H M n).subtype :=
  (hochschildCosimplicial R H M).inclusionOfNormalizedCochainComplex_f n

/-- **The normalization theorem for the Hochschild complex of a comodule.** The inclusion of the
normalized Hochschild complex in the Hochschild complex is a homotopy equivalence. -/
noncomputable def homotopyEquivHochschildNormalizedComplex :
    HomotopyEquiv (hochschildNormalizedComplex R H M) (hochschildComplex R H M) :=
  (hochschildCosimplicial R H M).homotopyEquivNormalizedCochainComplex

/-- The homotopy equivalence between the normalized Hochschild complex and the Hochschild complex
is the inclusion. -/
@[simp]
theorem homotopyEquivHochschildNormalizedComplex_hom :
    (homotopyEquivHochschildNormalizedComplex R H M).hom =
      inclusionOfHochschildNormalizedComplex R H M :=
  (hochschildCosimplicial R H M).homotopyEquivNormalizedCochainComplex_hom

/-- The inclusion of the normalized Hochschild complex in the Hochschild complex is a
quasi-isomorphism: the normalized cochains compute the same cohomology. -/
instance quasiIso_inclusionOfHochschildNormalizedComplex :
    QuasiIso (inclusionOfHochschildNormalizedComplex R H M) :=
  (hochschildCosimplicial R H M).quasiIso_inclusionOfNormalizedCochainComplex

/-! ### Cocycles and coboundaries -/

variable {R H M} in
/-- Every Hochschild cocycle of positive degree is cohomologous to a normalized cochain: adding a
suitable coboundary to it gives a normalized cochain, which is again a cocycle. -/
theorem exists_hochschildDifferential_add_mem_hochschildNormalizedCochains {n : ℕ}
    {z : hochschildCochains R H M (n + 1)} (hz : hochschildDifferential R H M (n + 1) z = 0) :
    ∃ y : hochschildCochains R H M n,
      hochschildDifferential R H M n y + z ∈ hochschildNormalizedCochains R H M (n + 1) := by
  obtain ⟨y, hy⟩ := (hochschildCosimplicial R H M).exists_objD_add_mem_normalizedCochains
    (z := z) ((objD_hochschildCosimplicial_apply R H M (n + 1) z).trans hz)
  exact ⟨y, objD_hochschildCosimplicial_apply R H M n y ▸ hy⟩

variable {R H M} in
/-- A normalized Hochschild cochain that is a coboundary is the coboundary of a normalized
cochain. -/
theorem exists_mem_hochschildNormalizedCochains_hochschildDifferential_eq {n : ℕ}
    {z : hochschildCochains R H M (n + 1)} (hz : z ∈ hochschildNormalizedCochains R H M (n + 1))
    {y : hochschildCochains R H M n} (hy : hochschildDifferential R H M n y = z) :
    ∃ y' ∈ hochschildNormalizedCochains R H M n, hochschildDifferential R H M n y' = z := by
  obtain ⟨y', hy', h⟩ := (hochschildCosimplicial R H M).exists_mem_normalizedCochains_objD_eq hz
    ((objD_hochschildCosimplicial_apply R H M n y).trans hy)
  exact ⟨y', hy', (objD_hochschildCosimplicial_apply R H M n y').symm.trans h⟩

end TauCeti.Comodule
