/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Multiplicity
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
import TauCeti.RepresentationTheory.OfModule

/-!
# Projective characters

Let `k` be an algebraically closed field of characteristic `p`, `G` a finite group, and `τ` a
group isomorphism of the `m`-th roots of unity of `k` with those of a field `L` of
characteristic zero. The **projective character** of a projective `k[G]`-module is its Brauer
character: for the projective cover `P_φ` of a simple module `S_φ` this is the function `Φ_φ`
of Webb's §9.5 and §10.2 — under the admissibility condition that the order of every
`p`-regular element divides `m`.
Under that condition, for a lift of `P_φ` to a `p`-modular system whose comparison of roots
of unity is the one fixed by `τ`, the ordinary character of the lift agrees with the Brauer
character of `P_φ` on the `p`-regular elements
(`Representation.brauerCharacter_baseChange_eq_character`), both vanish off them, and the
values at the `p`-regular elements are sums of roots of unity of `L` with no truncation
(`Representation.exists_brauerCharacter_eq_sum`, applied through
`TauCeti.projectiveCharacter_def`). For inadmissible `m` the same formula still defines a
function, but eigenvalues outside the `m`-th roots of unity are truncated by the lift along
`τ`, and the identification with ordinary characters of lifts can fail.

The main result is the expansion of a projective character in the irreducible Brauer
characters by the entries of the Cartan matrix: for a projective cover `P j` of a simple
module `S j`,

`Φ j = ∑ i, C i j • φ i`,

where `φ i` is the irreducible Brauer character of `S i`. The proof applies the general
expansion of a Brauer character in the irreducible Brauer characters by Jordan–Hölder
multiplicities — `Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity`, proved
in `TauCeti/RepresentationTheory/BrauerCharacter/Multiplicity.lean` and imported here only
as an ingredient — to the representation on `(P j).obj`, and identifies the multiplicity
of `S i` in `(P j).obj` with the Cartan entry `C i j`. This is the `p`-regular shadow of
the identity `Φ_φ = ∑_χ d_{χφ} χ` over a `p`-modular system: restricting it to the
`p`-regular elements and expanding each ordinary character there gives the Cartan entries
`∑_χ d_{χφ} d_{χψ} = (Dᵀ D)_{ψφ}` — this reading of the entries as a product `Dᵀ D` is
for families indexed so that `P j` is the projective cover of `S j` for each `j`; for
independently ordered families it holds after the corresponding reindexing of the columns.

## Main definitions

* `TauCeti.projectiveCharacter`: the projective character `Φ` of a finite projective
  `k[G]`-module, as a function `G → L`.

## Main results

* `TauCeti.projectiveCharacter_eq_sum_cartanMatrix_mul`: the expansion `Φ j = ∑ i, C i j • φ i`
  of a projective character in the irreducible Brauer characters.
* `TauCeti.projectiveCharacter_of_not_coprime`: a projective character vanishes at the
  `p`-singular elements.
* `TauCeti.projectiveCharacter_mem_classFunction`: a projective character is a class
  function.
* `TauCeti.pairwise_isEmpty_equiv_ofModule'`,
  `TauCeti.IsExhaustiveSimpleFamily.exists_equiv_ofModule'`: an exhaustive family of pairwise
  non-isomorphic simple modules gives a complete family of pairwise inequivalent irreducible
  representations.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, §9.5, pp. 157–160, §10.1,
  Proposition 10.1.3(5) and Example 10.1.4, and §10.2, pp. 174–178.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Lecture 1, Proposition 1.12, p. 5.
-/

public section

open MonoidAlgebra Module

public section

namespace TauCeti

open CategoryTheory

universe u v

section ProjectiveCharacter

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type*} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Monoid G] [Fintype G]
  (P : (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  [Module k ↥P.obj] [IsScalarTower k (MonoidAlgebra k G) ↥P.obj]
  [FiniteDimensional k ↥P.obj]

/-- **The projective character `Φ`.** The projective character of the finite projective
`k[G]`-module `P` is its Brauer character: the function `G → L` recording the eigenvalue
data of the group elements, through the fixed identification `τ` of the prime-to-`p` roots of
unity. For the projective cover of a simple module this is the function `Φ_φ` of Webb's §9.5
and §10.2: under the admissibility condition that the order of every `p`-regular element
divides `m`, it is the restriction to the `p`-regular elements of the ordinary character of
any lift of `P` to a `p`-modular system whose comparison of roots of unity is the one fixed
by `τ`; for inadmissible `m` the eigenvalues outside the `m`-th roots of unity are truncated
by the lift along `τ`. -/
noncomputable def projectiveCharacter : G → L :=
  (_root_.Representation.ofModule' (k := k) (G := G) ↥P.obj).brauerCharacter p τ

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- The projective character is the Brauer character of the projective module. -/
theorem projectiveCharacter_def :
    projectiveCharacter (p := p) τ P =
      (_root_.Representation.ofModule' (k := k) (G := G) ↥P.obj).brauerCharacter p τ := by
  simp [projectiveCharacter]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- A projective character vanishes at the `p`-singular elements. -/
theorem projectiveCharacter_of_not_coprime {g : G} (hg : ¬ p.Coprime (orderOf g)) :
    projectiveCharacter (p := p) τ P g = 0 := by
  rw [projectiveCharacter_def]
  exact _root_.Representation.brauerCharacter_of_not_coprime p τ _ hg

end ProjectiveCharacter

section ProjectiveCharacterGroup

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type*} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Group G] [Fintype G]
  (P : (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  [Module k ↥P.obj] [IsScalarTower k (MonoidAlgebra k G) ↥P.obj]
  [FiniteDimensional k ↥P.obj]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- A projective character is a class function: it is constant on conjugacy classes. -/
theorem projectiveCharacter_mem_classFunction :
    projectiveCharacter (p := p) τ P ∈ ClassFunction L G := by
  rw [projectiveCharacter_def]
  exact _root_.Representation.brauerCharacter_mem_classFunction p τ _

end ProjectiveCharacterGroup

/-! ### Families of simple modules as families of representations -/

section SimpleFamily

variable {k : Type*} [Field k] {G : Type*} [Monoid G]

/-- The representation `Representation.ofModule' M` of a simple `k[G]`-module `M` is irreducible. -/
instance isIrreducible_ofModule' (M : Type*) [AddCommGroup M] [Module k M]
    [Module (MonoidAlgebra k G) M] [IsScalarTower k (MonoidAlgebra k G) M]
    [IsSimpleModule (MonoidAlgebra k G) M] :
    (_root_.Representation.ofModule' (k := k) (G := G) M).IsIrreducible :=
  (TauCeti.Representation.isIrreducible_ofModule'_iff M).2 inferInstance

/-- Pairwise non-isomorphic `k[G]`-modules give pairwise inequivalent representations
`Representation.ofModule'`. -/
theorem pairwise_isEmpty_equiv_ofModule' {I : Type*} {S : I → Type*} [∀ i, AddCommGroup (S i)]
    [∀ i, Module k (S i)] [∀ i, Module (MonoidAlgebra k G) (S i)]
    [∀ i, IsScalarTower k (MonoidAlgebra k G) (S i)]
    (hS : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[MonoidAlgebra k G] S j)) :
    Pairwise fun i j ↦ IsEmpty ((_root_.Representation.ofModule' (k := k) (G := G) (S i)).Equiv
      (_root_.Representation.ofModule' (k := k) (G := G) (S j))) := fun i j hij ↦
  ⟨fun φ ↦ (hS hij).elim ((TauCeti.Representation.ofModule'AsModuleEquiv (S i)).symm.trans
    ((TauCeti.Representation.asModuleLinearEquivOfEquiv φ).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv (S j))))⟩

/-- If `(S i)` is an exhaustive family of simple `k[G]`-modules, every finite-dimensional
irreducible representation of `G` over `k` is equivalent to some
`Representation.ofModule' (S i)`. -/
theorem IsExhaustiveSimpleFamily.exists_equiv_ofModule' {k : Type u} [Field k] {G : Type u}
    [Monoid G] {I : Type v} {S : I → FGModuleCat.{u} (MonoidAlgebra k G)}
    [∀ i, Module k (S i).obj] [∀ i, IsScalarTower k (MonoidAlgebra k G) (S i).obj]
    (hS : IsExhaustiveSimpleFamily S) (W : Type u) [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ : _root_.Representation k G W) (hρ : ρ.IsIrreducible) :
    ∃ i, Nonempty (ρ.Equiv (_root_.Representation.ofModule' (k := k) (G := G) (S i).obj)) := by
  have hsimple : IsSimpleModule (MonoidAlgebra k G) ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hS
    (@FGModuleCat.of (MonoidAlgebra k G) _ ρ.asModule _ _
      (Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G) ρ.asModule)) hsimple
  exact ⟨i, ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    (e.trans (TauCeti.Representation.ofModule'AsModuleEquiv (S i).obj).symm)⟩⟩

end SimpleFamily

section ProjectiveCharacterExpansion

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type*} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Monoid G] [Fintype G] {I : Type v} [Fintype I]
  (P : I → (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  (S : I → FGModuleCat.{u} (MonoidAlgebra k G))
  [∀ i, IsSimpleModule (MonoidAlgebra k G) (S i)]
  [IsArtinianRing (MonoidAlgebra k G)]
  [∀ i, Module k ↥(P i).obj] [∀ i, Module k ↥(S i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(P i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(S i).obj]
  [∀ i, FiniteDimensional k ↥(P i).obj] [∀ i, FiniteDimensional k ↥(S i).obj]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- **Expansion of a projective character in the irreducible Brauer characters**
(Webb, Example 10.1.4). The projective character of the projective cover `P j` is the sum over
the simple modules `S i` of the Cartan matrix entry `C i j`, times the irreducible Brauer
character of `S i`. This is the `p`-regular shadow of the identity `Φ j = ∑ χ, d χ j • χ` over
a `p`-modular system (under the admissibility condition that the order of every `p`-regular
element divides `m`): expanding each ordinary character `χ` on the `p`-regular elements in
the irreducible Brauer characters turns the decomposition numbers `d χ j` into the Cartan
entries `∑ χ, d χ i • d χ j = (Dᵀ D) i j`. The reading of the entries as the product `Dᵀ D`
is for the families as indexed here when `P j` is the projective cover of `S j` for each `j`;
the theorem itself is stated for the two independently given families `P` and `S`, and for
independently ordered families the `Dᵀ D` reading holds after the corresponding reindexing
of the columns. -/
theorem projectiveCharacter_eq_sum_cartanMatrix_mul
    (hind : ∀ i, IsIndecomposableModule (MonoidAlgebra k G) (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[MonoidAlgebra k G] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[MonoidAlgebra k G] (S j : Type u)))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (j : I) (g : G) :
    projectiveCharacter (p := p) τ (P j) g =
      ∑ i, (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : L) *
        (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).brauerCharacter p τ g := by
  have hpair := pairwise_isEmpty_equiv_ofModule' (k := k) hSnoniso
  have hcomp := hSexhaustive.exists_equiv_ofModule' (k := k)
  have hterm : ∀ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G)
      (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(P j).obj).asModule (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).asModule : ℤ) =
      TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
    intro i
    rw [TauCeti.cartanMatrix_apply]
    exact_mod_cast (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv ↥(P j).obj) _).trans
      (TauCeti.jordanHolderMultiplicity_congr (R := MonoidAlgebra k G) (M := ↥(P j).obj)
        (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj))
  have key := _root_.Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity
    p τ hpair hcomp g
    (ρ := _root_.Representation.ofModule' (k := k) (G := G) ↥(P j).obj)
    (σ := fun i ↦ _root_.Representation.ofModule' (k := k) (G := G) ↥(S i).obj)
  rw [projectiveCharacter_def, key]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← hterm i]
  push_cast
  -- The two multiplicity terms are definitionally equal: `FGModuleCat` coercion of `S i`
  -- is the module underlying `(Representation.ofModule' (S i)).asModule`.
  rfl

end ProjectiveCharacterExpansion

end TauCeti
