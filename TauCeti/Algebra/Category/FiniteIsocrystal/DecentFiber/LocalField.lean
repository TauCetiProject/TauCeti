/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.DecentFiber.Monoidal
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField

/-!
# The decent fibre functor over a local field

For a nonarchimedean local field `E`, Dieudonné–Manin gives a block decomposition for
every finite isocrystal over `Breve E`. This lets us characterize the domain of Chen's
decent fibre functor by scalar extension. Over the fixed field of the `r`-th power of
arithmetic Frobenius the functor preserves and reflects exactness. For positive `r` this
field is the degree-`r` unramified extension of `E` by `fixedFieldFrobeniusPowEquiv`.

For a uniformizer `π`, given as `Fact (Irreducible π)`, the block decomposition of tensor products
makes the domain of the functor a monoidal subcategory, and over the same fixed field the functor
is braided monoidal.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and Définition 3.3.1.
-/

public section

noncomputable section

open CategoryTheory IntermediateField ValuativeRel
open scoped MonoidalCategory

universe u

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} {r : ℕ}

open FiniteIsocrystal

attribute [local instance] moduleRestrictScalars isScalarTower_restrictScalars

/-- Suppose the scalars fixed by the `r`-th power of Frobenius come from `K`. An isocrystal is
in the domain of the period-`r` fibre functor exactly when extending its decent fibre to
`Breve E` recovers the underlying space. -/
theorem slopeDenominatorsDvd_iff_isBaseChange (K : Type*) [CommRing K] [Algebra K (Breve E)]
    (hπ : Irreducible π)
    (hK : ∀ x, (frobenius E ^ r) x = x → x ∈ Set.range (algebraMap K (Breve E)))
    (D : FiniteIsocrystal (frobenius E)) :
    slopeDenominatorsDvd (frobenius E) (algebraMap E (Breve E) π) r D ↔ IsBaseChange (Breve E)
      (D.frobenius.decentFiber K (algebraMap E (Breve E) π) r).subtype := by
  obtain ⟨S, hS, -⟩ := existsUnique_hasBlockSlopes hπ D.frobenius_injective
  have hσπ := (frobenius E).commutes (π : E)
  have hv := discreteNormalization_frobenius E
  have hvπ := discreteNormalization_algebraMap_ne_one_of_irreducible hπ
  rw [slopeDenominatorsDvd_iff_of_hasBlockSlopes hσπ hv hπ.algebraMap_breve_ne_zero hvπ hS]
  refine (hS.isBaseChange_decentFiber_subtype_iff hσπ hv hπ.algebraMap_breve_ne_zero hvπ ?_).symm
  intro x hx
  exact hK x (by simpa only [AlgEquiv.coe_pow, RingHom.coe_coe] using hx)

/-- **Exactness over the fixed field of the Frobenius power.** A complex of isocrystals
with slope denominators dividing `r` gives an exact complex of decent fibres precisely when
it is exact in the ambient category of finite isocrystals. -/
theorem exact_map_decentFiberFunctor_fixedField_iff (hπ : Irreducible π)
    (S : ShortComplex (slopeDenominatorsDvd.{u} (frobenius E)
      (algebraMap E (Breve E) π) r).FullSubcategory) :
    (S.map (decentFiberFunctor (frobenius E) (algebraMap E (Breve E) π) r
      (fixedField (Subgroup.zpowers (frobenius E ^ r))))).Exact ↔
      (S.map (slopeDenominatorsDvd (frobenius E) (algebraMap E (Breve E) π) r).ι).Exact := by
  let K := fixedField (Subgroup.zpowers (frobenius E ^ r))
  have : Module.Free K (Breve E) := Module.Free.of_divisionRing K (Breve E)
  -- Instance search for faithful flatness over `K` exhausts its heartbeats here, so the free
  -- module `Breve E` is shown faithfully flat through a basis.
  have : Module.FaithfullyFlat K (Breve E) :=
    .of_linearEquiv _ _ (Module.Free.chooseBasis K (Breve E)).repr
  exact exact_map_decentFiberFunctor_iff K
    ((frobenius E).commutes _) (discreteNormalization_frobenius E)
    hπ.algebraMap_breve_ne_zero (discreteNormalization_algebraMap_ne_one_of_irreducible hπ)
    (fun x hx => ⟨⟨x, (mem_fixedField_zpowers_iff _ _).2 hx⟩, rfl⟩) S

section Monoidal

/-! The monoidal structure needs the isocrystals to live in the universe of `Breve E`, as the unit
isocrystal is `Breve E` itself. -/

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} {r : ℕ}

/-- **Dieudonné–Manin makes the domain of the decent fibre functor monoidal.** For a uniformizer
`π`, the isocrystals with slope denominators dividing `r` contain the unit and are closed under
tensor products. -/
instance [Fact (Irreducible π)] :
    (slopeDenominatorsDvd (frobenius E) (algebraMap E (Breve E) π) r).IsMonoidal where
  prop_unit := slopeDenominatorsDvd_tensorUnit
  prop_tensor D D' hD hD' := by
    have hπ := (Fact.out : Irreducible π)
    obtain ⟨U, hU, -⟩ := existsUnique_hasBlockSlopes hπ (D ⊗ D').frobenius_injective
    exact slopeDenominatorsDvd_tensorObj ((frobenius E).commutes _)
      (discreteNormalization_frobenius E) hπ.algebraMap_breve_ne_zero
      (discreteNormalization_algebraMap_ne_one_of_irreducible hπ) hD hD' hU

/-- **Chen's fibre functor is a symmetric monoidal functor.** For a uniformizer `π`, the decent
fibre functor at period `r`, with values in vector spaces over the fixed field of the `r`-th power
of Frobenius, is braided monoidal, with the comparison maps `x ⊗ y ↦ x ⊗ y` and `k ↦ k • 1`. -/
instance [Fact (Irreducible π)] :
    (decentFiberFunctor (frobenius E) (algebraMap E (Breve E) π) r
      (fixedField (Subgroup.zpowers (frobenius E ^ r)))).Braided :=
  have hπ := (Fact.out : Irreducible π)
  decentFiberFunctor.braided _ ((frobenius E).commutes _) (discreteNormalization_frobenius E)
    hπ.algebraMap_breve_ne_zero (discreteNormalization_algebraMap_ne_one_of_irreducible hπ)
    (fun x hx => ⟨⟨x, (mem_fixedField_zpowers_iff _ _).2 hx⟩, rfl⟩)

end Monoidal

end TauCeti.MaxUnramifiedCompletion
