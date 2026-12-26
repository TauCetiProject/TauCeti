/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.FiniteIsocrystal.Abelian
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Period
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The decent fibre functor on finite isocrystals

Let `E` be a nonarchimedean local field, `L = Breve E` the completion of its maximal
unramified extension and `σ` the arithmetic Frobenius. For a uniformizer `π` and period `r`,
`decentFiberFunctor` sends an isocrystal with slope denominators dividing `r` to its
decent fibre over a coefficient field `K` in `L`. Take `K` to be the fixed field of `σ ^ r`.
For positive `r` this is the degree-`r` unramified extension of `E` by
`fixedFieldFrobeniusPowEquiv`.

The functor is additive and faithful. When `K` contains the fixed scalars, its canonical
inclusion into the underlying space exhibits that space as the extension of scalars to `L`.
Consequently the functor preserves and reflects exactness. We compare complexes in the
full subcategory with their images in the ambient abelian category of finite isocrystals.

To use the restricted `K`-action on the ambient isocrystal, for instance to apply
`IsBaseChange.finrank_eq` to `isBaseChange_decentFiberι`, enable
`attribute [local instance] fiberModule fiberTower` in this namespace.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and Définition 3.3.1.
-/

public section

noncomputable section

open CategoryTheory IntermediateField ValuativeRel

universe u

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} {r : ℕ}

/-- The full subcategory of isocrystals whose block slopes have denominators dividing `r`,
computed with respect to `π`. -/
def slopeDenominatorsDvd (π : 𝒪[E]) (r : ℕ) :
    ObjectProperty (FiniteIsocrystal.{u} (frobenius E)) :=
  fun D => ∃ S, D.frobenius.HasBlockSlopes (algebraMap E (Breve E) π) S ∧
    ∀ q ∈ S, q.den ∣ r

theorem slopeDenominatorsDvd_iff {D : FiniteIsocrystal (frobenius E)} :
    slopeDenominatorsDvd π r D ↔
      ∃ S, D.frobenius.HasBlockSlopes (algebraMap E (Breve E) π) S ∧
        ∀ q ∈ S, q.den ∣ r := Iff.rfl

/-- Test the denominator condition using any given block decomposition. -/
theorem slopeDenominatorsDvd_iff_of_hasBlockSlopes (hπ : Irreducible π)
    {D : FiniteIsocrystal (frobenius E)} {S : Multiset ℚ}
    (h : D.frobenius.HasBlockSlopes (algebraMap E (Breve E) π) S) :
    slopeDenominatorsDvd π r D ↔ ∀ q ∈ S, q.den ∣ r := by
  obtain ⟨_, _, hu⟩ := existsUnique_hasBlockSlopes hπ D.frobenius_injective
  exact ⟨fun ⟨_, ht, hd⟩ => ((hu _ ht).trans (hu _ h).symm) ▸ hd, fun hd => ⟨S, h, hd⟩⟩

variable (K : Type*) [Field K] [Algebra K (Breve E)]

/-- Restriction of scalars on the underlying vector space, local to avoid competing
with other module structures when the coefficient field varies. -/
local instance fiberModule (D : FiniteIsocrystal.{u} (frobenius E)) : Module K D :=
  Module.restrictScalars K (Breve E) D

/-- The restricted action factors through the action of `Breve E`. -/
local instance fiberTower (D : FiniteIsocrystal.{u} (frobenius E)) : IsScalarTower K (Breve E) D :=
  IsScalarTower.restrictScalars K (Breve E) D

/-- An isocrystal is in the domain of the period-`r` fibre functor exactly when extending
its decent fibre to `Breve E` recovers the isocrystal's underlying space. -/
theorem slopeDenominatorsDvd_iff_isBaseChange (hπ : Irreducible π)
    (hK : ∀ x, (frobenius E ^ r) x = x → x ∈ Set.range (algebraMap K (Breve E)))
    (D : FiniteIsocrystal (frobenius E)) :
    slopeDenominatorsDvd π r D ↔ IsBaseChange (Breve E)
      (D.frobenius.decentFiber K (algebraMap E (Breve E) π) r).subtype := by
  obtain ⟨S, hS, -⟩ := existsUnique_hasBlockSlopes hπ D.frobenius_injective
  rw [slopeDenominatorsDvd_iff_of_hasBlockSlopes hπ hS]
  refine (hS.isBaseChange_decentFiber_subtype_iff ((frobenius E).commutes _)
    (discreteNormalization_frobenius E) hπ.algebraMap_breve_ne_zero
    (discreteNormalization_algebraMap_ne_one_of_irreducible hπ) ?_).symm
  intro x hx
  exact hK x (by rw [AlgEquiv.coe_pow]; exact hx)

variable (π r) in
/-- Chen's decent fibre functor at period `r`. On a block of slope `a / r` it takes
the `K`-span of the vectors satisfying `Φ ^ r x = π ^ a • x` for `r > 0` and `π` a uniformizer. -/
def decentFiberFunctor : (slopeDenominatorsDvd.{u} π r).FullSubcategory ⥤ ModuleCat.{u} K where
  obj X := ModuleCat.of K (X.obj.frobenius.decentFiber K (algebraMap E (Breve E) π) r)
  map f := ModuleCat.ofHom (LinearMap.decentFiberMap K (algebraMap E (Breve E) π) r
    f.hom.hom f.hom.hom_frobenius)
  map_id _ := ModuleCat.hom_ext LinearMap.decentFiberMap_id
  map_comp f g := ModuleCat.hom_ext (LinearMap.decentFiberMap_comp _ _
    g.hom.hom_frobenius f.hom.hom_frobenius)

variable {X Y Z : (slopeDenominatorsDvd.{u} π r).FullSubcategory}

@[simp]
theorem decentFiberFunctor_obj (X : (slopeDenominatorsDvd.{u} π r).FullSubcategory) :
    (decentFiberFunctor π r K).obj X =
      ModuleCat.of K (X.obj.frobenius.decentFiber K (algebraMap E (Breve E) π) r) := (rfl)

/-- The canonical inclusion of a fibre into the underlying isocrystal. -/
def decentFiberι (X : (slopeDenominatorsDvd.{u} π r).FullSubcategory) :
    (decentFiberFunctor π r K).obj X →ₗ[K] X.obj :=
  (X.obj.frobenius.decentFiber K (algebraMap E (Breve E) π) r).subtype

theorem decentFiberι_injective (X : (slopeDenominatorsDvd.{u} π r).FullSubcategory) :
    Function.Injective (decentFiberι K X) :=
  Submodule.injective_subtype _

@[simp]
theorem range_decentFiberι (X : (slopeDenominatorsDvd.{u} π r).FullSubcategory) :
    LinearMap.range (decentFiberι K X) =
      X.obj.frobenius.decentFiber K (algebraMap E (Breve E) π) r :=
  Submodule.range_subtype _

/-- The map of fibres acts on underlying vectors by the original morphism. -/
@[simp]
theorem decentFiberι_map (f : X ⟶ Y) (x : (decentFiberFunctor π r K).obj X) :
    decentFiberι K Y (((decentFiberFunctor π r K).map f).hom x) =
      f.hom.hom (decentFiberι K X x) :=
  LinearMap.coe_decentFiberMap_apply _ f.hom.hom_frobenius x

/-- Extending scalars along the fibre inclusion recovers the underlying vector space. -/
theorem isBaseChange_decentFiberι (hπ : Irreducible π)
    (hK : ∀ x, (frobenius E ^ r) x = x → x ∈ Set.range (algebraMap K (Breve E)))
    (X : (slopeDenominatorsDvd.{u} π r).FullSubcategory) :
    IsBaseChange (Breve E) (decentFiberι K X) :=
  (slopeDenominatorsDvd_iff_isBaseChange K hπ hK X.obj).mp X.property

/-- The decent fibre is finite-dimensional over a coefficient field containing the
fixed field of the Frobenius power. -/
theorem finite_decentFiberFunctor_obj (hπ : Irreducible π)
    (hK : ∀ x, (frobenius E ^ r) x = x → x ∈ Set.range (algebraMap K (Breve E)))
    (X : (slopeDenominatorsDvd.{u} π r).FullSubcategory) :
    Module.Finite K ((decentFiberFunctor π r K).obj X) := by
  have := Module.Finite.equiv (isBaseChange_decentFiberι K hπ hK X).equiv.symm
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (Breve E)

instance : (decentFiberFunctor.{u} π r K).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    refine LinearMap.ext fun x => decentFiberι_injective K Y ?_
    simp only [LinearMap.add_apply, map_add, decentFiberι_map]
    -- Addition in the full subcategory is induced from the ambient category.
    rfl

instance : (decentFiberFunctor.{u} π r K).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨S, hS, hd⟩ := slopeDenominatorsDvd_iff.mp X.property
    obtain ⟨e, he⟩ := hS.exists_basis_iterate_of_den_dvd ((frobenius E).commutes _) hd
    apply ObjectProperty.hom_ext
    apply FiniteIsocrystal.hom_ext
    exact LinearMap.eq_of_decentFiberMap_eq (K := K) (e := e)
      (a := fun i => (i.1 : ℚ).num * (r / (i.1 : ℚ).den : ℕ)) he
      f.hom.hom_frobenius g.hom.hom_frobenius (congrArg ModuleCat.Hom.hom h)

/-- A pair of morphisms is exact on the decent fibres if and only if it is exact on the
underlying `Breve E`-spaces. -/
theorem exact_decentFiberFunctor_map_iff (hπ : Irreducible π)
    (hK : ∀ x, (frobenius E ^ r) x = x → x ∈ Set.range (algebraMap K (Breve E)))
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Exact ((decentFiberFunctor π r K).map f).hom ((decentFiberFunctor π r K).map g).hom ↔
      Function.Exact f.hom.hom g.hom.hom :=
  LinearMap.exact_decentFiberMap_iff (K := K)
    (isBaseChange_decentFiberι K hπ hK X)
    (isBaseChange_decentFiberι K hπ hK Y)
    (isBaseChange_decentFiberι K hπ hK Z)
    _ _ f.hom.hom_frobenius g.hom.hom_frobenius

/-- **Exactness over the fixed field of the Frobenius power.** A complex of isocrystals
with slope denominators dividing `r` gives an exact complex of decent fibres precisely when
it is exact in the ambient category of finite isocrystals. -/
theorem exact_map_decentFiberFunctor_iff (hπ : Irreducible π)
    (S : ShortComplex (slopeDenominatorsDvd.{u} π r).FullSubcategory) :
    (S.map (decentFiberFunctor π r (fixedField (Subgroup.zpowers (frobenius E ^ r))))).Exact ↔
      (S.map (slopeDenominatorsDvd π r).ι).Exact := by
  let : (forget₂ (FiniteIsocrystal.{u} (frobenius E))
      (ModuleCat.{u} (Breve E))).PreservesHomology := {}
  rw [← ShortComplex.exact_map_iff_of_faithful (S.map (slopeDenominatorsDvd π r).ι)
    (forget₂ (FiniteIsocrystal.{u} (frobenius E)) (ModuleCat.{u} (Breve E))),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact exact_decentFiberFunctor_map_iff (fixedField (Subgroup.zpowers (frobenius E ^ r))) hπ
    (fun x hx => ⟨⟨x, (mem_fixedField_zpowers_iff _ _).2 hx⟩, rfl⟩) S.f S.g

end TauCeti.MaxUnramifiedCompletion
