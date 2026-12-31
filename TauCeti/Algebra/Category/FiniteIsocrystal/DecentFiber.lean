/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.FiniteIsocrystal.Abelian
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Period
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# The decent fibre functor on finite isocrystals

For an automorphism `σ` of a field `L`, `decentFiberFunctor σ π r K` sends an isocrystal
with a block decomposition whose slope denominators divide `r` to its decent fibre over
the commutative coefficient ring `K`. It is additive. For faithfulness, supply `Fact (σ π = π)`
unless `π` is given by the algebra map from the base ring, in which case faithfulness
is automatic.

Suppose `σ` fixes `π ≠ 0` and preserves a valuation `v` with `v π ≠ 1`. If the fixed scalars
of `σ ^ r` come from `K`, the fibre inclusion exhibits the underlying space as the extension
of scalars to `L`. If `L` is faithfully flat over `K`, the functor preserves and reflects
exactness. We compare complexes in the full subcategory with their images in the ambient
abelian category of finite isocrystals.

To use the restricted `K`-action on the ambient isocrystal, enable
`attribute [local instance] moduleRestrictScalars isScalarTower_restrictScalars`.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and Définition 3.3.1.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FiniteIsocrystal

variable {E L : Type*} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {π : L} {r : ℕ}
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- The property of admitting a block decomposition with respect to `π` in which every
slope denominator divides `r`. -/
def slopeDenominatorsDvd (σ : L ≃ₐ[E] L) (π : L) (r : ℕ) :
    ObjectProperty (FiniteIsocrystal.{u} σ) :=
  fun D => ∃ S, D.frobenius.HasBlockSlopes π S ∧ ∀ q ∈ S, q.den ∣ r

theorem slopeDenominatorsDvd_iff {D : FiniteIsocrystal σ} :
    slopeDenominatorsDvd σ π r D ↔
      ∃ S, D.frobenius.HasBlockSlopes π S ∧ ∀ q ∈ S, q.den ∣ r := Iff.rfl

instance : (slopeDenominatorsDvd.{u} σ π r).IsClosedUnderIsomorphisms where
  of_iso i h := by
    obtain ⟨S, hS, hd⟩ := slopeDenominatorsDvd_iff.mp h
    obtain ⟨g, hg⟩ := isoEquivLinearEquiv i
    exact ⟨S, hS.of_linearEquiv g hg, hd⟩

/-- When `σ` fixes `π ≠ 0` and preserves a valuation with `v π ≠ 1`, one may test the
denominator condition using any given block decomposition. -/
theorem slopeDenominatorsDvd_iff_of_hasBlockSlopes (hσπ : σ π = π)
    (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    {D : FiniteIsocrystal σ} {S : Multiset ℚ} (h : D.frobenius.HasBlockSlopes π S) :
    slopeDenominatorsDvd σ π r D ↔ ∀ q ∈ S, q.den ∣ r :=
  ⟨fun ⟨_, ht, hd⟩ => ht.unique hv hπ hvπ hσπ h ▸ hd, fun hd => ⟨S, h, hd⟩⟩

variable (K : Type*) [CommRing K] [Algebra K L]

/-- Restriction of scalars on the underlying vector space, local to avoid competing
with other module structures when the coefficient ring varies. -/
local instance moduleRestrictScalars (D : FiniteIsocrystal.{u} σ) : Module K D :=
  Module.restrictScalars K L D

/-- The restricted action factors through the action of `L`. -/
local instance isScalarTower_restrictScalars (D : FiniteIsocrystal.{u} σ) : IsScalarTower K L D :=
  IsScalarTower.restrictScalars K L D

-- The functor and the fibre inclusion are exposed: the types of the monoidal structure maps of
-- the functor depend on its object map.
variable (σ π r) in
/-- Chen's decent fibre functor at period `r`. It takes the `K`-span of the vectors
satisfying `Φ ^ r x = π ^ a • x` for some integer `a`. -/
@[expose]
def decentFiberFunctor : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory ⥤ ModuleCat.{u} K where
  obj X := ModuleCat.of K (X.obj.frobenius.decentFiber K π r)
  map f := ModuleCat.ofHom (LinearMap.decentFiberMap K π r
    f.hom.hom f.hom.hom_frobenius)
  map_id _ := ModuleCat.hom_ext LinearMap.decentFiberMap_id
  map_comp f g := ModuleCat.hom_ext (LinearMap.decentFiberMap_comp _ _
    g.hom.hom_frobenius f.hom.hom_frobenius)

variable {X Y Z : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory}

@[simp]
theorem decentFiberFunctor_obj (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    (decentFiberFunctor σ π r K).obj X =
      ModuleCat.of K (X.obj.frobenius.decentFiber K π r) := (rfl)

/-- The canonical inclusion of a fibre into the underlying isocrystal. -/
@[expose] def decentFiberι (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    (decentFiberFunctor σ π r K).obj X →ₗ[K] X.obj :=
  (X.obj.frobenius.decentFiber K π r).subtype

/-- On an explicit fibre vector, the inclusion returns the underlying vector.
Simplify before rewriting the functor object in the transport. -/
@[simp↓]
theorem decentFiberι_apply (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory)
    (x : X.obj.frobenius.decentFiber K π r) :
    decentFiberι K X ((eqToHom (decentFiberFunctor_obj K X).symm).hom x) = x.val := (rfl)

theorem decentFiberι_injective (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    Function.Injective (decentFiberι K X) :=
  Submodule.injective_subtype _

@[simp]
theorem range_decentFiberι (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    LinearMap.range (decentFiberι K X) =
      X.obj.frobenius.decentFiber K π r :=
  Submodule.range_subtype _

/-- The map of fibres acts on underlying vectors by the original morphism. -/
@[simp]
theorem decentFiberι_map (f : X ⟶ Y) (x : (decentFiberFunctor σ π r K).obj X) :
    decentFiberι K Y (((decentFiberFunctor σ π r K).map f).hom x) =
      f.hom.hom (decentFiberι K X x) :=
  LinearMap.coe_decentFiberMap_apply _ f.hom.hom_frobenius x

instance : (decentFiberFunctor.{u} σ π r K).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    refine LinearMap.ext fun x => decentFiberι_injective K Y ?_
    simp only [LinearMap.add_apply, map_add, decentFiberι_map, ObjectProperty.add_hom,
      hom_add]

instance [hσπ : Fact (σ π = π)] : (decentFiberFunctor.{u} σ π r K).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨S, hS, hd⟩ := slopeDenominatorsDvd_iff.mp X.property
    obtain ⟨e, he⟩ := hS.exists_basis_iterate_of_den_dvd hσπ.out hd
    apply ObjectProperty.hom_ext
    apply FiniteIsocrystal.hom_ext
    exact LinearMap.eq_of_decentFiberMap_eq (K := K) (e := e) he
      f.hom.hom_frobenius g.hom.hom_frobenius (congrArg ModuleCat.Hom.hom h)

/-- The decent fibre functor is faithful for parameters from the base ring, since
every `E`-algebra automorphism fixes their images in `L`. -/
instance (x : E) : (decentFiberFunctor.{u} σ (algebraMap E L x) r K).Faithful := by
  have : Fact (σ (algebraMap E L x) = algebraMap E L x) := ⟨σ.commutes x⟩
  infer_instance

variable (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
  (hK : ∀ x, (σ ^ r) x = x → x ∈ Set.range (algebraMap K L))

include hσπ hv hπ hvπ hK

/-- Suppose `σ` fixes `π ≠ 0` and preserves a valuation with `v π ≠ 1`. If the fixed scalars
of `σ ^ r` come from `K`, extending scalars along the fibre inclusion recovers the underlying
vector space. -/
theorem isBaseChange_decentFiberι (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    IsBaseChange L (decentFiberι K X) := by
  obtain ⟨S, hS, hd⟩ := slopeDenominatorsDvd_iff.mp X.property
  refine (hS.isBaseChange_decentFiber_subtype_iff hσπ hv hπ hvπ ?_).mpr hd
  intro x hx
  exact hK x (by simpa only [AlgEquiv.coe_pow, RingHom.coe_coe] using hx)

/-- Under the hypotheses of `isBaseChange_decentFiberι`, if `K` acts faithfully on `L`,
the rank of the decent fibre over `K` equals the dimension of the isocrystal over `L`. -/
theorem finrank_decentFiberFunctor_obj [FaithfulSMul K L]
    (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    Module.finrank K ((decentFiberFunctor σ π r K).obj X) = Module.finrank L X.obj :=
  (isBaseChange_decentFiberι K hσπ hv hπ hvπ hK X).finrank_eq.symm

/-- Under the hypotheses of `isBaseChange_decentFiberι`, the decent fibre is finitely
generated over `K`. -/
theorem finite_decentFiberFunctor_obj (X : (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    Module.Finite K ((decentFiberFunctor σ π r K).obj X) := by
  obtain ⟨S, hS, hd⟩ := slopeDenominatorsDvd_iff.mp X.property
  obtain ⟨e, he⟩ := hS.exists_basis_iterate_of_den_dvd hσπ hd
  have h := LinearMap.decentFiber_eq_span_range (K := K) hv hπ hvπ
    (fun x hx => hK x (by simpa only [AlgEquiv.coe_pow, RingHom.coe_coe] using hx))
    (e := e) he
  rw [decentFiberFunctor_obj, h]
  exact Module.Finite.span_of_finite K (Set.finite_range e)

variable [Module.FaithfullyFlat K L]

/-- Under the hypotheses of `isBaseChange_decentFiberι`, if `L` is faithfully flat over
`K`, a pair of morphisms is exact on the decent fibres if and only if it is
exact on the underlying `L`-spaces. -/
theorem exact_decentFiberFunctor_map_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Exact ((decentFiberFunctor σ π r K).map f).hom
      ((decentFiberFunctor σ π r K).map g).hom ↔ Function.Exact f.hom.hom g.hom.hom :=
  LinearMap.exact_decentFiberMap_iff (K := K)
    (isBaseChange_decentFiberι K hσπ hv hπ hvπ hK X)
    (isBaseChange_decentFiberι K hσπ hv hπ hvπ hK Y)
    (isBaseChange_decentFiberι K hσπ hv hπ hvπ hK Z)
    _ _ f.hom.hom_frobenius g.hom.hom_frobenius

/-- **Exactness of the decent fibre functor.** Suppose `σ` fixes `π ≠ 0` and preserves a
valuation with `v π ≠ 1`. If the fixed scalars of `σ ^ r` come from `K` and `L` is faithfully
flat over `K`, a complex is exact on the decent fibres precisely when it is exact in the
ambient category of finite isocrystals. -/
theorem exact_map_decentFiberFunctor_iff
    (S : ShortComplex (slopeDenominatorsDvd.{u} σ π r).FullSubcategory) :
    (S.map (decentFiberFunctor σ π r K)).Exact ↔
      (S.map (slopeDenominatorsDvd σ π r).ι).Exact := by
  let : (forget₂ (FiniteIsocrystal.{u} σ) (ModuleCat.{u} L)).PreservesHomology := {}
  rw [← ShortComplex.exact_map_iff_of_faithful (S.map (slopeDenominatorsDvd σ π r).ι)
    (forget₂ (FiniteIsocrystal.{u} σ) (ModuleCat.{u} L)),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [ShortComplex.map_f, ShortComplex.map_g, ObjectProperty.ι_map, forget₂_map]
  exact exact_decentFiberFunctor_map_iff K hσπ hv hπ hvπ hK S.f S.g

end TauCeti.FiniteIsocrystal
