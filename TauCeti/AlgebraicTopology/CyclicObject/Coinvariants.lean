/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.Cofiber
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# The cyclic coinvariants of a precyclic object and cyclic homology

Let `X` be a precyclic object of a preadditive category, with Hochschild boundary `b`, signed cyclic
operator `T = (-1)ⁿ t` and norm `N = 1 + T + ⋯ + Tⁿ` in degree `n`. Since `b (1 - T) = (1 - T) b'`,
the cokernels of `1 - T` form a quotient of the Hochschild complex `(X, b)`, the complex of cyclic
coinvariants, or Connes' complex `C^λ(X)`.

The cyclic complex of the mixed cone of `X` is the total complex of the double complex with columns
`(X, b)` and `(X, b')` alternating, and with rows

```text
Xₙ ⟵(1 - T)— Xₙ ⟵N— Xₙ ⟵(1 - T)— Xₙ ⟵N— ⋯.
```

The quotient map onto the cokernel of `1 - T` augments the rows, and gives a chain map from the
cyclic complex to `C^λ(X)`. If `n + 1` is invertible on `Xₙ` for every `n`, for instance in a
`ℚ`-linear category, the augmented rows are contracted by `(n + 1)⁻¹` and
`(n + 1)⁻¹ ∑_{j ≤ n} ∑_{i < j} Tⁱ`. The chain map is then a homotopy equivalence, so the homology of
`C^λ(X)` is the cyclic homology of the mixed cone. For a cyclic object, the map from the cyclic
complex of the mixed complex `(X, b, B)` to `C^λ(X)` is a homotopy equivalence too, since its
composite with the comparison from the mixed cone, a split epimorphism, is one.

The hypothesis cannot be dropped. For the constant cyclic object at the field `𝔽₂`, the complex
`C^λ` is `𝔽₂` in every degree, with differentials alternating between `0` and `1`, so its homology
is `𝔽₂` in degree `0` only, whereas the cyclic homology is `𝔽₂` in every even degree.

## Main definitions

* `TauCeti.PrecyclicObject.cyclicCoinvariants`: the complex `C^λ(X)`, the cokernel of `1 - T`, with
  its quotient map `TauCeti.PrecyclicObject.cyclicCoinvariantsπ` from the Hochschild complex.
* `TauCeti.PrecyclicObject.cyclicCoinvariantsXIso`: its term of degree `n` is the cokernel of
  `1 - T` on `Xₙ`.
* `TauCeti.PrecyclicObject.cyclicCoinvariantsFunctor`: `C^λ` as a functor.
* `TauCeti.PrecyclicObject.cyclicToCoinvariants`, `TauCeti.CyclicObject.cyclicToCoinvariants`: the
  chain maps to `C^λ(X)` from the cyclic complexes of the mixed cone, and of the mixed complex of a
  cyclic object.
* `TauCeti.PrecyclicObject.cyclicHomotopyEquivCoinvariants`,
  `TauCeti.CyclicObject.cyclicHomotopyEquivCoinvariants`: these are homotopy equivalences if every
  `n + 1` is invertible on `Xₙ`. Their inverses are strict sections of the chain maps.
* `TauCeti.PrecyclicObject.cyclicHomologyIsoCoinvariants`,
  `TauCeti.CyclicObject.cyclicHomologyIsoCoinvariants`: the isomorphisms on homology.

## Main results

* `TauCeti.PrecyclicObject.cyclicToCoinvariants_naturality`,
  `TauCeti.CyclicObject.cyclicToCoinvariants_naturality`: the chain maps are natural.
* `TauCeti.CyclicObject.homologyMap_toCyclic_comp_cyclicHomologyIsoCoinvariants_hom`: on homology,
  the quotient map from the Hochschild complex is the map `I` of Connes' `SBI` sequence.
* `TauCeti.CyclicObject.isUnit_natCast_succ_end`: for a cyclic module `X` over a `ℚ`-algebra,
  `n + 1` is invertible on `Xₙ`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565-591, §1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.1.
-/

public section

open CategoryTheory Limits HomologicalComplex homotopyCofiber
open ComplexShape (embeddingDownNatDownInt_f)

namespace TauCeti

universe v u

local notation "e" => ComplexShape.embeddingDownNatDownInt

namespace PrecyclicObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C] (X : PrecyclicObject C)

/-! ### The complex of cyclic coinvariants -/

section Coinvariants

instance : HasCokernel X.oneSubCyclicOperatorHom :=
  hasCokernel_of_hasCokernel_f _

instance (n : ℕ) : PreservesColimit (parallelPair X.oneSubCyclicOperatorHom 0) (eval C _ n) :=
  eval_preservesColimit_of_hasCokernel_f _ n

/-- The complex of cyclic coinvariants of a precyclic object, or Connes' complex `C^λ(X)`: the
quotient of the Hochschild complex `(X, b)` by the image of `1 - T`. Its universal property is that
of `cokernel`. -/
noncomputable abbrev cyclicCoinvariants : ChainComplex C ℕ :=
  cokernel X.oneSubCyclicOperatorHom

/-- The quotient map from the Hochschild complex to the complex of cyclic coinvariants. -/
noncomputable abbrev cyclicCoinvariantsπ : X.hochschildComplex ⟶ X.cyclicCoinvariants :=
  cokernel.π X.oneSubCyclicOperatorHom

/-- In degree `n`, the cyclic coinvariants are the cokernel of `1 - T` on `Xₙ`. -/
noncomputable def cyclicCoinvariantsXIso (n : ℕ) :
    X.cyclicCoinvariants.X n ≅ cokernel (1 - X.cyclicOperator n).asHom :=
  PreservesCokernel.iso (eval C _ n) X.oneSubCyclicOperatorHom ≪≫
    cokernelIsoOfEq (X.oneSubCyclicOperatorHom_f n)

/-- In each degree, `cyclicCoinvariantsπ` is the projection onto the cokernel of `1 - T`. -/
@[reassoc (attr := simp)]
lemma cyclicCoinvariantsπ_f_comp_cyclicCoinvariantsXIso_hom (n : ℕ) :
    X.cyclicCoinvariantsπ.f n ≫ (X.cyclicCoinvariantsXIso n).hom =
      cokernel.π (1 - X.cyclicOperator n).asHom := by
  -- The value of `eval C _ n` on a chain map is by definition its component of degree `n`.
  have h : X.cyclicCoinvariantsπ.f n ≫
      (PreservesCokernel.iso (eval C _ n) X.oneSubCyclicOperatorHom).hom = cokernel.π _ :=
    PreservesCokernel.π_iso_hom (eval C _ n) X.oneSubCyclicOperatorHom
  rw [cyclicCoinvariantsXIso, Iso.trans_hom, reassoc_of% h]
  exact π_comp_cokernelIsoOfEq_hom _

@[reassoc]
lemma cokernel_π_comp_cyclicCoinvariantsXIso_inv (n : ℕ) :
    cokernel.π (1 - X.cyclicOperator n).asHom ≫ (X.cyclicCoinvariantsXIso n).inv =
      X.cyclicCoinvariantsπ.f n := by
  rw [Iso.comp_inv_eq, cyclicCoinvariantsπ_f_comp_cyclicCoinvariantsXIso_hom]

/-- The signed cyclic operator acts trivially on the cyclic coinvariants. -/
@[reassoc (attr := simp)]
lemma cyclicOperator_asHom_comp_cyclicCoinvariantsπ_f (n : ℕ) :
    (X.cyclicOperator n).asHom ≫ X.cyclicCoinvariantsπ.f n = X.cyclicCoinvariantsπ.f n := by
  have h : (1 - X.cyclicOperator n).asHom ≫ X.cyclicCoinvariantsπ.f n = 0 := by
    rw [← oneSubCyclicOperatorHom_f, ← comp_f, cokernel.condition, zero_f]
  rw [End.sub_asHom, End.one_asHom, Preadditive.sub_comp, sub_eq_zero] at h
  -- The terms of the Hochschild complex are those of `X` by definition.
  exact h.symm.trans (Category.id_comp _)

instance (n : ℕ) : Epi (X.cyclicCoinvariantsπ.f n) := by
  rw [← cokernel_π_comp_cyclicCoinvariantsXIso_inv]
  infer_instance

variable {X} {Y Z : PrecyclicObject C}

/-- The map of cyclic coinvariants induced by a morphism of precyclic objects. -/
noncomputable abbrev cyclicCoinvariantsMap (f : X ⟶ Y) :
    X.cyclicCoinvariants ⟶ Y.cyclicCoinvariants :=
  cokernel.map _ _ (barComplexMap f) (hochschildComplexMap f)
    (barComplexMap_comp_oneSubCyclicOperatorHom f)

variable (C) in
/-- The complex of cyclic coinvariants as a functor. -/
@[expose, simps]
noncomputable def cyclicCoinvariantsFunctor : PrecyclicObject C ⥤ ChainComplex C ℕ where
  obj X := X.cyclicCoinvariants
  map f := cyclicCoinvariantsMap f
  map_id X := (cancel_epi X.cyclicCoinvariantsπ).1 (by simp)
  map_comp {X _ _} f g :=
    (cancel_epi X.cyclicCoinvariantsπ).1 (by simp [hochschildComplexMap_comp])

end Coinvariants

/-! ### The comparison with cyclic homology -/

section Comparison

variable (X : PrecyclicObject C) [HasZeroObject C]

/-- After extension by zero to negative degrees, the quotient map onto the cyclic coinvariants still
kills the image of `1 - T`. -/
lemma extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ :
    extendMap X.oneSubCyclicOperatorHom e ≫ extendMap X.cyclicCoinvariantsπ e = 0 := by
  rw [← extendMap_comp, cokernel.condition, extendMap_zero]

variable [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C]

/-- The chain map from the cyclic complex of the mixed cone to the complex of cyclic coinvariants,
induced by the quotient map from the Hochschild complex. -/
noncomputable def cyclicToCoinvariants : X.mixedCone.cyclic ⟶ X.cyclicCoinvariants.extend e :=
  MixedComplex.cyclicCofiberDesc _ _
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ

/-- In each degree, `cyclicToCoinvariants` is the projection onto the `u ^ 0`-column followed by the
map out of the mapping cone induced by the quotient map. -/
lemma cyclicToCoinvariants_f (n : ℤ) :
    X.cyclicToCoinvariants.f n = MixedComplex.cyclicπZero _ n ≫
      (homotopyCofiber.desc _ (extendMap X.cyclicCoinvariantsπ e) (.ofEq
        X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ)).f n :=
  MixedComplex.cyclicCofiberDesc_f ..

/-- On the `u ^ 0`-column, `cyclicToCoinvariants` is the map out of the mapping cone induced by the
quotient map. -/
@[reassoc (attr := simp)]
lemma toCyclic_cyclicToCoinvariants :
    MixedComplex.toCyclic _ ≫ X.cyclicToCoinvariants =
      homotopyCofiber.desc _ (extendMap X.cyclicCoinvariantsπ e) (.ofEq
        X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ) :=
  MixedComplex.toCyclic_cyclicCofiberDesc ..

variable {X} in
/-- The map from the cyclic complex of the mixed cone to the cyclic coinvariants is natural. -/
@[reassoc]
lemma cyclicToCoinvariants_naturality {Y : PrecyclicObject C} (f : X ⟶ Y) :
    MixedComplex.cyclicMap (mixedConeMap f) ≫ Y.cyclicToCoinvariants =
      X.cyclicToCoinvariants ≫ extendMap (cyclicCoinvariantsMap f) e := by
  rw [cyclicToCoinvariants, cyclicToCoinvariants, MixedComplex.cyclicCofiberDesc_comp,
    mixedConeMap_def]
  refine (MixedComplex.cyclicMap_cofiberMap_cyclicCofiberDesc
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom
    X.extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom
    Y.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ ..).trans ?_
  congr 1
  rw [← extendMap_comp, ← extendMap_comp, cokernel.π_desc]

/-! ### The contraction of the rows -/

section Contraction

variable (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.obj n)))

/-- The inverse of `n + 1` on `Xₙ`. -/
private noncomputable def invSucc (n : ℕ) : End (X.obj n) := ↑(hX n).unit⁻¹

section Row

omit [HasCokernels C] [HasZeroObject C] [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C]

private lemma invSucc_mul (n : ℕ) : X.invSucc hX n * (n + 1 : ℕ) = 1 := (hX n).val_inv_mul

private lemma invSucc_commute (n : ℕ) (x : End (X.obj n)) : Commute (X.invSucc hX n) x :=
  Commute.units_inv_left (Nat.cast_commute (n + 1) x)

/-- The scaled sum `(n + 1)⁻¹ ∑_{j ≤ n} ∑_{i < j} Tⁱ`, the contraction from `(X, b)` to
`(X, b')`. -/
private noncomputable def rowSum (n : ℕ) : End (X.obj n) :=
  X.invSucc hX n * ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range j, X.cyclicOperator n ^ i

/-- The contraction identity at the terms between `1 - T` and `N`. -/
private lemma rowSum_mul (n : ℕ) :
    X.rowSum hX n * (1 - X.cyclicOperator n) + X.cyclicNorm n * X.invSucc hX n = 1 := by
  rw [rowSum, mul_assoc, sum_geom_sum_mul_one_sub, ← cyclicNorm_def, mul_sub, invSucc_mul,
    (X.invSucc_commute hX n _).eq, sub_add_cancel]

/-- The contraction identity at the terms between `N` and `1 - T`. -/
private lemma mul_rowSum (n : ℕ) :
    (1 - X.cyclicOperator n) * X.rowSum hX n + X.invSucc hX n * X.cyclicNorm n = 1 := by
  rw [rowSum, ← (X.invSucc_commute hX n _).left_comm, one_sub_mul_sum_geom_sum, ← cyclicNorm_def,
    mul_sub, invSucc_mul, sub_add_cancel]

end Row

/-- The section `(n + 1)⁻¹ N` of the quotient map onto the cyclic coinvariants. -/
private noncomputable def coinvariantsSection (n : ℕ) :
    X.cyclicCoinvariants.X n ⟶ X.hochschildComplex.X n :=
  (X.cyclicCoinvariantsXIso n).hom ≫ cokernel.desc _ (X.invSucc hX n * X.cyclicNorm n).asHom (by
    rw [← End.mul_asHom, mul_assoc, cyclicNorm_mul_one_sub_cyclicOperator, mul_zero,
      End.zero_asHom])

omit [HasZeroObject C] [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C] in
@[reassoc]
private lemma π_coinvariantsSection (n : ℕ) :
    X.cyclicCoinvariantsπ.f n ≫ X.coinvariantsSection hX n =
      (X.invSucc hX n * X.cyclicNorm n).asHom := by
  rw [coinvariantsSection, cyclicCoinvariantsπ_f_comp_cyclicCoinvariantsXIso_hom_assoc,
    cokernel.π_desc]

omit [HasZeroObject C] [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C] in
private lemma coinvariantsSection_π (n : ℕ) :
    X.coinvariantsSection hX n ≫ X.cyclicCoinvariantsπ.f n = 𝟙 _ := by
  rw [← cancel_epi (X.cyclicCoinvariantsπ.f n), π_coinvariantsSection_assoc,
    eq_sub_of_add_eq' (X.mul_rowSum hX n), End.sub_asHom, End.mul_asHom, Preadditive.sub_comp,
    Category.assoc, End.sub_asHom, Preadditive.sub_comp,
    cyclicOperator_asHom_comp_cyclicCoinvariantsπ_f]
  simp

end Contraction

/-- **Cyclic homology is computed by the cyclic coinvariants when the integers are invertible.** If
`n + 1` is invertible on `Xₙ` for every `n`, the chain map from the cyclic complex of the mixed cone
of `X` to the complex of cyclic coinvariants is a homotopy equivalence. In a category linear over a
field of characteristic zero the hypothesis is `TauCeti.isUnit_natCast_of_ne_zero`. For cyclic
modules over a `ℚ`-algebra it is `TauCeti.CyclicObject.isUnit_natCast_succ_end`. -/
noncomputable def cyclicHomotopyEquivCoinvariants
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.obj n))) :
    HomotopyEquiv X.mixedCone.cyclic (X.cyclicCoinvariants.extend e) :=
  MixedComplex.cyclicCofiberHomotopyEquiv
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom
    X.extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom
    (α := extendFamily (K := X.hochschildComplex) (L := X.barComplex) e
      fun n ↦ (X.rowSum hX n).asHom)
    (β := extendFamily (K := X.barComplex) (L := X.hochschildComplex) e
      fun n ↦ (X.invSucc hX n).asHom)
    (fun i ↦ by
      have h (n : ℕ) := congr(($(X.rowSum_mul hX n)).asHom)
      simp only [End.add_asHom, End.mul_asHom, End.one_asHom] at h
      simp only [← extendFamily_f, ← extendFamily_comp, ← extendFamily_add,
        oneSubCyclicOperatorHom_f, cyclicNormHom_f, h]
      exact extendFamily_id e i)
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ
    (σ := extendFamily e (X.coinvariantsSection hX))
    (fun i ↦ by
      have h (n : ℕ) := congr(($(X.mul_rowSum hX n)).asHom)
      simp only [End.add_asHom, End.mul_asHom, End.one_asHom] at h
      simp only [← extendFamily_f, ← extendFamily_comp, ← extendFamily_add,
        oneSubCyclicOperatorHom_f, π_coinvariantsSection, End.mul_asHom, h]
      exact extendFamily_id e i)
    (fun i ↦ by
      simp only [← extendFamily_f, ← extendFamily_comp, π_coinvariantsSection, cyclicNormHom_f,
        End.mul_asHom])
    (fun _ ↦ isZero_extend_embeddingDownNatDownInt_X _)
    (fun i ↦ by
      simp only [← extendFamily_f, ← extendFamily_comp, coinvariantsSection_π]
      exact extendFamily_id e i)

/-- The homotopy equivalence is given by the comparison map `cyclicToCoinvariants`. -/
@[simp]
lemma cyclicHomotopyEquivCoinvariants_hom
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.obj n))) :
    (X.cyclicHomotopyEquivCoinvariants hX).hom = X.cyclicToCoinvariants :=
  MixedComplex.cyclicCofiberHomotopyEquiv_hom ..

/-- The inverse of the homotopy equivalence is a section of `cyclicToCoinvariants`, and not only up
to homotopy. -/
@[reassoc (attr := simp)]
lemma cyclicHomotopyEquivCoinvariants_inv_comp
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.obj n))) :
    (X.cyclicHomotopyEquivCoinvariants hX).inv ≫ X.cyclicToCoinvariants = 𝟙 _ :=
  MixedComplex.cyclicCofiberHomotopyEquiv_inv_comp ..

section Homology

variable [CategoryWithHomology C] (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.obj n)))

/-- If `n + 1` is invertible on `Xₙ` for every `n`, the cyclic homology of the mixed cone of `X` is
the homology of the complex of cyclic coinvariants. -/
noncomputable def cyclicHomologyIsoCoinvariants (n : ℕ) :
    X.mixedCone.cyclic.homology n ≅ X.cyclicCoinvariants.homology n :=
  (X.cyclicHomotopyEquivCoinvariants hX).toHomologyIso n ≪≫
    X.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)

/-- The isomorphism on homology is induced by `cyclicToCoinvariants`. -/
lemma cyclicHomologyIsoCoinvariants_hom (n : ℕ) :
    (X.cyclicHomologyIsoCoinvariants hX n).hom = homologyMap X.cyclicToCoinvariants n ≫
      (X.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)).hom := by
  rw [cyclicHomologyIsoCoinvariants, Iso.trans_hom, HomotopyEquiv.toHomologyIso_hom,
    cyclicHomotopyEquivCoinvariants_hom]

/-- The inverse of the isomorphism on homology is induced by the inverse of
`cyclicHomotopyEquivCoinvariants`. -/
lemma cyclicHomologyIsoCoinvariants_inv (n : ℕ) :
    (X.cyclicHomologyIsoCoinvariants hX n).inv =
      (X.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)).inv ≫
        homologyMap (X.cyclicHomotopyEquivCoinvariants hX).inv n := by
  rw [cyclicHomologyIsoCoinvariants, Iso.trans_inv, HomotopyEquiv.toHomologyIso_inv]

variable {X} in
/-- The isomorphism between cyclic homology and the homology of the cyclic coinvariants is
natural. -/
@[reassoc]
lemma cyclicHomologyIsoCoinvariants_naturality {Y : PrecyclicObject C}
    (hY : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (Y.obj n))) (f : X ⟶ Y) (n : ℕ) :
    homologyMap (MixedComplex.cyclicMap (mixedConeMap f)) n ≫
        (Y.cyclicHomologyIsoCoinvariants hY n).hom =
      (X.cyclicHomologyIsoCoinvariants hX n).hom ≫ homologyMap (cyclicCoinvariantsMap f) n := by
  rw [cyclicHomologyIsoCoinvariants_hom, cyclicHomologyIsoCoinvariants_hom,
    ← homologyMap_comp_assoc, cyclicToCoinvariants_naturality, homologyMap_comp_assoc,
    Category.assoc, extendHomologyIso_hom_naturality]

end Homology

end Comparison

end PrecyclicObject

namespace CyclicObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C] [HasZeroObject C]
  [HasCoproductsOfShape ℕ C] (X : CyclicObject C)

/-- The chain map from the cyclic complex of the mixed complex `(X, b, B)` of a cyclic object to the
complex of cyclic coinvariants. The quotient map from `(X, b)` extends to it because it vanishes on
the image of `B = (1 - T) s N`. -/
noncomputable def cyclicToCoinvariants :
    X.mixedComplex.cyclic ⟶ X.toPrecyclic.cyclicCoinvariants.extend e :=
  X.mixedComplex.cyclicDescOfB (extendMap X.toPrecyclic.cyclicCoinvariantsπ e) fun i j ↦ by
    have h := congr($(X.toPrecyclic
      |>.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ).f j)
    rw [comp_f, zero_f] at h
    simp [mixedComplex, h]

/-- In each degree, `cyclicToCoinvariants` is the projection onto the `u ^ 0`-column followed by the
quotient map. -/
lemma cyclicToCoinvariants_f (n : ℤ) :
    X.cyclicToCoinvariants.f n = MixedComplex.cyclicπZero _ n ≫
      (extendMap X.toPrecyclic.cyclicCoinvariantsπ e).f n :=
  MixedComplex.cyclicDescOfB_f ..

/-- On the `u ^ 0`-column, `cyclicToCoinvariants` is the quotient map. -/
@[reassoc (attr := simp)]
lemma toCyclic_cyclicToCoinvariants :
    MixedComplex.toCyclic _ ≫ X.cyclicToCoinvariants =
      extendMap X.toPrecyclic.cyclicCoinvariantsπ e :=
  MixedComplex.toCyclic_cyclicDescOfB ..

variable {X} in
/-- The map from the cyclic complex of a cyclic object to the cyclic coinvariants is natural. -/
@[reassoc]
lemma cyclicToCoinvariants_naturality {Y : CyclicObject C} (f : X ⟶ Y) :
    MixedComplex.cyclicMap (mixedComplexMap f) ≫ Y.cyclicToCoinvariants =
      X.cyclicToCoinvariants ≫
        extendMap (PrecyclicObject.cyclicCoinvariantsMap (toPrecyclicMap f)) e := by
  rw [cyclicToCoinvariants, cyclicToCoinvariants, MixedComplex.cyclicMap_cyclicDescOfB,
    MixedComplex.cyclicDescOfB_comp]
  congr 1
  rw [mixedComplexMap_hom, ← extendMap_comp, ← extendMap_comp,
    cokernel.π_desc]

/-- The comparison from the mixed cone to the mixed complex of a cyclic object is compatible with
the maps from their cyclic complexes to the cyclic coinvariants. -/
@[reassoc]
lemma cyclicMap_mixedConeComparison_cyclicToCoinvariants [HasBinaryBiproducts C] :
    MixedComplex.cyclicMap X.mixedConeComparison ≫ X.cyclicToCoinvariants =
      X.toPrecyclic.cyclicToCoinvariants := by
  rw [mixedConeComparison_def]
  exact MixedComplex.cyclicMap_cofiberToOfContraction_cyclicDescOfB ..

/-- **Cyclic homology of a cyclic object, when the integers are invertible.** If `n + 1` is
invertible on `Xₙ` for every `n`, the chain map from the cyclic complex of the mixed complex
`(X, b, B)` to the complex of cyclic coinvariants is a homotopy equivalence. -/
noncomputable def cyclicHomotopyEquivCoinvariants
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n))) :
    HomotopyEquiv X.mixedComplex.cyclic (X.toPrecyclic.cyclicCoinvariants.extend e) :=
  -- The mixed cone needs binary biproducts, which follow from coproducts indexed by `ℕ`.
  haveI : HasBinaryCoproducts C :=
    hasCoproductsOfShape_of_injective (J := ℕ) (f := fun j : WalkingPair ↦ j.casesOn 0 1) (by
      rintro (_ | _) (_ | _) h <;> simp_all)
  haveI : HasBinaryBiproducts C := .of_hasBinaryCoproducts
  haveI : IsSplitEpi (MixedComplex.cyclicMap X.mixedConeComparison) := by
    rw [mixedConeComparison_def]
    exact MixedComplex.isSplitEpi_cyclicMap_cofiberToOfContraction ..
  -- `cyclicToCoinvariants` is a retract of its composite with the comparison from the mixed cone.
  (X.toPrecyclic.cyclicHomotopyEquivCoinvariants hX).ofHomotopyRetract X.cyclicToCoinvariants
    (jK := MixedComplex.cyclicMap X.mixedConeComparison)
    (rK := section_ (MixedComplex.cyclicMap X.mixedConeComparison)) (jL := 𝟙 _) (rL := 𝟙 _)
    (.ofEq (by simp)) (.ofEq (by simp))
    (.ofEq (by simp [cyclicMap_mixedConeComparison_cyclicToCoinvariants]))
    (.ofEq (by simp [← cyclicMap_mixedConeComparison_cyclicToCoinvariants]))

/-- The homotopy equivalence is given by the comparison map `cyclicToCoinvariants`. -/
@[simp]
lemma cyclicHomotopyEquivCoinvariants_hom
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n))) :
    (X.cyclicHomotopyEquivCoinvariants hX).hom = X.cyclicToCoinvariants := by
  simp only [cyclicHomotopyEquivCoinvariants, HomotopyEquiv.ofHomotopyRetract_hom]

/-- The inverse of the homotopy equivalence is the inverse for the mixed cone followed by the
comparison from the mixed cone to the mixed complex `(X, b, B)`. -/
lemma cyclicHomotopyEquivCoinvariants_inv [HasBinaryBiproducts C]
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n))) :
    (X.cyclicHomotopyEquivCoinvariants hX).inv =
      (X.toPrecyclic.cyclicHomotopyEquivCoinvariants hX).inv ≫
        MixedComplex.cyclicMap X.mixedConeComparison := by
  simp only [cyclicHomotopyEquivCoinvariants, HomotopyEquiv.ofHomotopyRetract_inv, Category.id_comp]

/-- The inverse of the homotopy equivalence is a section of `cyclicToCoinvariants`, and not only up
to homotopy. -/
@[reassoc (attr := simp)]
lemma cyclicHomotopyEquivCoinvariants_inv_comp
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n))) :
    (X.cyclicHomotopyEquivCoinvariants hX).inv ≫ X.cyclicToCoinvariants = 𝟙 _ := by
  simp [cyclicHomotopyEquivCoinvariants, cyclicMap_mixedConeComparison_cyclicToCoinvariants]

section Homology

variable [CategoryWithHomology C]
  (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n)))

/-- If `n + 1` is invertible on `Xₙ` for every `n`, the cyclic homology of the mixed complex
`(X, b, B)` of a cyclic object is the homology of the complex of cyclic coinvariants. -/
noncomputable def cyclicHomologyIsoCoinvariants (n : ℕ) :
    X.mixedComplex.cyclic.homology n ≅ X.toPrecyclic.cyclicCoinvariants.homology n :=
  (X.cyclicHomotopyEquivCoinvariants hX).toHomologyIso n ≪≫
    X.toPrecyclic.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)

/-- The isomorphism on homology is induced by `cyclicToCoinvariants`. -/
lemma cyclicHomologyIsoCoinvariants_hom (n : ℕ) :
    (X.cyclicHomologyIsoCoinvariants hX n).hom = homologyMap X.cyclicToCoinvariants n ≫
      (X.toPrecyclic.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)).hom := by
  rw [cyclicHomologyIsoCoinvariants, Iso.trans_hom, HomotopyEquiv.toHomologyIso_hom,
    cyclicHomotopyEquivCoinvariants_hom]

/-- The inverse of the isomorphism on homology is induced by the inverse of
`cyclicHomotopyEquivCoinvariants`. -/
lemma cyclicHomologyIsoCoinvariants_inv (n : ℕ) :
    (X.cyclicHomologyIsoCoinvariants hX n).inv =
      (X.toPrecyclic.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)).inv ≫
        homologyMap (X.cyclicHomotopyEquivCoinvariants hX).inv n := by
  rw [cyclicHomologyIsoCoinvariants, Iso.trans_inv, HomotopyEquiv.toHomologyIso_inv]

/-- Under the isomorphism of cyclic homology with the homology of the cyclic coinvariants, the map
`I : HHₙ ⟶ HCₙ` of Connes' `SBI` sequence is induced by the quotient map from the Hochschild
complex. -/
@[reassoc]
lemma homologyMap_toCyclic_comp_cyclicHomologyIsoCoinvariants_hom (n : ℕ) :
    homologyMap X.mixedComplex.toCyclic n ≫ (X.cyclicHomologyIsoCoinvariants hX n).hom =
      (X.mixedComplexHomologyIso n).hom ≫
        homologyMap (X.hochschildComplexIso.inv ≫ X.toPrecyclic.cyclicCoinvariantsπ) n := by
  rw [cyclicHomologyIsoCoinvariants_hom, ← homologyMap_comp_assoc, toCyclic_cyclicToCoinvariants,
    mixedComplexHomologyIso_hom, Category.assoc, ← homologyMap_comp, Iso.hom_inv_id_assoc]
  -- The complex underlying `mixedComplex` is by definition `hochschildComplex.extend e`.
  exact extendHomologyIso_hom_naturality _ _ _

variable {X} in
/-- The isomorphism between cyclic homology and the homology of the cyclic coinvariants is
natural. -/
@[reassoc]
lemma cyclicHomologyIsoCoinvariants_naturality {Y : CyclicObject C}
    (hY : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (Y.toPrecyclic.obj n))) (f : X ⟶ Y) (n : ℕ) :
    homologyMap (MixedComplex.cyclicMap (mixedComplexMap f)) n ≫
        (Y.cyclicHomologyIsoCoinvariants hY n).hom =
      (X.cyclicHomologyIsoCoinvariants hX n).hom ≫
        homologyMap (PrecyclicObject.cyclicCoinvariantsMap (toPrecyclicMap f)) n := by
  rw [cyclicHomologyIsoCoinvariants_hom, cyclicHomologyIsoCoinvariants_hom,
    ← homologyMap_comp_assoc, cyclicToCoinvariants_naturality, homologyMap_comp_assoc,
    Category.assoc, extendHomologyIso_hom_naturality]

end Homology

section ModuleCat

/-- For a cyclic module `X` over a `ℚ`-algebra, `n + 1` is invertible on `Xₙ`. This is the
hypothesis of `cyclicHomologyIsoCoinvariants`. -/
theorem isUnit_natCast_succ_end {R : Type*} [Ring R] [Algebra ℚ R] (X : CyclicObject (ModuleCat R))
    (n : ℕ) : IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n)) :=
  open scoped ModuleCat.Algebra in isUnit_natCast_of_ne_zero ℚ n.succ_ne_zero

end ModuleCat

end CyclicObject

end TauCeti
