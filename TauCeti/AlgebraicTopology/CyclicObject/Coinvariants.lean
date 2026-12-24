/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.Cofiber
public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.QuasiIso
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
import TauCeti.Algebra.Ring.GeomSum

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
`C^λ(X)` is the cyclic homology of the mixed cone. For a cyclic object it is also the cyclic
homology of the mixed complex `(X, b, B)`.

The hypothesis cannot be dropped. For the constant cyclic object at the field `𝔽₂`, the complex
`C^λ` is `𝔽₂` in every degree, with differentials alternating between `0` and `1`, so its homology
is `𝔽₂` in degree `0` only, whereas the cyclic homology is `𝔽₂` in every even degree.

## Main definitions

* `TauCeti.PrecyclicObject.cyclicCoinvariants`: the complex `C^λ(X)`, with its quotient map
  `TauCeti.PrecyclicObject.cyclicCoinvariantsπ` from the Hochschild complex.
* `TauCeti.PrecyclicObject.cyclicCoinvariantsDesc`: its universal property.
* `TauCeti.PrecyclicObject.cyclicCoinvariantsFunctor`: `C^λ` as a functor.
* `TauCeti.PrecyclicObject.cyclicToCoinvariants`, `TauCeti.CyclicObject.cyclicToCoinvariants`: the
  chain maps to `C^λ(X)` from the cyclic complexes of the mixed cone, and of the mixed complex of a
  cyclic object.
* `TauCeti.PrecyclicObject.cyclicHomotopyEquivCoinvariants`: the first of these is a homotopy
  equivalence if every `n + 1` is invertible on `Xₙ`.
* `TauCeti.PrecyclicObject.cyclicHomologyIsoCoinvariants`,
  `TauCeti.CyclicObject.cyclicHomologyIsoCoinvariants`: the isomorphisms on homology.

## Main results

* `TauCeti.CyclicObject.quasiIso_cyclicToCoinvariants`: for a cyclic object of an abelian category
  with countable coproducts, the map from the cyclic complex of `(X, b, B)` is a
  quasi-isomorphism, under the same hypothesis.
* `TauCeti.PrecyclicObject.cyclicToCoinvariants_naturality`,
  `TauCeti.CyclicObject.cyclicToCoinvariants_naturality`: the chain maps are natural.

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

/-- The complex of cyclic coinvariants of a precyclic object, or Connes' complex `C^λ(X)`: the
quotient of the Hochschild complex `(X, b)` by the image of `1 - T`. -/
-- The body is exposed so that its terms compute.
@[expose, implicit_reducible]
noncomputable def cyclicCoinvariants : ChainComplex C ℕ :=
  ChainComplex.of (fun n ↦ cokernel (1 - X.cyclicOperator n).asHom)
    (fun n ↦ cokernel.map _ _ (X.barBoundary n) (X.hochschildBoundary n)
      (X.one_sub_cyclicOperator_comp_hochschildBoundary n).symm)
    fun n ↦ by
      ext
      simp

/-- In degree `n`, the cyclic coinvariants are the cokernel of `1 - T` on `Xₙ`. -/
@[simp]
lemma cyclicCoinvariants_X (n : ℕ) :
    X.cyclicCoinvariants.X n = cokernel (1 - X.cyclicOperator n).asHom := rfl

/-- The quotient map from the Hochschild complex to the complex of cyclic coinvariants. -/
noncomputable def cyclicCoinvariantsπ : X.hochschildComplex ⟶ X.cyclicCoinvariants where
  f n := cokernel.π (1 - X.cyclicOperator n).asHom
  comm' := by
    rintro _ n rfl
    simp [cyclicCoinvariants]

/-- In each degree, `cyclicCoinvariantsπ` is the projection onto the cokernel of `1 - T`. -/
@[simp]
lemma cyclicCoinvariantsπ_f (n : ℕ) :
    X.cyclicCoinvariantsπ.f n = cokernel.π (1 - X.cyclicOperator n).asHom := (rfl)

/-- The differential of the cyclic coinvariants is induced by the Hochschild boundary `b`. -/
@[reassoc]
lemma cokernelπ_cyclicCoinvariants_d (n : ℕ) :
    cokernel.π (1 - X.cyclicOperator (n + 1)).asHom ≫ X.cyclicCoinvariants.d (n + 1) n =
      X.hochschildBoundary n ≫ cokernel.π (1 - X.cyclicOperator n).asHom := by
  simpa only [cyclicCoinvariantsπ_f, hochschildComplex_d] using
    X.cyclicCoinvariantsπ.comm (n + 1) n

/-- The quotient map onto the cyclic coinvariants kills the image of `1 - T`. -/
@[reassoc (attr := simp)]
lemma oneSubCyclicOperatorHom_comp_cyclicCoinvariantsπ :
    X.oneSubCyclicOperatorHom ≫ X.cyclicCoinvariantsπ = 0 := by
  ext n
  rw [comp_f, cyclicCoinvariantsπ_f, oneSubCyclicOperatorHom_f, cokernel.condition, zero_f]

instance : Epi X.cyclicCoinvariantsπ :=
  haveI (n : ℕ) : Epi (X.cyclicCoinvariantsπ.f n) := by
    rw [cyclicCoinvariantsπ_f]; infer_instance
  epi_of_epi_f _ inferInstance

variable {X} in
/-- The universal property of the cyclic coinvariants: a chain map out of the Hochschild complex
which vanishes on the image of `1 - T` factors through them. -/
noncomputable def cyclicCoinvariantsDesc {K : ChainComplex C ℕ} (f : X.hochschildComplex ⟶ K)
    (hf : X.oneSubCyclicOperatorHom ≫ f = 0) : X.cyclicCoinvariants ⟶ K where
  f n := cokernel.desc _ (f.f n) (by simpa using congr($(hf).f n))
  comm' := by
    rintro _ n rfl
    refine (cancel_epi (cokernel.π _)).1 ?_
    rw [cokernel.π_desc_assoc, cokernelπ_cyclicCoinvariants_d_assoc, cokernel.π_desc, f.comm,
      hochschildComplex_d]

/-- `cyclicCoinvariantsDesc f` is the factorization of `f` through the quotient map. -/
@[reassoc (attr := simp)]
lemma cyclicCoinvariantsπ_desc {K : ChainComplex C ℕ} (f : X.hochschildComplex ⟶ K)
    (hf : X.oneSubCyclicOperatorHom ≫ f = 0) :
    X.cyclicCoinvariantsπ ≫ cyclicCoinvariantsDesc f hf = f := by
  ext n
  exact cokernel.π_desc _ _ _

variable {X} {Y Z : PrecyclicObject C}

/-- The map of cyclic coinvariants induced by a morphism of precyclic objects. -/
noncomputable def cyclicCoinvariantsMap (f : X ⟶ Y) : X.cyclicCoinvariants ⟶ Y.cyclicCoinvariants :=
  cyclicCoinvariantsDesc (hochschildComplexMap f ≫ Y.cyclicCoinvariantsπ) (by
    rw [← barComplexMap_comp_oneSubCyclicOperatorHom_assoc,
      oneSubCyclicOperatorHom_comp_cyclicCoinvariantsπ, comp_zero])

/-- The quotient map onto the cyclic coinvariants is natural. -/
@[reassoc (attr := simp)]
lemma cyclicCoinvariantsπ_map (f : X ⟶ Y) :
    X.cyclicCoinvariantsπ ≫ cyclicCoinvariantsMap f =
      hochschildComplexMap f ≫ Y.cyclicCoinvariantsπ :=
  cyclicCoinvariantsπ_desc ..

@[simp]
lemma cyclicCoinvariantsMap_id : cyclicCoinvariantsMap (𝟙 X) = 𝟙 _ := by
  simp [← cancel_epi X.cyclicCoinvariantsπ]

@[reassoc]
lemma cyclicCoinvariantsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    cyclicCoinvariantsMap (f ≫ g) = cyclicCoinvariantsMap f ≫ cyclicCoinvariantsMap g := by
  simp [← cancel_epi X.cyclicCoinvariantsπ, hochschildComplexMap_comp]

variable (C) in
/-- The complex of cyclic coinvariants as a functor. -/
@[expose, simps]
noncomputable def cyclicCoinvariantsFunctor : PrecyclicObject C ⥤ ChainComplex C ℕ where
  obj X := X.cyclicCoinvariants
  map f := cyclicCoinvariantsMap f
  map_comp := cyclicCoinvariantsMap_comp

end Coinvariants

/-! ### The comparison with cyclic homology -/

section Comparison

variable (X : PrecyclicObject C) [HasZeroObject C]

/-- After extension by zero to negative degrees, the quotient map onto the cyclic coinvariants still
kills the image of `1 - T`. -/
lemma extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ :
    extendMap X.oneSubCyclicOperatorHom e ≫ extendMap X.cyclicCoinvariantsπ e = 0 := by
  rw [← extendMap_comp, oneSubCyclicOperatorHom_comp_cyclicCoinvariantsπ, extendMap_zero]

variable [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C]

/-- The chain map from the cyclic complex of the mixed cone to the complex of cyclic coinvariants,
induced by the quotient map from the Hochschild complex. -/
noncomputable def cyclicToCoinvariants : X.mixedCone.cyclic ⟶ X.cyclicCoinvariants.extend e :=
  MixedComplex.cyclicCofiberDesc _ _
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ

variable {X} in
/-- The map from the cyclic complex of the mixed cone to the cyclic coinvariants is natural. -/
@[reassoc]
lemma cyclicToCoinvariants_naturality {Y : PrecyclicObject C} (f : X ⟶ Y) :
    MixedComplex.cyclicMap (mixedConeMap f) ≫ Y.cyclicToCoinvariants =
      X.cyclicToCoinvariants ≫ extendMap (cyclicCoinvariantsMap f) e := by
  rw [cyclicToCoinvariants, cyclicToCoinvariants, MixedComplex.cyclicCofiberDesc_comp]
  refine (MixedComplex.cyclicMap_cofiberMap_cyclicCofiberDesc
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom
    X.extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom
    Y.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ ..).trans ?_
  congr 1
  rw [← extendMap_comp, ← extendMap_comp, cyclicCoinvariantsπ_map]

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
  cokernel.desc _ (X.invSucc hX n * X.cyclicNorm n).asHom (by
    rw [← End.mul_asHom, mul_assoc, cyclicNorm_mul_one_sub_cyclicOperator, mul_zero,
      End.zero_asHom])

omit [HasZeroObject C] [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C] in
@[reassoc]
private lemma π_coinvariantsSection (n : ℕ) :
    X.cyclicCoinvariantsπ.f n ≫ X.coinvariantsSection hX n =
      (X.invSucc hX n * X.cyclicNorm n).asHom := by
  rw [cyclicCoinvariantsπ_f]
  exact cokernel.π_desc _ _ _

omit [HasZeroObject C] [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C] in
private lemma coinvariantsSection_π (n : ℕ) :
    X.coinvariantsSection hX n ≫ X.cyclicCoinvariantsπ.f n = 𝟙 _ := by
  have h : Epi (X.cyclicCoinvariantsπ.f n) := by rw [cyclicCoinvariantsπ_f]; infer_instance
  rw [← cancel_epi (X.cyclicCoinvariantsπ.f n), π_coinvariantsSection_assoc,
    eq_sub_of_add_eq' (X.mul_rowSum hX n), End.sub_asHom, End.mul_asHom, Preadditive.sub_comp,
    Category.assoc, cyclicCoinvariantsπ_f, cokernel.condition]
  simp

end Contraction

/-- The extension by zero to negative degrees of a family of morphisms which need not commute with
the differentials. -/
private noncomputable def extendFamily {K L : ChainComplex C ℕ} (a : ∀ n, K.X n ⟶ L.X n) :
    ∀ i : ℤ, (K.extend e).X i ⟶ (L.extend e).X i
  | .ofNat n => (K.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫ a n ≫
      (L.extendXIso e (embeddingDownNatDownInt_f n)).inv
  | .negSucc _ => 0

section ExtendFamily

omit [HasCokernels C] [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C]

private lemma extend_hom_ext {K : ChainComplex C ℕ} {A : ℤ → C} {f g : ∀ i, (K.extend e).X i ⟶ A i}
    (h : ∀ n : ℕ, f n = g n) (i : ℤ) : f i = g i := by
  obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · exact h n
  · exact (isZero_extend_embeddingDownNatDownInt_X _ hi).eq_of_src _ _

private lemma extendFamily_natCast {K L : ChainComplex C ℕ} (a : ∀ n, K.X n ⟶ L.X n) (n : ℕ) :
    extendFamily a n = (K.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫ a n ≫
      (L.extendXIso e (embeddingDownNatDownInt_f n)).inv := rfl

private lemma extendMap_f_eq {K L : ChainComplex C ℕ} (f : K ⟶ L) (i : ℤ) :
    (extendMap f e).f i = extendFamily f.f i :=
  extend_hom_ext (f := (extendMap f e).f) (fun n ↦ by
    rw [extendMap_f _ e (embeddingDownNatDownInt_f n), extendFamily_natCast]) i

private lemma extendFamily_comp {K L M : ChainComplex C ℕ} (a : ∀ n, K.X n ⟶ L.X n)
    (b : ∀ n, L.X n ⟶ M.X n) (i : ℤ) :
    extendFamily a i ≫ extendFamily b i = extendFamily (fun n ↦ a n ≫ b n) i :=
  extend_hom_ext (f := fun i ↦ extendFamily a i ≫ extendFamily b i)
    (fun n ↦ by simp [extendFamily_natCast]) i

private lemma extendFamily_add {K L : ChainComplex C ℕ} (a b : ∀ n, K.X n ⟶ L.X n) (i : ℤ) :
    extendFamily a i + extendFamily b i = extendFamily (fun n ↦ a n + b n) i :=
  extend_hom_ext (f := fun i ↦ extendFamily a i + extendFamily b i)
    (fun n ↦ by simp [extendFamily_natCast]) i

private lemma extendFamily_id (K : ChainComplex C ℕ) (i : ℤ) :
    extendFamily (fun n ↦ 𝟙 (K.X n)) i = 𝟙 _ :=
  extend_hom_ext (g := fun i ↦ 𝟙 ((K.extend e).X i))
    (fun n ↦ by simp [extendFamily_natCast]) i

end ExtendFamily

/-- **Cyclic homology is computed by the cyclic coinvariants when the integers are invertible.** If
`n + 1` is invertible on `Xₙ` for every `n`, the chain map from the cyclic complex of the mixed cone
of `X` to the complex of cyclic coinvariants is a homotopy equivalence. In a category linear over a
field of characteristic zero the hypothesis is `TauCeti.isUnit_natCast_of_ne_zero`. -/
noncomputable def cyclicHomotopyEquivCoinvariants
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.obj n))) :
    HomotopyEquiv X.mixedCone.cyclic (X.cyclicCoinvariants.extend e) :=
  MixedComplex.cyclicCofiberHomotopyEquiv
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom
    X.extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom
    (α := extendFamily (K := X.hochschildComplex) (L := X.barComplex) fun n ↦ (X.rowSum hX n).asHom)
    (β := extendFamily (K := X.barComplex) (L := X.hochschildComplex)
      fun n ↦ (X.invSucc hX n).asHom)
    (fun i ↦ by
      have h (n : ℕ) := congr(($(X.rowSum_mul hX n)).asHom)
      simp only [End.add_asHom, End.mul_asHom, End.one_asHom] at h
      simp only [extendMap_f_eq, extendFamily_comp, extendFamily_add, oneSubCyclicOperatorHom_f,
        cyclicNormHom_f, h]
      exact extendFamily_id _ i)
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicCoinvariantsπ
    (σ := extendFamily (X.coinvariantsSection hX))
    (fun i ↦ by
      have h (n : ℕ) := congr(($(X.mul_rowSum hX n)).asHom)
      simp only [End.add_asHom, End.mul_asHom, End.one_asHom] at h
      simp only [extendMap_f_eq, extendFamily_comp, extendFamily_add, oneSubCyclicOperatorHom_f,
        π_coinvariantsSection, End.mul_asHom, h]
      exact extendFamily_id _ i)
    (fun i ↦ by
      simp only [extendMap_f_eq, extendFamily_comp, π_coinvariantsSection, cyclicNormHom_f,
        End.mul_asHom])
    (fun _ ↦ isZero_extend_embeddingDownNatDownInt_X _)
    (fun i ↦ by
      simp only [extendMap_f_eq, extendFamily_comp, coinvariantsSection_π]
      exact extendFamily_id _ i)

/-- The homotopy equivalence is given by the comparison map `cyclicToCoinvariants`. -/
@[simp]
lemma cyclicHomotopyEquivCoinvariants_hom
    (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.obj n))) :
    (X.cyclicHomotopyEquivCoinvariants hX).hom = X.cyclicToCoinvariants :=
  MixedComplex.cyclicCofiberHomotopyEquiv_hom ..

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

section Preadditive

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
    PrecyclicObject.cyclicCoinvariantsπ_map]

variable [HasBinaryBiproducts C]

/-- The comparison from the mixed cone to the mixed complex of a cyclic object is compatible with
the maps from their cyclic complexes to the cyclic coinvariants. -/
@[reassoc]
lemma cyclicMap_mixedConeComparison_cyclicToCoinvariants :
    MixedComplex.cyclicMap X.mixedConeComparison ≫ X.cyclicToCoinvariants =
      X.toPrecyclic.cyclicToCoinvariants :=
  MixedComplex.cyclicMap_cofiberToOfContraction_cyclicDescOfB ..

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproductsOfShape ℕ C]
  (X : CyclicObject C)
  (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n)))

include hX in
/-- If `n + 1` is invertible on `Xₙ` for every `n`, the map from the cyclic complex of the mixed
complex `(X, b, B)` to the cyclic coinvariants is a quasi-isomorphism. -/
lemma quasiIso_cyclicToCoinvariants : QuasiIso X.cyclicToCoinvariants := by
  have h₁ : QuasiIso (MixedComplex.cyclicMap X.mixedConeComparison) :=
    MixedComplex.quasiIso_cyclicMap_of_isZero (fun _ ↦ X.toPrecyclic.isZero_mixedCone_X)
      (fun _ ↦ isZero_extend_embeddingDownNatDownInt_X _) X.quasiIso_mixedConeComparison
  have h₂ : QuasiIso X.toPrecyclic.cyclicToCoinvariants := by
    rw [← X.toPrecyclic.cyclicHomotopyEquivCoinvariants_hom hX]
    infer_instance
  rw [← X.cyclicMap_mixedConeComparison_cyclicToCoinvariants] at h₂
  exact quasiIso_of_comp_left (MixedComplex.cyclicMap X.mixedConeComparison) _

/-- If `n + 1` is invertible on `Xₙ` for every `n`, the cyclic homology of the mixed complex
`(X, b, B)` of a cyclic object is the homology of the complex of cyclic coinvariants. -/
noncomputable def cyclicHomologyIsoCoinvariants (n : ℕ) :
    X.mixedComplex.cyclic.homology n ≅ X.toPrecyclic.cyclicCoinvariants.homology n :=
  haveI := X.quasiIso_cyclicToCoinvariants hX
  asIso (homologyMap X.cyclicToCoinvariants n) ≪≫
    X.toPrecyclic.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)

/-- The isomorphism on homology is induced by `cyclicToCoinvariants`. -/
lemma cyclicHomologyIsoCoinvariants_hom (n : ℕ) :
    (X.cyclicHomologyIsoCoinvariants hX n).hom = homologyMap X.cyclicToCoinvariants n ≫
      (X.toPrecyclic.cyclicCoinvariants.extendHomologyIso e (embeddingDownNatDownInt_f n)).hom :=
  (rfl)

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

end Abelian

end CyclicObject

end TauCeti
