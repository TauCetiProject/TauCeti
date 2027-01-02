/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.DownNatDownInt
public import TauCeti.Algebra.Homology.MixedComplex.Cofiber
public import TauCeti.Algebra.Homology.MixedComplex.HomologyB
public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Precyclic
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv
import TauCeti.Algebra.Homology.Embedding.MapExtend
import TauCeti.AlgebraicTopology.AlternatingFaceMapComplex
import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# The mixed cone of a precyclic object

Let `X` be a precyclic object of a preadditive category, with Hochschild boundary `b`, bar boundary
`b'`, signed cyclic operator `T = (-1)ⁿ t` and norm `N = 1 + T + ⋯ + Tⁿ` in degree `n`. Its mixed
cone is the mixed complex with term `Xₙ ⊕ Xₙ₋₁` in degree `n` and operators

```text
b = [[b, 1 - T], [0, -b']],    B = [[0, 0], [N, 0]],
```

that is, the mapping cone of `1 - T : (X, b') ⟶ (X, b)` with the operator `B` given by
`N : (X, b) ⟶ (X, b')`. It uses the faces and the cyclic operators only, so it is functorial for
maps which do not respect any degeneracies, such as those induced by a homomorphism of algebras
which does not preserve the unit.

For a cyclic object, the degeneracies give the usual mixed complex, on the alternating face map
complex `(X, b)` with Connes' operator `B = (1 - T) s N`, and the map
`(x, y) ↦ x + (1 - T) s y` from the mixed cone to it is a quasi-isomorphism.

Everything is graded by `ℤ`, with zero terms in negative degrees.

## Main definitions

* `TauCeti.PrecyclicObject.mixedCone`: the mixed cone.
* `TauCeti.PrecyclicObject.mixedConeFunctor`: the mixed cone as a functor.
* `TauCeti.PrecyclicObject.inHochschild`, `TauCeti.PrecyclicObject.inBar`: the inclusions of `Xₙ`
  in the terms of degrees `n` and `n + 1`.
* `TauCeti.PrecyclicObject.mixedConeXSuccIso`: the term of degree `n + 1` is `Xₙ₊₁ ⊞ Xₙ`.
* `TauCeti.PrecyclicObject.hochschildToMixedCone`,
  `TauCeti.PrecyclicObject.hochschildHomologyToMixedCone`: the inclusion of the Hochschild complex
  in the mixed cone, and the map it induces on homology.
* `TauCeti.PrecyclicObject.mixedConeToHochschild`, `TauCeti.PrecyclicObject.mixedConeHomologyIso`:
  for a contraction `s` of the bar complex, the retraction `(x, y) ↦ x + (1 - T) s y` of the mixed
  cone onto the Hochschild complex, and the isomorphism it induces on homology.
* `TauCeti.CyclicObject.mixedComplex`, `TauCeti.CyclicObject.mixedComplexFunctor`: the mixed
  complex `(X, b, B)` of a cyclic object, as an object and as a functor.
* `TauCeti.CyclicObject.mixedComplexFunctorCompForgetIso`: the complex underlying `(X, b, B)` is the
  alternating face map complex, naturally in `X`. So it commutes with colimits, and so does the
  cyclic complex of `(X, b, B)`.
* `TauCeti.CyclicObject.mixedComplexHomologyIso`, `TauCeti.CyclicObject.homologyB`: the homology of
  the mixed complex of a cyclic object is that of its simplicial object, and Connes' operator on it.
  For modules, it sends the class of a cycle `c` to the class of `(1 - T) s N c`
  (`TauCeti.CyclicObject.homologyB_homologyπ`).
* `TauCeti.CyclicObject.mixedConeComparison`: the comparison from the mixed cone of a cyclic object
  to its mixed complex.
* `TauCeti.CyclicObject.mixedConeHomologyIso`: the homology of the mixed cone of a cyclic object is
  that of its Hochschild complex.

## Main results

* `TauCeti.PrecyclicObject.quasiIso_mixedConeMap`: a morphism inducing quasi-isomorphisms of the
  Hochschild and bar complexes induces a quasi-isomorphism of mixed cones.
* `TauCeti.CyclicObject.quasiIso_mixedConeComparison`: the comparison is a quasi-isomorphism.
* `TauCeti.CyclicObject.mixedConeComparison_naturality`: it is natural.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), 223-273, §2.1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.1.
-/

public section

open CategoryTheory Limits Simplicial HomologicalComplex homotopyCofiber
open ComplexShape (embeddingDownNatDownInt_f)

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

local notation "e" => ComplexShape.embeddingDownNatDownInt

namespace PrecyclicObject

section MixedCone

variable (X : PrecyclicObject C) {Y Z : PrecyclicObject C} (n : ℕ)

lemma extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom :
    extendMap X.oneSubCyclicOperatorHom e ≫ extendMap X.cyclicNormHom e = 0 := by
  rw [← extendMap_comp, oneSubCyclicOperatorHom_comp_cyclicNormHom, extendMap_zero]

lemma extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom :
    extendMap X.cyclicNormHom e ≫ extendMap X.oneSubCyclicOperatorHom e = 0 := by
  rw [← extendMap_comp, cyclicNormHom_comp_oneSubCyclicOperatorHom, extendMap_zero]

variable [HasBinaryBiproducts C]

/-- The mixed cone of a precyclic object `X`: the mapping cone of `1 - T : (X, b') ⟶ (X, b)`,
extended by zero to negative degrees, with the operator `B` given by the norm `N`. -/
-- The body is exposed so that the results on `MixedComplex.cofiber` apply to the mixed cone.
@[expose, implicit_reducible]
noncomputable def mixedCone : MixedComplex C :=
  .cofiber (extendMap X.oneSubCyclicOperatorHom e) (extendMap X.cyclicNormHom e)
    X.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom
    X.extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom

/-- The inclusion of `Xₙ` in the term `Xₙ ⊕ Xₙ₋₁` of degree `n` of the mixed cone. -/
noncomputable def inHochschild : X.obj n ⟶ X.mixedCone.complex.X n :=
  (X.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv ≫
    inrX (extendMap X.oneSubCyclicOperatorHom e) n

/-- The inclusion of `Xₙ` in the term `Xₙ₊₁ ⊕ Xₙ` of degree `n + 1` of the mixed cone. -/
noncomputable def inBar : X.obj n ⟶ X.mixedCone.complex.X (n + 1 : ℕ) :=
  (X.barComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv ≫
    inlX (extendMap X.oneSubCyclicOperatorHom e) n (n + 1 : ℕ) (Nat.cast_succ n).symm

/-! ### The block formulas

In each proof `h` is the formula for the mapping cone of `1 - T`. It is a statement about the mixed
cone because `mixedCone` is by definition built on that mapping cone. -/

/-- On `Xₙ₊₁`, the differential of the mixed cone is `b`. -/
@[reassoc (attr := simp)]
lemma inHochschild_d :
    X.inHochschild (n + 1) ≫ X.mixedCone.complex.d (n + 1) n =
      X.hochschildBoundary n ≫ X.inHochschild n := by
  have h : inrX (extendMap X.oneSubCyclicOperatorHom e) (n + 1 : ℕ) ≫
      X.mixedCone.complex.d (n + 1) n =
        (X.hochschildComplex.extend e).d (n + 1 : ℕ) n ≫ inrX _ _ := inrX_d ..
  rw [inHochschild, inHochschild, Category.assoc, h,
    extend_d_eq _ e (embeddingDownNatDownInt_f (n + 1)) (embeddingDownNatDownInt_f n),
    hochschildComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- On `X₀` in degree `1`, the differential of the mixed cone is `1 - T`. -/
@[reassoc (attr := simp)]
lemma inBar_zero_d :
    X.inBar 0 ≫ X.mixedCone.complex.d 1 0 =
      (1 - X.cyclicOperator 0).asHom ≫ X.inHochschild 0 := by
  have h₀ : (X.barComplex.extend e).d (0 : ℕ) (-1) = 0 :=
    (isZero_extend_embeddingDownNatDownInt_X _ (by lia)).eq_of_tgt _ _
  have h : inlX (extendMap X.oneSubCyclicOperatorHom e) (0 : ℕ) (0 + 1 : ℕ) _ ≫
      X.mixedCone.complex.d 1 0 = _ :=
    inlX_d (extendMap X.oneSubCyclicOperatorHom e) (0 + 1 : ℕ) (0 : ℕ) (-1) rfl (by simp)
  rw [inBar, inHochschild, Category.assoc, h, h₀, zero_comp, neg_zero, zero_add,
    extendMap_f _ e (embeddingDownNatDownInt_f 0), oneSubCyclicOperatorHom_f, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- On `Xₙ₊₁` in degree `n + 2`, the differential of the mixed cone is `(1 - T, -b')`. -/
@[reassoc (attr := simp)]
lemma inBar_succ_d :
    X.inBar (n + 1) ≫ X.mixedCone.complex.d (n + 1 + 1) (n + 1) =
      (1 - X.cyclicOperator (n + 1)).asHom ≫ X.inHochschild (n + 1) -
        X.barBoundary n ≫ X.inBar n := by
  have h : inlX (extendMap X.oneSubCyclicOperatorHom e) (n + 1 : ℕ) (n + 1 + 1 : ℕ) _ ≫
      X.mixedCone.complex.d (n + 1 + 1) (n + 1) = _ :=
    inlX_d (extendMap X.oneSubCyclicOperatorHom e) (n + 1 + 1 : ℕ) (n + 1 : ℕ) n rfl rfl
  rw [inBar, inBar, inHochschild, Category.assoc, h,
    extendMap_f _ e (embeddingDownNatDownInt_f (n + 1)), oneSubCyclicOperatorHom_f,
    extend_d_eq _ e (embeddingDownNatDownInt_f (n + 1)) (embeddingDownNatDownInt_f n),
    barComplex_d, neg_add_eq_sub, Preadditive.comp_sub]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- On `Xₙ` in degree `n`, the operator `B` of the mixed cone is the norm `N`. -/
@[reassoc (attr := simp)]
lemma inHochschild_B :
    X.inHochschild n ≫ X.mixedCone.B n (n + 1) = (X.cyclicNorm n).asHom ≫ X.inBar n := by
  have h : inrX _ _ ≫ X.mixedCone.B n (n + 1) = _ :=
    MixedComplex.inrX_cofiber_B _ _ _ _ (Nat.cast_succ n).symm
  rw [inBar, inHochschild, Category.assoc, h, extendMap_f _ e (embeddingDownNatDownInt_f n),
    cyclicNormHom_f, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- On `Xₙ` in degree `n + 1`, the operator `B` of the mixed cone vanishes. -/
@[reassoc (attr := simp)]
lemma inBar_B (k : ℤ) : X.inBar n ≫ X.mixedCone.B (n + 1) k = 0 := by
  have h : inlX (extendMap X.oneSubCyclicOperatorHom e) n (n + 1 : ℕ) _ ≫
      X.mixedCone.B (n + 1) k = 0 :=
    MixedComplex.inlX_cofiber_B _ _ _ _ (Nat.cast_succ n).symm k
  rw [inBar, Category.assoc, h, comp_zero]

/-! ### The terms of the mixed cone -/

/-- The mixed cone vanishes in negative degrees. -/
lemma isZero_mixedCone_X {i : ℤ} (hi : i < 0) : IsZero (X.mixedCone.complex.X i) := by
  refine isZero_X (extendMap X.oneSubCyclicOperatorHom e) i
    (isZero_extend_embeddingDownNatDownInt_X _ hi) fun j hj ↦
      isZero_extend_embeddingDownNatDownInt_X _ ?_
  rw [ComplexShape.down_Rel] at hj
  lia

/-- The term of degree `0` of the mixed cone is `X₀`. -/
noncomputable def mixedConeXZeroIso : X.mixedCone.complex.X (0 : ℕ) ≅ X.obj 0 where
  hom := sndX (extendMap X.oneSubCyclicOperatorHom e) (0 : ℕ) ≫
    (X.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f 0)).hom
  inv := X.inHochschild 0
  hom_inv_id := ext_from_X (extendMap X.oneSubCyclicOperatorHom e) (-1) (0 : ℕ) (by simp)
    ((isZero_extend_embeddingDownNatDownInt_X _ (by lia)).eq_of_src _ _)
    (by simp only [inHochschild, Category.assoc, Iso.hom_inv_id_assoc, inrX_sndX_assoc]
        -- The identity is that of `X.mixedCone.complex.X 0`, by definition the term of the cone.
        exact (Category.comp_id _).symm)
  inv_hom_id := by
    rw [inHochschild, Category.assoc, inrX_sndX_assoc, Iso.inv_hom_id]

@[simp]
lemma mixedConeXZeroIso_inv : X.mixedConeXZeroIso.inv = X.inHochschild 0 := (rfl)

@[reassoc (attr := simp)]
lemma inHochschild_zero_mixedConeXZeroIso_hom :
    X.inHochschild 0 ≫ X.mixedConeXZeroIso.hom = 𝟙 _ :=
  X.mixedConeXZeroIso.inv_hom_id

/-- The term of degree `n + 1` of the mixed cone is `Xₙ₊₁ ⊞ Xₙ`. -/
noncomputable def mixedConeXSuccIso :
    X.mixedCone.complex.X (n + 1 : ℕ) ≅ X.obj (n + 1) ⊞ X.obj n :=
  XIsoBiprod (extendMap X.oneSubCyclicOperatorHom e) (n + 1 : ℕ) n (Nat.cast_succ n).symm ≪≫
    biprod.braiding _ _ ≪≫
    biprod.mapIso (X.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f (n + 1)))
      (X.barComplex.extendXIso e (embeddingDownNatDownInt_f n))

@[reassoc (attr := simp)]
lemma inHochschild_mixedConeXSuccIso_hom :
    X.inHochschild (n + 1) ≫ (X.mixedConeXSuccIso n).hom = biprod.inl := by
  rw [inHochschild, mixedConeXSuccIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    inrX_XIsoBiprod_hom_assoc]
  ext <;> simp

@[reassoc (attr := simp)]
lemma inBar_mixedConeXSuccIso_hom :
    X.inBar n ≫ (X.mixedConeXSuccIso n).hom = biprod.inr := by
  rw [inBar, mixedConeXSuccIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    inlX_XIsoBiprod_hom_assoc]
  ext <;> simp

@[reassoc (attr := simp)]
lemma inl_mixedConeXSuccIso_inv :
    biprod.inl ≫ (X.mixedConeXSuccIso n).inv = X.inHochschild (n + 1) := by
  rw [Iso.comp_inv_eq, inHochschild_mixedConeXSuccIso_hom]

@[reassoc (attr := simp)]
lemma inr_mixedConeXSuccIso_inv :
    biprod.inr ≫ (X.mixedConeXSuccIso n).inv = X.inBar n := by
  rw [Iso.comp_inv_eq, inBar_mixedConeXSuccIso_hom]

/-- Morphisms out of the term of degree `n + 1` of the mixed cone agree if they agree on `Xₙ₊₁` and
on `Xₙ`. -/
lemma mixedCone_X_succ_hom_ext {A : C} {f g : X.mixedCone.complex.X (n + 1 : ℕ) ⟶ A}
    (h₁ : X.inHochschild (n + 1) ≫ f = X.inHochschild (n + 1) ≫ g)
    (h₂ : X.inBar n ≫ f = X.inBar n ≫ g) : f = g := by
  rw [← cancel_epi (X.mixedConeXSuccIso n).inv]
  ext <;> simpa

/-- Morphisms out of the term of degree `0` of the mixed cone agree if they agree on `X₀`. -/
lemma mixedCone_X_zero_hom_ext {A : C} {f g : X.mixedCone.complex.X (0 : ℕ) ⟶ A}
    (h : X.inHochschild 0 ≫ f = X.inHochschild 0 ≫ g) : f = g := by
  rwa [← cancel_epi X.mixedConeXZeroIso.inv]

variable {X} in
/-- Morphisms out of the mixed cone agree if they agree on the two summands of every term. -/
lemma mixedCone_hom_ext {M : MixedComplex C} {f g : X.mixedCone ⟶ M}
    (h₁ : ∀ n : ℕ, X.inHochschild n ≫ f.hom.f n = X.inHochschild n ≫ g.hom.f n)
    (h₂ : ∀ n : ℕ, X.inBar n ≫ f.hom.f (n + 1 : ℕ) = X.inBar n ≫ g.hom.f (n + 1 : ℕ)) :
    f = g := by
  ext i : 2
  obtain ⟨_ | n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · exact X.mixedCone_X_zero_hom_ext (h₁ 0)
  · exact X.mixedCone_X_succ_hom_ext n (h₁ (n + 1)) (h₂ n)
  · exact (X.isZero_mixedCone_X hi).eq_of_src _ _

/-- The mixed cone of a precyclic object with zero terms has zero terms. -/
lemma isZero_mixedCone_X_of_isZero (h : ∀ n, IsZero (X.obj n)) (i : ℤ) :
    IsZero (X.mixedCone.complex.X i) := by
  obtain ⟨_ | n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · exact (h 0).of_iso X.mixedConeXZeroIso
  · exact ((biprod_isZero_iff _ _).2 ⟨h _, h _⟩).of_iso (X.mixedConeXSuccIso n)
  · exact X.isZero_mixedCone_X hi

/-! ### The Hochschild complex and the mixed cone -/

/-- The inclusion of the Hochschild complex `(X, b)`, extended by zero to negative degrees, in the
mixed cone. -/
noncomputable def hochschildToMixedCone : X.hochschildComplex.extend e ⟶ X.mixedCone.complex :=
  inr _

/-- In natural degrees, `hochschildToMixedCone` is the inclusion `inHochschild`. -/
@[reassoc (attr := simp)]
lemma hochschildToMixedCone_f :
    X.hochschildToMixedCone.f n =
      (X.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫ X.inHochschild n := by
  rw [inHochschild, Iso.hom_inv_id_assoc]
  exact inr_f _ _

/-- The map from the homology of the Hochschild complex to that of the mixed cone induced by the
inclusion `hochschildToMixedCone`. -/
noncomputable def hochschildHomologyToMixedCone [CategoryWithHomology C] {n : ℕ} {i : ℤ}
    (h : (n : ℤ) = i) : X.hochschildComplex.homology n ⟶ X.mixedCone.complex.homology i :=
  (X.hochschildComplex.extendHomologyIso e ((embeddingDownNatDownInt_f n).trans h)).inv ≫
    homologyMap X.hochschildToMixedCone i

/-- On cycles, `hochschildHomologyToMixedCone` is given by the inclusion
`hochschildToMixedCone`. -/
@[reassoc (attr := simp)]
lemma homologyπ_hochschildHomologyToMixedCone [CategoryWithHomology C] {n : ℕ} {i : ℤ}
    (h : (n : ℤ) = i) :
    X.hochschildComplex.homologyπ n ≫ X.hochschildHomologyToMixedCone h =
      (X.hochschildComplex.extendCyclesIso e ((embeddingDownNatDownInt_f n).trans h)).inv ≫
        cyclesMap X.hochschildToMixedCone i ≫ X.mixedCone.complex.homologyπ i := by
  rw [hochschildHomologyToMixedCone, homologyπ_extendHomologyIso_inv_assoc, homologyπ_naturality]

section Contraction

variable {X} (s : Homotopy (𝟙 X.barComplex) 0)

/-- For a contraction `s` of the bar complex, the retraction `(x, y) ↦ x + (1 - T) s y` of the
mixed cone onto the Hochschild complex. -/
noncomputable def mixedConeToHochschild :
    X.mixedCone.complex ⟶ X.hochschildComplex.extend e :=
  descOfContraction _ (s.extendContraction e)

/-- The retraction is the identity on the Hochschild complex. -/
@[reassoc (attr := simp)]
lemma hochschildToMixedCone_mixedConeToHochschild :
    X.hochschildToMixedCone ≫ mixedConeToHochschild s = 𝟙 _ :=
  inr_descOfContraction ..

/-- On `Xₙ` in degree `n`, the retraction is the identity. -/
@[reassoc (attr := simp)]
lemma inHochschild_mixedConeToHochschild_f :
    X.inHochschild n ≫ (mixedConeToHochschild s).f n =
      (X.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv := by
  rw [← cancel_epi (X.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom,
    ← Category.assoc, ← hochschildToMixedCone_f, ← comp_f,
    hochschildToMixedCone_mixedConeToHochschild, id_f, Iso.hom_inv_id]

/-- On `Xₙ` in degree `n + 1`, the retraction is `(1 - T) s`. -/
@[reassoc (attr := simp)]
lemma inBar_mixedConeToHochschild_f :
    X.inBar n ≫ (mixedConeToHochschild s).f (n + 1) =
      s.hom n (n + 1) ≫ (1 - X.cyclicOperator (n + 1)).asHom ≫
        (X.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f (n + 1))).inv := by
  -- `mixedConeToHochschild` is by definition a `descOfContraction`.
  have h : inlX (extendMap X.oneSubCyclicOperatorHom e) n (n + 1 : ℕ) _ ≫
      (mixedConeToHochschild s).f (n + 1) = _ :=
    inlX_descOfContraction_f _ (s.extendContraction e) _ _ (Nat.cast_succ n).symm
  rw [inBar, Category.assoc, h, Homotopy.extendContraction_hom,
    Homotopy.extend_hom_eq _ e (embeddingDownNatDownInt_f n) (embeddingDownNatDownInt_f (n + 1)),
    extendMap_f _ e (embeddingDownNatDownInt_f (n + 1)), oneSubCyclicOperatorHom_f]
  simp [-Nat.cast_add]

/-- If the bar complex has a contraction, the homology of the mixed cone in natural degrees is that
of the Hochschild complex, through the retraction `mixedConeToHochschild` and the inclusion
`hochschildToMixedCone`. -/
noncomputable def mixedConeHomologyIso [CategoryWithHomology C] {n : ℕ} {i : ℤ} (h : (n : ℤ) = i) :
    X.mixedCone.complex.homology i ≅ X.hochschildComplex.homology n :=
  (homotopyEquivOfContraction (extendMap X.oneSubCyclicOperatorHom e) (s.extendContraction e)
      fun j ↦ ⟨j + 1, rfl⟩).toHomologyIso i ≪≫
    X.hochschildComplex.extendHomologyIso e ((embeddingDownNatDownInt_f n).trans h)

/-- `mixedConeHomologyIso` is induced by the retraction of the mixed cone onto the Hochschild
complex. -/
lemma mixedConeHomologyIso_hom [CategoryWithHomology C] {n : ℕ} {i : ℤ} (h : (n : ℤ) = i) :
    (mixedConeHomologyIso s h).hom = homologyMap (mixedConeToHochschild s) i ≫
      (X.hochschildComplex.extendHomologyIso e ((embeddingDownNatDownInt_f n).trans h)).hom := by
  rw [mixedConeHomologyIso, Iso.trans_hom, HomotopyEquiv.toHomologyIso_hom,
    homotopyEquivOfContraction_hom, mixedConeToHochschild]

/-- The inverse of `mixedConeHomologyIso` is the map induced by the inclusion of the Hochschild
complex in the mixed cone. -/
@[simp]
lemma mixedConeHomologyIso_inv [CategoryWithHomology C] {n : ℕ} {i : ℤ} (h : (n : ℤ) = i) :
    (mixedConeHomologyIso s h).inv = X.hochschildHomologyToMixedCone h := by
  rw [mixedConeHomologyIso, Iso.trans_inv, HomotopyEquiv.toHomologyIso_inv,
    homotopyEquivOfContraction_inv, hochschildHomologyToMixedCone, hochschildToMixedCone]

end Contraction

/-! ### Functoriality -/

variable {X}

omit [HasBinaryBiproducts C] in
/-- After extension by zero to negative degrees, morphisms of precyclic objects commute with
`1 - T`. -/
lemma extendMap_barComplexMap_comp_extendMap_oneSubCyclicOperatorHom (f : X ⟶ Y) :
    extendMap (barComplexMap f) e ≫ extendMap Y.oneSubCyclicOperatorHom e =
      extendMap X.oneSubCyclicOperatorHom e ≫ extendMap (hochschildComplexMap f) e := by
  rw [← extendMap_comp, ← extendMap_comp, barComplexMap_comp_oneSubCyclicOperatorHom]

omit [HasBinaryBiproducts C] in
/-- After extension by zero to negative degrees, morphisms of precyclic objects commute with the
norms `N`. -/
lemma extendMap_hochschildComplexMap_comp_extendMap_cyclicNormHom (f : X ⟶ Y) :
    extendMap (hochschildComplexMap f) e ≫ extendMap Y.cyclicNormHom e =
      extendMap X.cyclicNormHom e ≫ extendMap (barComplexMap f) e := by
  rw [← extendMap_comp, ← extendMap_comp, hochschildComplexMap_comp_cyclicNormHom]

/-- The map of mixed cones induced by a morphism of precyclic objects. -/
noncomputable def mixedConeMap (f : X ⟶ Y) : X.mixedCone ⟶ Y.mixedCone :=
  MixedComplex.cofiberMap _ _ _ _ (extendMap (barComplexMap f) e)
    (extendMap (hochschildComplexMap f) e)
    (extendMap_barComplexMap_comp_extendMap_oneSubCyclicOperatorHom f)
    (extendMap_hochschildComplexMap_comp_extendMap_cyclicNormHom f)

/-- The map of mixed cones is the map `MixedComplex.cofiberMap` given by the maps of bar and
Hochschild complexes. -/
lemma mixedConeMap_def (f : X ⟶ Y) :
    mixedConeMap f = MixedComplex.cofiberMap _ _ _ _ (extendMap (barComplexMap f) e)
      (extendMap (hochschildComplexMap f) e)
      (extendMap_barComplexMap_comp_extendMap_oneSubCyclicOperatorHom f)
      (extendMap_hochschildComplexMap_comp_extendMap_cyclicNormHom f) :=
  (rfl)

/-- The inclusion of the Hochschild complex in the mixed cone is natural. -/
@[reassoc]
lemma hochschildToMixedCone_naturality (f : X ⟶ Y) :
    extendMap (hochschildComplexMap f) e ≫ Y.hochschildToMixedCone =
      X.hochschildToMixedCone ≫ (mixedConeMap f).hom := by
  ext i
  simp [hochschildToMixedCone, mixedConeMap, inr_f]

/-- The map from the homology of the Hochschild complex to that of the mixed cone is natural. -/
@[reassoc]
lemma hochschildHomologyToMixedCone_naturality [CategoryWithHomology C] (f : X ⟶ Y) {n : ℕ} {i : ℤ}
    (h : (n : ℤ) = i) :
    homologyMap (hochschildComplexMap f) n ≫ Y.hochschildHomologyToMixedCone h =
      X.hochschildHomologyToMixedCone h ≫ homologyMap (mixedConeMap f).hom i := by
  rw [← cancel_epi (X.hochschildComplex.extendHomologyIso e
    ((embeddingDownNatDownInt_f n).trans h)).hom, hochschildHomologyToMixedCone,
    hochschildHomologyToMixedCone, ← extendHomologyIso_hom_naturality_assoc]
  simp [← homologyMap_comp, hochschildToMixedCone_naturality]

@[simp]
lemma mixedConeMap_id : mixedConeMap (𝟙 X) = 𝟙 _ := by
  simp [mixedConeMap, mixedCone]

@[reassoc]
lemma mixedConeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mixedConeMap (f ≫ g) = mixedConeMap f ≫ mixedConeMap g := by
  simp only [mixedConeMap, barComplexMap_comp, hochschildComplexMap_comp, extendMap_comp]
  exact MixedComplex.cofiberMap_comp ..

@[reassoc (attr := simp)]
lemma inHochschild_mixedConeMap (f : X ⟶ Y) :
    X.inHochschild n ≫ (mixedConeMap f).hom.f n = f.app n ≫ Y.inHochschild n := by
  simp [inHochschild, mixedConeMap, extendMap_f _ e (embeddingDownNatDownInt_f n)]

@[reassoc (attr := simp)]
lemma inBar_mixedConeMap (f : X ⟶ Y) :
    X.inBar n ≫ (mixedConeMap f).hom.f (n + 1) = f.app n ≫ Y.inBar n := by
  simp [inBar, mixedConeMap, extendMap_f _ e (embeddingDownNatDownInt_f n)]

variable (C) in
/-- The mixed cone as a functor from precyclic objects to mixed complexes. -/
@[expose, simps]
noncomputable def mixedConeFunctor : PrecyclicObject C ⥤ MixedComplex C where
  obj X := X.mixedCone
  map f := mixedConeMap f
  map_comp := mixedConeMap_comp

end MixedCone

section QuasiIso

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : PrecyclicObject C}

/-- A morphism of precyclic objects which induces quasi-isomorphisms of the Hochschild complexes
`(X, b)` and of the bar complexes `(X, b')` induces a quasi-isomorphism of mixed cones. -/
lemma quasiIso_mixedConeMap (f : X ⟶ Y) [QuasiIso (hochschildComplexMap f)]
    [QuasiIso (barComplexMap f)] : MixedComplex.quasiIso C (mixedConeMap f) := by
  -- The extensions by zero of the two maps are quasi-isomorphisms by instance search.
  rw [mixedConeMap]
  exact MixedComplex.quasiIso_cofiberMap ..

end QuasiIso

end PrecyclicObject

namespace CyclicObject

variable (X : CyclicObject C) (n : ℕ)

/-- The contraction of the bar complex of a cyclic object, extended by zero to negative degrees. -/
noncomputable def extendBarContraction : Homotopy (𝟙 (X.toPrecyclic.barComplex.extend e)) 0 :=
  X.barContraction.extendContraction e

/-- In natural degrees, `extendBarContraction` is the extra degeneracy. -/
lemma extendBarContraction_hom :
    X.extendBarContraction.hom n (n + 1 : ℕ) =
      (X.toPrecyclic.barComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫
        X.extraDegeneracy n ≫
          (X.toPrecyclic.barComplex.extendXIso e (embeddingDownNatDownInt_f (n + 1))).inv := by
  rw [extendBarContraction, Homotopy.extendContraction_hom,
    Homotopy.extend_hom_eq _ e (embeddingDownNatDownInt_f n) (embeddingDownNatDownInt_f (n + 1)),
    barContraction_hom]

/-- The mixed complex of a cyclic object `X`: the alternating face map complex `(X, b)` of `X`,
extended by zero to negative degrees, with Connes' operator `B = (1 - T) s N`. -/
-- The body is exposed so that the underlying complex is the extension of `(X, b)`.
@[expose, implicit_reducible]
noncomputable def mixedComplex : MixedComplex C :=
  .ofContraction (extendMap X.toPrecyclic.oneSubCyclicOperatorHom e)
    (extendMap X.toPrecyclic.cyclicNormHom e)
    X.toPrecyclic.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom
    X.toPrecyclic.extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom
    X.extendBarContraction

/-- The complex underlying the mixed complex of a cyclic object is its alternating face map
complex. -/
lemma mixedComplex_complex :
    X.mixedComplex.complex =
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial).extend e := by
  rw [← toPrecyclic_hochschildComplex, mixedComplex, MixedComplex.ofContraction_complex]

/-- In natural degrees, the differential of the mixed complex of a cyclic object is the Hochschild
differential `b`. -/
lemma mixedComplex_d :
    X.mixedComplex.complex.d (n + 1 : ℕ) n =
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f (n + 1))).hom ≫
        X.toPrecyclic.hochschildBoundary n ≫
          (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv := by
  rw [← PrecyclicObject.hochschildComplex_d]
  -- The complex underlying `mixedComplex` is by definition `hochschildComplex.extend e`.
  exact extend_d_eq _ e _ _

/-- In natural degrees, the operator `B` of the mixed complex of a cyclic object is Connes' operator
`(1 - T) s N`. -/
lemma mixedComplex_B :
    X.mixedComplex.B n (n + 1 : ℕ) =
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫
        ((X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫
          (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom) ≫
          (X.toPrecyclic.hochschildComplex.extendXIso e
            (embeddingDownNatDownInt_f (n + 1))).inv := by
  -- `mixedComplex` is by definition an `ofContraction`.
  have h : X.mixedComplex.B n (n + 1 : ℕ) = _ := MixedComplex.ofContraction_B ..
  rw [h, extendBarContraction_hom,
    extendMap_f _ e (embeddingDownNatDownInt_f n),
    extendMap_f _ e (embeddingDownNatDownInt_f (n + 1))]
  simp [-Nat.cast_add]

variable {X} in
/-- A morphism of cyclic objects commutes with the contractions of their extended bar complexes. -/
lemma extendMap_barComplexMap_comp_extendBarContraction {Y : CyclicObject C}
    (f : X ⟶ Y) (i j : ℤ) :
    (extendMap (PrecyclicObject.barComplexMap (toPrecyclicMap f)) e).f i ≫
        Y.extendBarContraction.hom i j =
      X.extendBarContraction.hom i j ≫
        (extendMap (PrecyclicObject.barComplexMap (toPrecyclicMap f)) e).f j := by
  by_cases hij : (ComplexShape.down ℤ).Rel j i
  · obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
    · obtain rfl : j = (n + 1 : ℕ) := hij.symm
      rw [extendBarContraction_hom, extendBarContraction_hom,
        extendMap_f _ e (embeddingDownNatDownInt_f n),
        extendMap_f _ e (embeddingDownNatDownInt_f (n + 1)), PrecyclicObject.barComplexMap_f,
        PrecyclicObject.barComplexMap_f, toPrecyclicMap_app, toPrecyclicMap_app]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [extraDegeneracy_naturality_assoc]
    · exact (isZero_extend_embeddingDownNatDownInt_X _ hi).eq_of_src _ _
  · rw [Homotopy.zero _ _ _ hij, Homotopy.zero _ _ _ hij, zero_comp, comp_zero]

variable {X} in
/-- The map of mixed complexes induced by a morphism of cyclic objects. -/
noncomputable def mixedComplexMap {Y : CyclicObject C} (f : X ⟶ Y) :
    X.mixedComplex ⟶ Y.mixedComplex :=
  MixedComplex.ofContractionMap _ _ _ _ _ _ _
    (extendMap (PrecyclicObject.barComplexMap (toPrecyclicMap f)) e)
    (extendMap (PrecyclicObject.hochschildComplexMap (toPrecyclicMap f)) e)
    (PrecyclicObject.extendMap_barComplexMap_comp_extendMap_oneSubCyclicOperatorHom _)
    (PrecyclicObject.extendMap_hochschildComplexMap_comp_extendMap_cyclicNormHom _)
    (extendMap_barComplexMap_comp_extendBarContraction f)

/-- The chain map underlying `mixedComplexMap` is the extension by zero of the induced map of
Hochschild complexes. -/
@[simp]
lemma mixedComplexMap_hom {X Y : CyclicObject C} (f : X ⟶ Y) :
    (mixedComplexMap f).hom =
      extendMap (PrecyclicObject.hochschildComplexMap (toPrecyclicMap f)) e :=
  MixedComplex.ofContractionMap_hom ..

/-- In natural degrees, the map of mixed complexes induced by a morphism of cyclic objects is the
component of that morphism. -/
lemma mixedComplexMap_hom_f {X Y : CyclicObject C} (f : X ⟶ Y) (n : ℕ) :
    (mixedComplexMap f).hom.f n =
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫
        (toPrecyclicMap f).app n ≫
          (Y.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv := by
  rw [mixedComplexMap_hom, extendMap_f _ e (embeddingDownNatDownInt_f n),
    PrecyclicObject.hochschildComplexMap_f]

@[simp]
lemma mixedComplexMap_id : mixedComplexMap (𝟙 X) = 𝟙 X.mixedComplex :=
  MixedComplex.hom_ext (by simp [mixedComplex])

@[reassoc]
lemma mixedComplexMap_comp {X Y Z : CyclicObject C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mixedComplexMap (f ≫ g) = mixedComplexMap f ≫ mixedComplexMap g :=
  MixedComplex.hom_ext (by
    simp only [mixedComplexMap_hom, MixedComplex.comp_hom, toPrecyclicMap_comp,
      PrecyclicObject.hochschildComplexMap_comp, extendMap_comp])

/-- The mixed complex of a cyclic object vanishes in negative degrees. -/
lemma isZero_mixedComplex_X_of_neg {i : ℤ} (hi : i < 0) : IsZero (X.mixedComplex.complex.X i) :=
  -- The complex underlying the mixed complex is an extension by zero by definition.
  isZero_extend_embeddingDownNatDownInt_X _ hi

variable (C) in
/-- The mixed complex `(X, b, B)` as a functor from cyclic objects to mixed complexes. -/
@[expose, simps]
noncomputable def mixedComplexFunctor : CyclicObject C ⥤ MixedComplex C where
  obj X := X.mixedComplex
  map f := mixedComplexMap f
  map_comp := mixedComplexMap_comp

section Colimits

variable (C) in
/-- The complex underlying the mixed complex of a cyclic object is its alternating face map complex,
extended by zero to negative degrees. -/
noncomputable def mixedComplexFunctorCompForgetIso :
    mixedComplexFunctor C ⋙ MixedComplex.forget C ≅
      forget C ⋙ AlgebraicTopology.alternatingFaceMapComplex C ⋙
        ComplexShape.embeddingDownNatDownInt.extendFunctor C :=
  NatIso.ofComponents (fun X ↦ (ComplexShape.embeddingDownNatDownInt.extendFunctor C).mapIso
    X.hochschildComplexIso) fun {X Y} f ↦ by
      have h : (mixedComplexMap f).hom ≫ extendMap Y.hochschildComplexIso.hom _ =
          extendMap X.hochschildComplexIso.hom _ ≫ extendMap
            ((AlgebraicTopology.alternatingFaceMapComplex C).map f.toSimplicial)
              ComplexShape.embeddingDownNatDownInt := by
        rw [mixedComplexMap_hom, ← extendMap_comp, hochschildComplexIso_hom_naturality,
          extendMap_comp]
      -- The values of the composite functors are the maps in `h` by definition.
      exact h

@[simp]
lemma mixedComplexFunctorCompForgetIso_hom_app (X : CyclicObject C) :
    (mixedComplexFunctorCompForgetIso C).hom.app X =
      extendMap X.hochschildComplexIso.hom ComplexShape.embeddingDownNatDownInt := (rfl)

@[simp]
lemma mixedComplexFunctorCompForgetIso_inv_app (X : CyclicObject C) :
    (mixedComplexFunctorCompForgetIso C).inv.app X =
      extendMap X.hochschildComplexIso.inv ComplexShape.embeddingDownNatDownInt := (rfl)

variable {J : Type*} [Category* J] [HasColimitsOfShape J C]

/-- The complex underlying the mixed complex of a cyclic object commutes with colimits. -/
instance : PreservesColimitsOfShape J (mixedComplexFunctor C ⋙ MixedComplex.forget C) :=
  preservesColimitsOfShape_of_natIso (mixedComplexFunctorCompForgetIso C).symm

/-- The cyclic complex of the mixed complex of a cyclic object commutes with colimits. -/
instance [HasCoproductsOfShape ℕ C] :
    PreservesColimitsOfShape J (mixedComplexFunctor C ⋙ MixedComplex.cyclicFunctor C) :=
  MixedComplex.preservesColimitsOfShape_comp_cyclicFunctor _

end Colimits

section Homology

variable [CategoryWithHomology C]

/-- In natural degrees, the homology of the mixed complex of a cyclic object `X` is that of the
alternating face map complex of its underlying simplicial object. -/
noncomputable def mixedComplexHomologyIso : X.mixedComplex.complex.homology n ≅
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial).homology n :=
  X.toPrecyclic.hochschildComplex.extendHomologyIso e (embeddingDownNatDownInt_f n) ≪≫
    (homologyFunctor _ _ n).mapIso X.hochschildComplexIso

/-- The identification `mixedComplexHomologyIso` is that of the cycles of the two complexes. -/
@[reassoc (attr := simp)]
lemma homologyπ_mixedComplexHomologyIso_hom :
    X.mixedComplex.complex.homologyπ n ≫ (X.mixedComplexHomologyIso n).hom =
      (X.toPrecyclic.hochschildComplex.extendCyclesIso e (embeddingDownNatDownInt_f n)).hom ≫
        cyclesMap X.hochschildComplexIso.hom n ≫
          ((AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial).homologyπ n := by
  rw [mixedComplexHomologyIso, Iso.trans_hom, Functor.mapIso_hom, homologyFunctor_map,
    ← homologyπ_naturality]
  exact homologyπ_extendHomologyIso_hom_assoc _ _ _ _

private lemma extendCyclesIso_hom_cyclesMap_iCycles :
    ((X.toPrecyclic.hochschildComplex.extendCyclesIso e (embeddingDownNatDownInt_f n)).hom ≫
      cyclesMap X.hochschildComplexIso.hom n) ≫
        ((AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial).iCycles n =
      X.mixedComplex.complex.iCycles n ≫
        (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom := by
  rw [Category.assoc, cyclesMap_i, hochschildComplexIso_hom_f]
  -- The term of degree `n` of the Hochschild complex is `X.toSimplicial _⦋n⦌` by definition.
  exact (congrArg _ (Category.comp_id _)).trans
    (extendCyclesIso_hom_iCycles _ e (embeddingDownNatDownInt_f n))

/-- For a cyclic module, the identification `mixedComplexHomologyIso` sends the class of a cycle `z`
to the class of the same element `c` of `Xₙ`. -/
lemma mixedComplexHomologyIso_hom_homologyπ {R : Type*} [Ring R]
    (X : CyclicObject (ModuleCat.{v} R)) {n : ℕ} (z : X.mixedComplex.complex.cycles n)
    (c : ((AlgebraicTopology.alternatingFaceMapComplex _).obj X.toSimplicial).cycles n)
    (hc : ((AlgebraicTopology.alternatingFaceMapComplex _).obj X.toSimplicial).iCycles n c =
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom
        (X.mixedComplex.complex.iCycles n z)) :
    (X.mixedComplexHomologyIso n).hom (X.mixedComplex.complex.homologyπ n z) =
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj X.toSimplicial).homologyπ n c := by
  have h : ((X.toPrecyclic.hochschildComplex.extendCyclesIso e (embeddingDownNatDownInt_f n)).hom ≫
      cyclesMap X.hochschildComplexIso.hom n) z = c := by
    refine moduleCat_iCycles_injective _ n (Eq.trans ?_ hc.symm)
    exact ConcreteCategory.congr_hom (X.extendCyclesIso_hom_cyclesMap_iCycles n) z
  rw [← ModuleCat.comp_apply, homologyπ_mixedComplexHomologyIso_hom, ← Category.assoc,
    ModuleCat.comp_apply, h]

/-- The identification `mixedComplexHomologyIso` is natural. -/
@[reassoc]
lemma mixedComplexHomologyIso_hom_naturality {X Y : CyclicObject C} (f : X ⟶ Y) (n : ℕ) :
    homologyMap (mixedComplexMap f).hom n ≫ (Y.mixedComplexHomologyIso n).hom =
      (X.mixedComplexHomologyIso n).hom ≫
        homologyMap ((AlgebraicTopology.alternatingFaceMapComplex C).map f.toSimplicial) n := by
  simp only [mixedComplexHomologyIso, Iso.trans_hom, Functor.mapIso_hom, homologyFunctor_map,
    Category.assoc, ← homologyMap_comp, ← hochschildComplexIso_hom_naturality, mixedComplexMap_hom]
  rw [homologyMap_comp]
  exact extendHomologyIso_hom_naturality_assoc _ _ _ _

variable {X} in
/-- The homology of the mixed complex of a cyclic object vanishes in a degree `i` if that of the
underlying simplicial object does. -/
lemma isZero_mixedComplex_homology {i : ℤ} (h : ∀ j : ℕ, j = i →
    IsZero (((AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial).homology j)) :
    IsZero (X.mixedComplex.complex.homology i) := by
  obtain ⟨j, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · exact (h j rfl).of_iso (X.mixedComplexHomologyIso j)
  · exact ShortComplex.isZero_homology_of_isZero_X₂ _ (X.isZero_mixedComplex_X_of_neg hi)

/-- Connes' operator on the homology of the simplicial object underlying a cyclic object. -/
noncomputable def homologyB :
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial).homology n ⟶
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial).homology (n + 1) :=
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  (X.mixedComplexHomologyIso n).inv ≫ X.mixedComplex.homologyB n (n + 1) ≫
    (X.mixedComplexHomologyIso (n + 1)).hom

/-- Connes' operator on the homology of a cyclic object is that of its mixed complex. -/
@[reassoc (attr := simp)]
lemma mixedComplexHomologyIso_hom_homologyB :
    (X.mixedComplexHomologyIso n).hom ≫ X.homologyB n =
      X.mixedComplex.homologyB n (n + 1) ≫ (X.mixedComplexHomologyIso (n + 1)).hom :=
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  Iso.hom_inv_id_assoc _ _

/-- For a cyclic module, Connes' operator on homology sends the class of a cycle `c` to the class of
`(1 - T) s N c`. -/
lemma homologyB_homologyπ {R : Type*} [Ring R] (X : CyclicObject (ModuleCat.{v} R)) {n : ℕ}
    (c : ((AlgebraicTopology.alternatingFaceMapComplex _).obj X.toSimplicial).cycles n)
    (c' : ((AlgebraicTopology.alternatingFaceMapComplex _).obj X.toSimplicial).cycles (n + 1))
    (hc : ((AlgebraicTopology.alternatingFaceMapComplex _).obj X.toSimplicial).iCycles (n + 1) c' =
      ((X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫
        (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom)
          (((AlgebraicTopology.alternatingFaceMapComplex _).obj X.toSimplicial).iCycles n c)) :
    X.homologyB n (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        X.toSimplicial).homologyπ n c) =
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj
        X.toSimplicial).homologyπ (n + 1) c' := by
  obtain ⟨z, rfl⟩ := (ConcreteCategory.isIso_iff_bijective
    ((X.toPrecyclic.hochschildComplex.extendCyclesIso e (embeddingDownNatDownInt_f n)).hom ≫
      cyclesMap X.hochschildComplexIso.hom n)).1 inferInstance |>.2 c
  have hz := ConcreteCategory.congr_hom (X.extendCyclesIso_hom_cyclesMap_iCycles n) z
  rw [ModuleCat.comp_apply] at hz
  rw [← X.mixedComplexHomologyIso_hom_homologyπ z _ hz, ← ModuleCat.comp_apply (Iso.hom _),
    mixedComplexHomologyIso_hom_homologyB, ModuleCat.comp_apply, ← ModuleCat.comp_apply _ _ z,
    MixedComplex.homologyπ_homologyB, ModuleCat.comp_apply]
  refine X.mixedComplexHomologyIso_hom_homologyπ (n := n + 1) _ c' (hc.trans ?_)
  have hB := ConcreteCategory.congr_hom (X.mixedComplex.cyclesB_iCycles n (n + 1 : ℕ)) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hB
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  refine .trans ?_ (congrArg _ hB).symm
  rw [hz, mixedComplex_B]
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]

/-- Connes' operator on the homology of cyclic objects is natural. -/
@[reassoc]
lemma homologyB_naturality {X Y : CyclicObject C} (f : X ⟶ Y) (n : ℕ) :
    homologyMap ((AlgebraicTopology.alternatingFaceMapComplex C).map f.toSimplicial) n ≫
        Y.homologyB n =
      X.homologyB n ≫
        homologyMap ((AlgebraicTopology.alternatingFaceMapComplex C).map f.toSimplicial)
          (n + 1) := by
  rw [← cancel_epi (X.mixedComplexHomologyIso n).hom,
    ← mixedComplexHomologyIso_hom_naturality_assoc, mixedComplexHomologyIso_hom_homologyB,
    mixedComplexHomologyIso_hom_homologyB_assoc,
    ← mixedComplexHomologyIso_hom_naturality]
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  exact MixedComplex.homologyB_naturality_assoc n (n + 1) (mixedComplexMap f) _

/-- Connes' operator on the homology of a cyclic object squares to zero. -/
@[reassoc (attr := simp)]
lemma homologyB_homologyB : X.homologyB n ≫ X.homologyB (n + 1) = 0 := by
  rw [← cancel_epi (X.mixedComplexHomologyIso n).hom, mixedComplexHomologyIso_hom_homologyB_assoc]
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  exact (congrArg (X.mixedComplex.homologyB n (n + 1) ≫ ·)
    (X.mixedComplexHomologyIso_hom_homologyB (n + 1))).trans
      ((X.mixedComplex.homologyB_homologyB_assoc n (n + 1) (n + 1 + 1) _).trans
        (zero_comp.trans comp_zero.symm))

end Homology

variable [HasBinaryBiproducts C]

/-- The comparison from the mixed cone of a cyclic object to its mixed complex,
`(x, y) ↦ x + (1 - T) s y`. -/
noncomputable def mixedConeComparison : X.toPrecyclic.mixedCone ⟶ X.mixedComplex :=
  MixedComplex.cofiberToOfContraction ..

/-- The comparison is the map `MixedComplex.cofiberToOfContraction` given by the contraction of the
bar complex. -/
lemma mixedConeComparison_def :
    X.mixedConeComparison = MixedComplex.cofiberToOfContraction _ _
      X.toPrecyclic.extendMap_oneSubCyclicOperatorHom_comp_extendMap_cyclicNormHom
      X.toPrecyclic.extendMap_cyclicNormHom_comp_extendMap_oneSubCyclicOperatorHom
      X.extendBarContraction :=
  (rfl)

/-- The chain map underlying the comparison is the retraction
`PrecyclicObject.mixedConeToHochschild` given by the contraction of the bar complex. -/
lemma mixedConeComparison_hom :
    X.mixedConeComparison.hom = PrecyclicObject.mixedConeToHochschild X.barContraction := by
  rw [mixedConeComparison_def, MixedComplex.cofiberToOfContraction_hom, extendBarContraction,
    PrecyclicObject.mixedConeToHochschild]

/-- On `Xₙ` in degree `n`, the comparison is the identity. -/
@[reassoc (attr := simp)]
lemma inHochschild_mixedConeComparison :
    X.toPrecyclic.inHochschild n ≫ X.mixedConeComparison.hom.f n =
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv := by
  rw [mixedConeComparison_hom]
  -- The complex of `X.mixedComplex` is by definition the Hochschild complex extended by zero.
  exact PrecyclicObject.inHochschild_mixedConeToHochschild_f n X.barContraction

/-- On `Xₙ` in degree `n + 1`, the comparison is `(1 - T) s`. -/
@[reassoc (attr := simp)]
lemma inBar_mixedConeComparison :
    X.toPrecyclic.inBar n ≫ X.mixedConeComparison.hom.f (n + 1) =
      X.extraDegeneracy n ≫ (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫
        (X.toPrecyclic.hochschildComplex.extendXIso e
          (embeddingDownNatDownInt_f (n + 1))).inv := by
  rw [mixedConeComparison_hom, PrecyclicObject.inBar_mixedConeToHochschild_f, barContraction_hom]

/-- The comparison from the mixed cone of a cyclic object to its mixed complex is a
quasi-isomorphism. -/
lemma quasiIso_mixedConeComparison [CategoryWithHomology C] :
    MixedComplex.quasiIso C X.mixedConeComparison :=
  MixedComplex.quasiIso_cofiberToOfContraction ..

/-- In natural degrees, the homology of the mixed cone of a cyclic object is that of its Hochschild
complex `(X, b)`. -/
noncomputable def mixedConeHomologyIso [CategoryWithHomology C] :
    X.toPrecyclic.mixedCone.complex.homology n ≅ X.toPrecyclic.hochschildComplex.homology n :=
  PrecyclicObject.mixedConeHomologyIso X.barContraction rfl

/-- `mixedConeHomologyIso` is induced by the comparison from the mixed cone to the mixed
complex. -/
lemma mixedConeHomologyIso_hom [CategoryWithHomology C] :
    (X.mixedConeHomologyIso n).hom = homologyMap X.mixedConeComparison.hom n ≫
      (X.toPrecyclic.hochschildComplex.extendHomologyIso e (embeddingDownNatDownInt_f n)).hom := by
  rw [mixedConeComparison_hom]
  -- The complex of `X.mixedComplex` is by definition the Hochschild complex extended by zero.
  exact PrecyclicObject.mixedConeHomologyIso_hom X.barContraction rfl

variable {X} in
/-- The comparison from the mixed cone to the mixed complex is natural for morphisms of cyclic
objects. -/
@[reassoc]
lemma mixedConeComparison_naturality {Y : CyclicObject C} (f : X ⟶ Y) :
    PrecyclicObject.mixedConeMap (toPrecyclicMap f) ≫ Y.mixedConeComparison =
      X.mixedConeComparison ≫ mixedComplexMap f :=
  MixedComplex.cofiberMap_comp_cofiberToOfContraction ..

end CyclicObject

end TauCeti
