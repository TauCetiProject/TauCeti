/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic
import all TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic

/-!
# Genuine inverse bimodule witnesses

Both inverse products and equivalences are retained in the handedness of Kong–Zheng, 2.4.4.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
public section

open CategoryTheory.Center.MoritaWitnessComposition.Internal
open CategoryTheory.Center.MoritaWitnessComposition

namespace CategoryTheory.Center.MoritaWitnessComposition.InverseWitness

variable {K C D M R U V TL TR : Type*} [Semiring K]
  [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  [Category M] [Category R] [Category U] [Category V] [Category TL] [Category TR]
  [Preadditive C] [Preadditive D] [Preadditive M] [Preadditive R]
  [Preadditive U] [Preadditive V]
  [Linear K C] [Linear K D] [Linear K M] [Linear K R] [Linear K U] [Linear K V]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M] [MonoidalLeftAction (D × Cᴹᵒᵖ) R]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) U] [MonoidalLeftAction (D × Dᴹᵒᵖ) V]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) C] [MonoidalLeftAction (D × Dᴹᵒᵖ) D]

-- Data for applying the categorical comparison to the FINITE inverse witnesses
-- of KZ Definition 2.4.3, printed/PDF p.10. R is the actual D–C bimodule;
-- U=M⊠D R and V=R⊠C M are BOTH original representing products. Their
-- equivalences are native bimodule equivalences, not numerical substitutes.
-- No finiteness assertion or KZ braided equivalence is proved by this record.
-- In particular this makes no extension of KZ (3.8) beyond its indecomposable
-- middle multitensor-category hypothesis (printed pp.18–19, Remark 3.1.9).
/-- Both original inverse products and genuine inverse bimodule equivalences. -/
structure GivenInverseWitness where
  /-- The original centre embeddings on the specified witness. -/
  actions : CentreActions (K := K) (C := C) (D := D) (M := M)
  /-- The original centre embeddings on the inverse witness. -/
  inverseActions : CentreActions (K := K) (C := D) (D := C) (M := R)
  /-- The specified regular centre embeddings on the first category. -/
  regularC : CentreActions (K := K) (C := C) (D := C) (M := C)
  /-- The specified regular centre embeddings on the second category. -/
  regularD : CentreActions (K := K) (C := D) (D := D) (M := D)
  /-- The centre embeddings on the first inverse product. -/
  productC : CentreActions (K := K) (C := C) (D := C) (M := U)
  /-- The centre embeddings on the second inverse product. -/
  productD : CentreActions (K := K) (C := D) (D := D) (M := V)
  /-- The given left generator action on balanced transformations. -/
  leftProduct : GivenProduct (T := TL) actions inverseActions productC
  /-- The given right generator action on balanced transformations. -/
  rightProduct : GivenProduct (T := TR) inverseActions actions productD
  /-- The native bimodule equivalence from the first inverse product. -/
  equivalenceC : TauCeti.ModuleFunctor K (C × Cᴹᵒᵖ) U C
  /-- The native bimodule equivalence from the second inverse product. -/
  equivalenceD : TauCeti.ModuleFunctor K (D × Dᴹᵒᵖ) V D
  genuineC : equivalenceC.toFunctor.IsEquivalence
  genuineD : equivalenceD.toFunctor.IsEquivalence

attribute [instance] GivenInverseWitness.genuineC GivenInverseWitness.genuineD

-- Use equivalenceC.inv/unitIso/counitIso and equivalenceD.inv/unitIso/counitIso
-- directly. KZ Prop. 2.4.4 has Z(C) → FunC|D(M, M) ← Z(D); the two centre
-- embeddings are actions.left and actions.right, with both product actions.

end CategoryTheory.Center.MoritaWitnessComposition.InverseWitness

open CategoryTheory.Center.MoritaWitnessComposition.Internal
open CategoryTheory.Center.MoritaWitnessComposition
open CategoryTheory.Center.MoritaWitnessComposition.InverseWitness

namespace CategoryTheory.Center.MoritaWitnessComposition.InverseComparison

variable {K C D E M N R S U V W Z P TL TR TN TS T : Type*} [Semiring K]
  [Category C] [Category D] [Category E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [Category M] [Category N] [Category R] [Category S]
  [Category U] [Category V] [Category W] [Category Z] [Category P]
  [Category TL] [Category TR] [Category TN] [Category TS] [Category T]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [Preadditive M] [Preadditive N] [Preadditive R] [Preadditive S]
  [Preadditive U] [Preadditive V] [Preadditive W] [Preadditive Z] [Preadditive P]
  [Linear K C] [Linear K D] [Linear K E]
  [Linear K M] [Linear K N] [Linear K R] [Linear K S]
  [Linear K U] [Linear K V] [Linear K W] [Linear K Z] [Linear K P]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M] [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (D × Cᴹᵒᵖ) R] [MonoidalLeftAction (E × Dᴹᵒᵖ) S]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) U] [MonoidalLeftAction (D × Dᴹᵒᵖ) V]
  [MonoidalLeftAction (D × Dᴹᵒᵖ) W] [MonoidalLeftAction (E × Eᴹᵒᵖ) Z]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) P]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) C] [MonoidalLeftAction (D × Dᴹᵒᵖ) D]
  [MonoidalLeftAction (E × Eᴹᵒᵖ) E]

variable
  (first : GivenInverseWitness (K := K) (C := C) (D := D) (M := M)
    (R := R) (U := U) (V := V) (TL := TL) (TR := TR))
  (second : GivenInverseWitness (K := K) (C := D) (D := E) (M := N)
    (R := S) (U := W) (V := Z) (TL := TN) (TR := TS))
  {H : CentreActions (K := K) (C := C) (D := E) (M := P)}

-- Apply the SAME actual construction to consecutive finite Morita witnesses
-- supplied by KZ Definition 2.4.3 / Proposition 2.4.4. The types retain both
-- genuine inverse bimodules, all FOUR inverse products, and their native
-- equivalences. No inverse category or product is replaced by a numerical
-- invariant, and no new braided equivalence or extension of (3.8) is asserted.
example
    (productData : GivenProduct (T := T) first.actions second.actions H)
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (first.actions.left.obj z).obj ≅ (first.actions.right.obj w).obj)
    (η : (second.actions.left.obj w).obj ≅ (second.actions.right.obj v).obj)
    (m : M) (n : N) :
    (productData.comparison z w v θ η).hom.val.app (productData.q.obj (m, n)) =
      (productData.nativeLeftIso z).hom.app (m, n) ≫
        productData.q.map (Prod.mkHom (θ.hom.val.app m) (𝟙 n)) ≫
        (productData.nativeSlide w).hom.app (m, n) ≫
        productData.q.map (Prod.mkHom (𝟙 m) (η.hom.val.app n)) ≫
        (productData.nativeRightIso v).inv.app (m, n) :=
  productData.native_bare_generator z w v θ η m n

end CategoryTheory.Center.MoritaWitnessComposition.InverseComparison
