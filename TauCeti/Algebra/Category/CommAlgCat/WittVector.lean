/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.WittVector.MapEquiv
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Witt vectors of commutative algebras

Let `p` be a prime and `R` a commutative ring. The Witt vectors `W(S)` of a commutative `R`-algebra
`S` form a `W(R)`-algebra through `W(R) → W(S)`, functorially in `S` (`CommAlgCat.wittVector`).
The zeroth Witt coordinate `W(S) → S` is a natural map of `W(R)`-algebras, where `W(R)` acts on `S`
through `W(R) → R` (`CommAlgCat.wittVectorConstantCoeff`).

On the perfect `R`-algebras `S` of characteristic `p` the kernel of `W(S) → S` is `p W(S)`, so
reduction modulo `p` of `W(S)` is naturally `S` (`CommAlgCat.wittVectorReductionIso`).

## Main definitions

* `CommAlgCat.wittVector p R`: the functor `S ↦ W(S)` from `R`-algebras to `W(R)`-algebras.
* `CommAlgCat.wittVectorConstantCoeff p R`: the zeroth Witt coordinate `W(S) → S`.
* `CommAlgCat.isPerfectFpAlgebra p R`: the `R`-algebras in which `p = 0` and `x ↦ x ^ p` is
  bijective, including the zero ring.
* `CommAlgCat.wittVectorReductionIso p R`: on these, `W(S) ⧸ p W(S)` is naturally `S`.

## Main results

* `CommAlgCat.isPerfectFpAlgebra.isReduced`: such algebras are reduced.
* `CommAlgCat.injectiveLTensorSubtype_wittVector`: `W(S) ⊗ (p) → W(S)` is injective for `S`
  reduced.
* `CommAlgCat.map_algebraMap_wittVector_eq_top_iff`: when `p = 0` in `S`, an ideal of `W(R)`
  generates the unit ideal of `W(S)` exactly when its image in `R` generates the unit ideal of `S`.
* `CommAlgCat.ker_constantCoeff_eq_map_span`: on these, the kernel of `W(S) → S` is `p W(S)`.
-/

public section

open CategoryTheory

universe w u

namespace CommAlgCat

variable (p : ℕ) {R : Type u} [CommRing R]

/-- The perfect commutative `R`-algebras of characteristic `p`: those in which `p = 0` and
`x ↦ x ^ p` is bijective. The zero ring is included. -/
def isPerfectFpAlgebra : ObjectProperty (CommAlgCat.{w} R) :=
  fun S ↦ PerfectRing S p ∧ (p : S) = 0

variable {p}

/-- Unfolds `CommAlgCat.isPerfectFpAlgebra`. -/
theorem isPerfectFpAlgebra_iff {S : CommAlgCat.{w} R} :
    isPerfectFpAlgebra p S ↔ PerfectRing S p ∧ (p : S) = 0 :=
  Iff.rfl

/-- Over a base ring of characteristic `p`, only the bijectivity of `x ↦ x ^ p` has to be
checked. -/
theorem isPerfectFpAlgebra_iff_perfectRing [CharP R p] {S : CommAlgCat.{w} R} :
    isPerfectFpAlgebra p S ↔ PerfectRing S p := by
  refine isPerfectFpAlgebra_iff.trans (and_iff_left ?_)
  rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero]

/-- A perfect `R`-algebra of characteristic `p` is reduced. -/
theorem isPerfectFpAlgebra.isReduced {S : CommAlgCat.{w} R} (hS : isPerfectFpAlgebra p S) :
    IsReduced S :=
  have := hS.1
  TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero hS.2

variable (p) [Fact p.Prime] (R)

local notation "𝕎" => WittVector p

-- The body is exposed so that the rings `(wittVector p R).obj S` are seen to be `W(S)`.
/-- The functor `S ↦ W(S)` from commutative `R`-algebras to commutative `W(R)`-algebras, where
`W(R)` acts on `W(S)` through `W(R) → W(S)`. -/
@[expose]
noncomputable def wittVector : CommAlgCat.{w} R ⥤ CommAlgCat.{w} (𝕎 R) where
  obj S :=
    letI := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
    of (𝕎 R) (𝕎 S)
  map {S T} φ :=
    letI := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
    letI := (WittVector.map (p := p) (algebraMap R T)).toAlgebra
    ofHom ((φ.hom : S →+* T).wittVectorMapAlgHom fun x ↦ by
      ext n
      simp [RingHom.algebraMap_toAlgebra, WittVector.map_coeff])
  map_id S := by
    let := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
    ext1
    exact DFunLike.ext _ _ fun x ↦ (RingHom.wittVectorMapAlgHom_apply _ _ x).trans
      congr($(WittVector.map_id S) x)
  map_comp {S T U} φ ψ := by
    let := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
    let := (WittVector.map (p := p) (algebraMap R T)).toAlgebra
    let := (WittVector.map (p := p) (algebraMap R U)).toAlgebra
    ext1
    exact DFunLike.ext _ _ fun x ↦ (RingHom.wittVectorMapAlgHom_apply _ _ x).trans <|
      congr($(WittVector.map_comp φ.hom.toRingHom ψ.hom.toRingHom) x).trans <|
        .symm <| (RingHom.wittVectorMapAlgHom_apply _ _ _).trans <|
          congrArg _ (RingHom.wittVectorMapAlgHom_apply _ _ x)

variable {R}

/-- `W(R)` acts on `W(S)` through `W(R) → W(S)`. -/
@[simp]
theorem algebraMap_wittVector_obj (S : CommAlgCat.{w} R) (x : 𝕎 R) :
    algebraMap (𝕎 R) ((wittVector p R).obj S) x = WittVector.map (algebraMap R S) x :=
  (rfl)

/-- The functor `S ↦ W(S)` acts on morphisms by functoriality of Witt vectors. -/
@[simp]
theorem wittVector_map_hom_apply {S T : CommAlgCat.{w} R} (φ : S ⟶ T) (x : 𝕎 S) :
    ((wittVector p R).map φ).hom x = WittVector.map (φ.hom : S →+* T) x :=
  letI := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
  letI := (WittVector.map (p := p) (algebraMap R T)).toAlgebra
  RingHom.wittVectorMapAlgHom_apply (φ.hom : S →+* T) _ x

variable {p} in
/-- For a reduced `R`-algebra `S`, the map `W(S) ⊗ (p) → W(S) ⊗ W(R)` over `W(R)` is injective,
since `p` is a nonzerodivisor of `W(S)`. -/
theorem injectiveLTensorSubtype_wittVector {S : CommAlgCat.{w} R} [IsReduced S] :
    (Ideal.span {(p : 𝕎 R)}).injectiveLTensorSubtype ((wittVector p R).obj S) := by
  rw [Ideal.injectiveLTensorSubtype_iff, LinearMap.lTensor_inj_iff_rTensor_inj]
  refine IsSMulRegular.span_singleton_subtype_rTensor_injective ?_
  have hp := WittVector.p_mem_nonZeroDivisors_of_isReduced (p := p) (R := S)
  refine .of_right_eq_zero_of_smul fun x hx ↦ ?_
  rw [Algebra.smul_def, map_natCast] at hx
  exact (mem_nonZeroDivisors_iff.1 hp).1 x hx

variable (R)

/-- The zeroth Witt coordinate `W(S) → S`, as a natural map of `W(R)`-algebras. Here `W(R)` acts on
`S` through the zeroth Witt coordinate `W(R) → R`. -/
noncomputable def wittVectorConstantCoeff :
    wittVector.{w} p R ⟶ restrictScalars (WittVector.constantCoeff : 𝕎 R →+* R) where
  app S :=
    letI := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
    letI := Algebra.compHom S (WittVector.constantCoeff : 𝕎 R →+* R)
    ofHom { (WittVector.constantCoeff : 𝕎 S →+* S) with
      commutes' x := WittVector.map_coeff (algebraMap R S) x 0 }
  naturality S T φ := by
    ext1
    exact DFunLike.ext _ _ fun x ↦ (congrArg WittVector.constantCoeff
      (wittVector_map_hom_apply p φ x)).trans (WittVector.map_coeff (φ.hom : S →+* T) x 0)

variable {R}

/-- The component of `wittVectorConstantCoeff` at `S` is the zeroth Witt coordinate. -/
@[simp]
theorem wittVectorConstantCoeff_app_hom_apply (S : CommAlgCat.{w} R) (x : 𝕎 S) :
    ((wittVectorConstantCoeff p R).app S).hom x = WittVector.constantCoeff x :=
  (rfl)

/-- The zeroth Witt coordinate `W(S) → S` is surjective. -/
theorem wittVectorConstantCoeff_app_hom_surjective (S : CommAlgCat.{w} R) :
    Function.Surjective ((wittVectorConstantCoeff p R).app S).hom :=
  fun y ↦ (WittVector.constantCoeff_surjective p y).imp fun x hx ↦
    (wittVectorConstantCoeff_app_hom_apply p S x).trans hx

variable {p}

/-- For an `R`-algebra `S` in which `p = 0`, an ideal of `W(R)` generates the unit ideal of `W(S)`
exactly when its image in `R` generates the unit ideal of `S`. -/
theorem map_algebraMap_wittVector_eq_top_iff {S : CommAlgCat.{w} R} (hS : (p : S) = 0)
    {I : Ideal (𝕎 R)} :
    I.map (algebraMap (𝕎 R) ((wittVector p R).obj S)) = ⊤ ↔
      (I.map WittVector.constantCoeff).map (algebraMap R S) = ⊤ := by
  have hcomp : (algebraMap R S).comp WittVector.constantCoeff =
      (WittVector.constantCoeff : 𝕎 S →+* S).comp (WittVector.map (algebraMap R S)) :=
    RingHom.ext fun x ↦ (WittVector.map_coeff _ x 0).symm
  have halg : algebraMap (𝕎 R) ((wittVector p R).obj S) = WittVector.map (algebraMap R S) :=
    RingHom.ext (algebraMap_wittVector_obj p S)
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, halg]
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton ((wittVector p R).obj S) :=
      ⟨fun x y ↦ WittVector.ext fun n ↦ Subsingleton.elim _ _⟩
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hS
  exact WittVector.map_constantCoeff_eq_top_iff.symm

/-- For a perfect `R`-algebra `S` of characteristic `p`, the kernel of `W(S) → S` is generated by
`p`. -/
theorem ker_constantCoeff_eq_map_span {S : CommAlgCat.{w} R} (hS : isPerfectFpAlgebra p S) :
    RingHom.ker (WittVector.constantCoeff : 𝕎 S →+* S) =
      (Ideal.span {(p : 𝕎 R)}).map (WittVector.map (algebraMap R S)) := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (𝕎 S) := ⟨fun x y ↦ WittVector.ext fun n ↦ Subsingleton.elim _ _⟩
    exact Subsingleton.elim _ _
  · have := hS.1
    have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hS.2
    exact WittVector.ker_constantCoeff

/-- The value of `wittVectorReductionIso` at a perfect `R`-algebra `S`. -/
private noncomputable def wittVectorReductionObjIso (S : CommAlgCat.{w} R)
    (hS : isPerfectFpAlgebra p S) :
    (reduction (Ideal.span {(p : 𝕎 R)})).obj ((wittVector p R).obj S) ≅
      (restrictScalars WittVector.constantCoeff).obj S :=
  letI := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
  letI := Algebra.compHom S (WittVector.constantCoeff : 𝕎 R →+* R)
  letI f : 𝕎 S →ₐ[𝕎 R] S := ((wittVectorConstantCoeff p R).app S).hom
  isoMk ((Ideal.quotientEquivAlgOfEq (𝕎 R) (ker_constantCoeff_eq_map_span hS).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) (WittVector.constantCoeff_surjective p)))

/-- `wittVectorReductionObjIso` sends the class of `x` to its zeroth coordinate. -/
private theorem wittVectorReductionObjIso_hom_hom_mk (S : CommAlgCat.{w} R)
    (hS : isPerfectFpAlgebra p S) (x : 𝕎 S) :
    (wittVectorReductionObjIso S hS).hom.hom (Ideal.Quotient.mk ((Ideal.span {(p : 𝕎 R)}).map
        (algebraMap (𝕎 R) ((wittVector p R).obj S))) x) = WittVector.constantCoeff x :=
  letI := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
  letI := Algebra.compHom S (WittVector.constantCoeff : 𝕎 R →+* R)
  letI f : 𝕎 S →ₐ[𝕎 R] S := ((wittVectorConstantCoeff p R).app S).hom
  (congrArg (Ideal.quotientKerAlgEquivOfSurjective (f := f) (WittVector.constantCoeff_surjective p))
    (Ideal.quotientEquivAlgOfEq_mk (𝕎 R) (ker_constantCoeff_eq_map_span hS).symm x)).trans <|
  (Ideal.quotientKerAlgEquivOfSurjective_mk _ x).trans
    (wittVectorConstantCoeff_app_hom_apply p S x)

variable (p R)

/-- **Reduction modulo `p` of the Witt vectors.** On perfect `R`-algebras `S` of characteristic
`p`, the zeroth Witt coordinate identifies `W(S) ⧸ p W(S)` with `S`, naturally in `S`. -/
noncomputable def wittVectorReductionIso :
    (isPerfectFpAlgebra.{w} (R := R) p).ι ⋙ wittVector p R ⋙
        reduction (Ideal.span {(p : 𝕎 R)}) ≅
      (isPerfectFpAlgebra p).ι ⋙ restrictScalars WittVector.constantCoeff :=
  NatIso.ofComponents (fun S ↦ wittVectorReductionObjIso S.obj S.property)
    fun {S T} φ ↦ by
      ext1
      refine DFunLike.ext _ _ fun x ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      calc
        _ = WittVector.constantCoeff (((wittVector p R).map φ.hom).hom x) :=
          (congrArg (wittVectorReductionObjIso T.obj T.property).hom.hom
            (reduction_map_hom_mk _ ((wittVector p R).map φ.hom) x)).trans
              (wittVectorReductionObjIso_hom_hom_mk T.obj T.property _)
        _ = φ.hom.hom (WittVector.constantCoeff x) :=
          congr($((wittVectorConstantCoeff p R).naturality φ.hom).hom x)
        _ = _ := congrArg φ.hom.hom (wittVectorReductionObjIso_hom_hom_mk S.obj S.property x).symm

variable {p R}

/-- The isomorphism `W(S) ⧸ p W(S) ≅ S` sends the class of `x` to its zeroth coordinate. Not
`@[simp]`: `simp` first unfolds the composite functors in the type of the left-hand side. -/
theorem wittVectorReductionIso_hom_app_hom_mk
    (S : (isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory) (x : 𝕎 S.obj) :
    ((wittVectorReductionIso p R).hom.app S).hom (Ideal.Quotient.mk ((Ideal.span {(p : 𝕎 R)}).map
        (algebraMap (𝕎 R) ((wittVector p R).obj S.obj))) x) =
      WittVector.constantCoeff x :=
  wittVectorReductionObjIso_hom_hom_mk S.obj S.property x

/-- The isomorphism `S ≅ W(S) ⧸ p W(S)` sends the zeroth coordinate of `x` to the class of `x`. -/
theorem wittVectorReductionIso_inv_app_hom_constantCoeff
    (S : (isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory) (x : 𝕎 S.obj) :
    ((wittVectorReductionIso p R).inv.app S).hom (WittVector.constantCoeff x) =
      Ideal.Quotient.mk ((Ideal.span {(p : 𝕎 R)}).map
        (algebraMap (𝕎 R) ((wittVector p R).obj S.obj))) x :=
  (congrArg _ (wittVectorReductionIso_hom_app_hom_mk S x).symm).trans
    (inv_hom_apply ((wittVectorReductionIso p R).app S) _)

/-- The zeroth Witt coordinate `W(S) → S` is the quotient map to `W(S) ⧸ p W(S)` followed by the
isomorphism with `S`. -/
@[simp]
theorem wittVectorReductionIso_hom_app_hom_comp_mkₐ
    (S : (isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory) :
    ((wittVectorReductionIso p R).hom.app S).hom.comp (Ideal.Quotient.mkₐ (𝕎 R)
        ((Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)))) =
      ((wittVectorConstantCoeff p R).app S.obj).hom :=
  DFunLike.ext _ _ (wittVectorReductionIso_hom_app_hom_mk S)

end CommAlgCat
