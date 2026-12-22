/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# The Tate–Shafarevich group of an abelian variety

Let `A` be an abelian variety over a number field `K`. The **Tate–Shafarevich group** `Ш(A/K)` is
the group of classes in `H¹(K, A(Kˢ))` which restrict to zero in `H¹(K_v, A(Kˢ))` for every place
`v` of `K`, finite or infinite. It is Mathlib's `ContinuousCohomology.tateShafarevich` for the
discrete Galois module `A(Kˢ)`, in degree one, over the completions of `K` at all of its places.

The local cohomology here has coefficients in the fixed module `A(Kˢ)`, on which the Galois group
of `K_v` acts through that of `K`. The classical definition uses the module `A(K_vˢ)` instead. The
two agree because `H¹(K_v, A(Kˢ)) → H¹(K_v, A(K_vˢ))` is an isomorphism, which is not proved here;
see Milne, *Arithmetic Duality Theorems*, I, Remark 3.10.

A homomorphism `A ⟶ B` induces `Ш(A/K) → Ш(B/K)`, functorially, and `[n]` induces multiplication
by `n`.

## Main definitions

* `AbelianVariety.pointRep`: the module `A(Kˢ)` as a representation of `G_K`.
* `AbelianVariety.pointRepMap`: the map of representations of a homomorphism `A ⟶ B`.
* `AbelianVariety.pointRepH1Equiv`: the comparison with cocycle classes for the action of
  `Gal(Kˢ/K)` on `A(Kˢ)`.
* `AbelianVariety.sha`: the Tate–Shafarevich group `Ш(A/K)`.
* `AbelianVariety.shaMap`: the map `Ш(A/K) → Ш(B/K)` of a homomorphism `A ⟶ B`.

## Main results

* `AbelianVariety.mem_sha_iff`: membership is triviality at every place.
* `AbelianVariety.sha_eq_ker_pi`: `Ш(A/K)` is the kernel of the map to the product of the local
  cohomology groups.
* `AbelianVariety.uniqueShaTrivial`: the trivial abelian variety has `Ш = 0`.
* `AbelianVariety.shaMap_mulBy`: `[n]` acts on `Ш(A/K)` as multiplication by `n`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3, Remark 3.10, and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology TauCeti.GlobalNumberFields

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K) {B C : AbelianVariety K}

/-! ### The representation on geometric points -/

/-- **The discrete Galois module `A(Kˢ)`**, as a topological representation over `ℤ` of the
absolute Galois group of `K`, acting through the restriction of automorphisms to `Kˢ`. -/
def pointRep : TopRep.{u} ℤ (Field.absoluteGaloisGroup K) :=
  galRepOfModule ℤ K (A.PointCoeff K)

/-- The underlying group of `A.pointRep` is `A(Kˢ)`. -/
def pointRepEquiv : A.PointCoeff K ≃+ A.pointRep.V :=
  galRepOfModuleEquiv ℤ K (A.PointCoeff K)

/-- The Galois action on `A.pointRep` is the action on `A(Kˢ)` of the restriction to `Kˢ`. -/
@[simp]
theorem pointRepEquiv_smul (g : Field.absoluteGaloisGroup K) (P : A.PointCoeff K) :
    A.pointRepEquiv (absoluteGaloisGroupRestrictEquiv K g • P) =
      A.pointRep.ρ g (A.pointRepEquiv P) :=
  galRepOfModuleEquiv_smul ℤ K _ g P

/-- `H¹(K, A)` as classes of continuous cocycles on `Gal(Kˢ/K)` with values in `A(Kˢ)`. -/
def pointRepH1Equiv :
    H1 (AbsoluteGaloisGroup K) (A.PointCoeff K) ≃+ continuousCohomology 1 A.pointRep :=
  galRepOfModuleH1Equiv ℤ K (A.PointCoeff K)

variable {A}

/-- **The map of representations `A(Kˢ) → B(Kˢ)`** of a homomorphism `φ : A ⟶ B`. -/
def pointRepMap (φ : A ⟶ B) : A.pointRep ⟶ B.pointRep :=
  galRepOfModuleMap (pointCoeffMap K φ).toAddMonoidHom.toIntLinearMap
    fun g P ↦ map_smul (pointCoeffMap K φ) g P

/-- `pointRepMap φ` is the map induced by `φ` on `A(Kˢ)`. -/
@[simp]
theorem pointRepMap_hom_pointRepEquiv (φ : A ⟶ B) (P : A.PointCoeff K) :
    (pointRepMap φ).hom (A.pointRepEquiv P) = B.pointRepEquiv (pointCoeffMap K φ P) :=
  galRepOfModuleMap_hom_galRepOfModuleEquiv _ _ P

/-- Morphisms out of `A.pointRep` are determined by their values on `A(Kˢ)`. -/
theorem pointRep_hom_ext {X : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)} {f g : A.pointRep ⟶ X}
    (h : ∀ P, f.hom (A.pointRepEquiv P) = g.hom (A.pointRepEquiv P)) : f = g :=
  galRepOfModule_hom_ext h

@[simp]
theorem pointRepMap_id : pointRepMap (𝟙 A) = 𝟙 A.pointRep :=
  pointRep_hom_ext fun P ↦ by
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_id]
    rfl

/-- The map of representations is functorial in the abelian variety. -/
theorem pointRepMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    pointRepMap (φ ≫ ψ) = pointRepMap φ ≫ pointRepMap ψ :=
  pointRep_hom_ext fun P ↦ by
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_comp]
    exact ((congrArg _ (pointRepMap_hom_pointRepEquiv φ P)).trans
      (pointRepMap_hom_pointRepEquiv ψ _)).symm

/-- The endomorphism `[n]` acts on `A(Kˢ)` as multiplication by `n`. -/
@[simp]
theorem pointRepMap_mulBy (n : ℤ) : pointRepMap (mulBy A n) = n • 𝟙 A.pointRep :=
  pointRep_hom_ext fun P ↦ by
    -- Evaluation at a point is additive on morphisms, so it commutes with multiples.
    let ev : (A.pointRep ⟶ A.pointRep) →+ A.pointRep.V :=
      AddMonoidHom.mk' (fun f ↦ f.hom (A.pointRepEquiv P)) fun _ _ ↦ rfl
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_mulBy, map_zsmul]
    exact (map_zsmul ev n (𝟙 _)).symm

/-! ### The Tate–Shafarevich group -/

section NumberField

variable [NumberField K]

variable (A) in
/-- **The Tate–Shafarevich group `Ш(A/K)`** of an abelian variety over a number field: the classes
in `H¹(K, A(Kˢ))` which vanish in `H¹(K_v, A(Kˢ))` for all places `v` of `K`, finite and
infinite. -/
def sha : AddSubgroup (continuousCohomology 1 A.pointRep) :=
  ContinuousCohomology.tateShafarevich (fun v : Place K ↦ v.Completion) A.pointRep 1

variable (A) in
/-- `Ш(A/K)` is Mathlib's Tate–Shafarevich group of the Galois module `A(Kˢ)`. -/
theorem sha_eq_tateShafarevich :
    A.sha = ContinuousCohomology.tateShafarevich (fun v : Place K ↦ v.Completion) A.pointRep 1 :=
  (rfl)

/-- **A class lies in `Ш(A/K)` exactly when it is trivial at every place of `K`.** -/
theorem mem_sha_iff {x : continuousCohomology 1 A.pointRep} :
    x ∈ A.sha ↔ ∀ v : Place K, (ContinuousCohomology.resMap
      (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 1).hom x = 0 :=
  ContinuousCohomology.mem_tateShafarevich _ _ _ _

variable (A) in
/-- **`Ш(A/K)` is the kernel of the localization map** `H¹(K, A) → ∏ᵥ H¹(K_v, A)`. -/
theorem sha_eq_ker_pi :
    A.sha = (AddMonoidHom.pi fun v : Place K ↦ (ContinuousCohomology.resMap
      (Field.absoluteGaloisGroup.map (algebraMap K v.Completion))
        (𝟙 (A.pointRep.res _)) 1).hom.toAddMonoidHom).ker :=
  ContinuousCohomology.tateShafarevich_eq_ker_pi _ _ _

/-- In a commutative square of topological modules, an element killed by one side is killed by the
other composite. -/
private theorem hom_hom_eq_zero_of_comp_eq {X Y Z W : TopModuleCat.{u} ℤ} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ W} {d : W ⟶ Z} (h : a ≫ b = c ≫ d) {x : X} (hx : c.hom x = 0) :
    b.hom (a.hom x) = 0 :=
  (congr($(h).hom x)).trans ((congrArg d.hom hx).trans (map_zero d.hom))

/-- The map on `H¹(K, -)` of a homomorphism preserves the everywhere locally trivial classes. -/
theorem map_mem_sha (φ : A ⟶ B) {x : continuousCohomology 1 A.pointRep} (hx : x ∈ A.sha) :
    ((continuousCohomologyFunctor _ _ 1).map (pointRepMap φ)).hom x ∈ B.sha := by
  rw [mem_sha_iff] at hx ⊢
  intro v
  have h := (ContinuousCohomology.resNatTrans ℤ
    (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) 1).naturality (pointRepMap φ)
  rw [ContinuousCohomology.resNatTrans_app_eq_resMap,
    ContinuousCohomology.resNatTrans_app_eq_resMap] at h
  exact hom_hom_eq_zero_of_comp_eq h (hx v)

/-- **The map `Ш(A/K) → Ш(B/K)`** of a homomorphism `φ : A ⟶ B`. -/
def shaMap (φ : A ⟶ B) : A.sha →+ B.sha :=
  (((continuousCohomologyFunctor _ _ 1).map (pointRepMap φ)).hom.toAddMonoidHom.comp
    A.sha.subtype).codRestrict _ fun x ↦ map_mem_sha φ x.property

/-- `shaMap φ` is the restriction of the map induced by `φ` on `H¹(K, -)`. -/
@[simp]
theorem coe_shaMap (φ : A ⟶ B) (x : A.sha) :
    (shaMap φ x : continuousCohomology 1 B.pointRep) =
      ((continuousCohomologyFunctor _ _ 1).map (pointRepMap φ)).hom
        (x : continuousCohomology 1 A.pointRep) :=
  (rfl)

@[simp]
theorem shaMap_id : shaMap (𝟙 A) = .id A.sha :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_shaMap, pointRepMap_id, CategoryTheory.Functor.map_id]
    rfl

/-- `Ш` is functorial in the abelian variety. -/
theorem shaMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    shaMap (φ ≫ ψ) = (shaMap ψ).comp (shaMap φ) :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_shaMap, pointRepMap_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- **The endomorphism `[n]` acts on `Ш(A/K)` as multiplication by `n`.** -/
@[simp]
theorem shaMap_mulBy (n : ℤ) (x : A.sha) : shaMap (mulBy A n) x = n • x := by
  -- Evaluation at a class is additive on morphisms, so it commutes with multiples.
  let ev : (continuousCohomology 1 A.pointRep ⟶ continuousCohomology 1 A.pointRep) →+
      continuousCohomology 1 A.pointRep :=
    AddMonoidHom.mk' (fun f ↦ f.hom (x : continuousCohomology 1 A.pointRep)) fun _ _ ↦ rfl
  refine Subtype.ext ?_
  rw [coe_shaMap, pointRepMap_mulBy, Functor.map_zsmul, CategoryTheory.Functor.map_id]
  exact map_zsmul ev n (𝟙 _)

/-- **The trivial abelian variety has trivial Tate–Shafarevich group.** -/
instance uniqueShaTrivial : Unique (trivial K).sha where
  default := 0
  uniq x := Subtype.ext <| by
    obtain ⟨y, hy⟩ := (trivial K).pointRepH1Equiv.surjective (x : continuousCohomology 1 _)
    rw [← hy, Subsingleton.elim y 0, map_zero]
    rfl

end NumberField

end TauCeti.AlgebraicGeometry.AbelianVariety
