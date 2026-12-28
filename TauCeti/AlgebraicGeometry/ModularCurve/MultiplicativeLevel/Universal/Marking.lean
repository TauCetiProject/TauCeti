/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Representability
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The universal marking of a Weierstrass curve

Let `W` be an elliptic Weierstrass curve over a ring `A` in which `M` is invertible. The closed
immersions of group schemes `μ_M ↪ W[M]` over `A`-algebras are represented by a finite étale
surjective scheme over `Spec A`, as the multiplicative level problem is relatively representable
(`ModuliProblem.multiplicativeLevelRelRepData`). This file states the result for marked Weierstrass
curves: there are a faithfully flat étale `A`-algebra `B` and a `μ_M`-marking of the base change of
`W` to `B` from which every `μ_M`-marking of every base change of `W` arises by base change along
exactly one homomorphism of `A`-algebras. In particular `W` acquires a marking over a faithfully
flat étale `A`-algebra. If `A` is an algebra over a ring `K`, the homomorphisms may be taken to be
homomorphisms of `K`-algebras.

## Main results

* `WeierstrassCurve.exists_universal_marking`: the universal marking.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.7 and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry WeierstrassCurve Opposite
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme TauCeti.AlgebraicGeometry.ModuliProblem

universe u

namespace TauCeti.MuMarkedWeierstrassCurve

variable {A : Type u} [CommRing A] {M : ℕ} [NeZero M]

section LevelStructure

variable {B D : Type u} [CommRing B] [Algebra A B] [CommRing D] [Algebra A D]

variable (A) in
-- A marking of an equation over an `A`-algebra, as a structure of the multiplicative level problem
-- over `Spec A`.
private noncomputable def levelStructure (V : WeierstrassCurve B) [V.IsElliptic]
    (α : (mu (Spec (.of B)) M).X ⟶ (V.toEllipticCurveGeom.torsion M).X) [hα : IsMonHom α]
    [hα' : IsClosedImmersion α.left] :
    (multiplicativeLevel (Spec (.of A)) M).obj (op (V.toEllObjOver A)) :=
  (multiplicativeLevelEquiv (V.toEllObjOver A)).symm ⟨α, hα, hα'⟩

-- A marked curve is carried to another by base change along `χ` exactly when the corresponding
-- arrow of `Ell/Spec A` pulls the one level structure back to the other.
private theorem map_mk_eq_mk_iff (χ : B →ₐ[A] D) {V : WeierstrassCurve B} [V.IsElliptic]
    {V' : WeierstrassCurve D} [V'.IsElliptic] (hV : V' = V.map (χ : B →+* D))
    {α : (mu (Spec (.of B)) M).X ⟶ (V.toEllipticCurveGeom.torsion M).X} [IsMonHom α]
    [IsClosedImmersion α.left]
    {γ : (mu (Spec (.of D)) M).X ⟶ (V'.toEllipticCurveGeom.torsion M).X} [IsMonHom γ]
    [IsClosedImmersion γ.left] :
    (⟨V, α⟩ : MuMarkedWeierstrassCurve B M).map (χ : B →+* D) = ⟨V', γ⟩ ↔
      (multiplicativeLevel _ M).map (toEllObjOverMap χ hV).op (levelStructure A V α) =
        levelStructure A V' γ := by
  have h : (⟨V, α⟩ : MuMarkedWeierstrassCurve B M).map (χ : B →+* D) =
      (⟨V, α⟩ : MuMarkedWeierstrassCurve B M).pullback V' (toEllObjOverMap χ hV).isPullback
        (toEllObjOverMap χ hV).zero_total := by
    rw [map_def]
    exact pullback_congr _ _ _ _ _ hV.symm (by simp)
  rw [h, levelStructure, levelStructure, Equiv.eq_symm_apply, Subtype.ext_iff,
    multiplicativeLevelEquiv_map, Equiv.apply_symm_apply]
  simp only [pullback, mk_inj]

end LevelStructure

end TauCeti.MuMarkedWeierstrassCurve

namespace WeierstrassCurve

open TauCeti TauCeti.MuMarkedWeierstrassCurve

variable {A : Type u} [CommRing A] {M : ℕ} [NeZero M] (W : WeierstrassCurve A) [W.IsElliptic]

-- The universal property of the marking which corresponds to the universal level structure, for a
-- scheme `P.rep _` of level structures which is isomorphic to `Spec B`.
private theorem existsUnique_map_eq (P : (multiplicativeLevel (Spec (.of A)) M).RelRepData)
    {B D : Type u} [CommRing B] [Algebra A B] [CommRing D] [Algebra A D]
    (e : Spec (.of B) ≅ (P.rep (W.toEllObjOver A)).left)
    (he : e.hom ≫ (P.rep (W.toEllObjOver A)).hom = Spec.map (CommRingCat.ofHom (algebraMap A B)))
    {β : (mu (Spec (.of B)) M).X ⟶ ((W.map (algebraMap A B)).toEllipticCurveGeom.torsion M).X}
    [IsMonHom β] [IsClosedImmersion β.left]
    (hβ : levelStructure A _ β = (multiplicativeLevel _ M).map
      (W.toEllObjOverBaseChangeIso A e he).hom.op (P.universal (W.toEllObjOver A)))
    (γ : (mu (Spec (.of D)) M).X ⟶ ((W.map (algebraMap A D)).toEllipticCurveGeom.torsion M).X)
    [IsMonHom γ] [IsClosedImmersion γ.left] :
    ∃! χ : B →ₐ[A] D, (⟨W.map (algebraMap A B), β⟩ : MuMarkedWeierstrassCurve B M).map
      (χ : B →+* D) = ⟨W.map (algebraMap A D), γ⟩ := by
  let j := W.toEllObjOverBaseChangeIso A e he
  let c := P.classify (W.toEllObjOverBaseChange A D) (levelStructure A _ γ)
  have hV (χ : B →ₐ[A] D) :
      W.map (algebraMap A D) = (W.map (algebraMap A B)).map (χ : B →+* D) := by
    rw [WeierstrassCurve.map_map, χ.comp_algebraMap]
  have hW (χ : B →ₐ[A] D) := W.toEllObjOverMap_comp_toEllObjOverBaseChange χ χ.comp_algebraMap
    (hV χ)
  -- `χ` carries the marking `β` to `γ` exactly when it gives the arrow classifying `γ`
  have key (χ : B →ₐ[A] D) : (⟨W.map (algebraMap A B), β⟩ : MuMarkedWeierstrassCurve B M).map
      (χ : B →+* D) = ⟨W.map (algebraMap A D), γ⟩ ↔ toEllObjOverMap χ (hV χ) ≫ j.hom = c := by
    rw [map_mk_eq_mk_iff χ (hV χ), hβ, ← Functor.map_comp_apply, ← op_comp]
    refine ⟨fun h ↦ P.hom_ext_universal ?_ (h.trans (P.map_classify_universal _ _).symm),
      fun h ↦ h ▸ P.map_classify_universal _ _⟩
    rw [Category.assoc, toEllObjOverBaseChangeIso_hom_comp, hW,
      P.classify_comp_baseChangeFunctorHom]
  obtain ⟨χ, hχ⟩ := exists_algHom_SpecMap_eq (R := A) (A := B) (c ≫ j.inv).base
    (c ≫ j.inv).base_structureMap
  have hχc : toEllObjOverMap χ (hV χ) = c ≫ j.inv :=
    EllObj.hom_ext_of_comp (W.toEllObjOverBaseChange A B)
      (by rw [hW, Category.assoc, toEllObjOverBaseChangeIso_inv_comp,
        P.classify_comp_baseChangeFunctorHom])
      ((toEllObjOverMap_base _ _).trans hχ)
  refine ⟨χ, (key χ).mpr ((Iso.eq_comp_inv j).mp hχc), fun χ' hχ' ↦ ?_⟩
  have h := congrArg EllObj.Hom.base (((Iso.eq_comp_inv j).mpr ((key χ').mp hχ')).trans hχc.symm)
  rw [toEllObjOverMap_base, toEllObjOverMap_base] at h
  exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective h))

/-- **The universal marking of a Weierstrass curve.** Let `W` be an elliptic Weierstrass curve over
a `K`-algebra `A` in which `M` is invertible. There are a faithfully flat étale `A`-algebra `B` and
a `μ_M`-marked curve `Y` over `B` with underlying curve the base change of `W` such that every
`μ_M`-marking of a base change `W.map ψ`, for a homomorphism `ψ : A →ₐ[K] D` of `K`-algebras, is the
base change of `Y` along exactly one homomorphism `B →ₐ[K] D` which extends `ψ`. -/
theorem exists_universal_marking (K : Type u) [CommRing K] [Algebra K A] (hM : IsUnit (M : A)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra K B) (_ : IsScalarTower K A B)
      (Y : MuMarkedWeierstrassCurve B M),
      Algebra.Etale A B ∧ Module.FaithfullyFlat A B ∧ Y.curve = W.map (algebraMap A B) ∧
      ∀ (D : Type u) [CommRing D] [Algebra K D] (ψ : A →ₐ[K] D) (Z : MuMarkedWeierstrassCurve D M),
        Z.curve = W.map (ψ : A →+* D) → ∃! χ : B →ₐ[K] D,
          χ.comp (IsScalarTower.toAlgHom K A B) = ψ ∧ Y.map (χ : B →+* D) = Z := by
  have hM' (b : Spec (.of A)) : (M : (Spec (.of A)).residueField b) ≠ 0 := by
    simpa using Scheme.intCast_residueField_ne_zero_of_isUnit (X := Spec (.of A)) (n := M)
      (by simpa using hM) b
  -- the scheme of markings of `W` is finite étale and surjective over `Spec A`, hence affine
  let P := multiplicativeLevelRelRepData hM'
  let T := P.rep (W.toEllObjOver A)
  have : IsFinite T.hom := P.hasProperty_iff.mp (hasProperty_isFinite_multiplicativeLevel hM' P) _
  have : Etale T.hom := P.hasProperty_iff.mp (hasProperty_etale_multiplicativeLevel hM' P) _
  have : Surjective T.hom :=
    P.hasProperty_iff.mp (hasProperty_surjective_multiplicativeLevel hM' P) _
  have : IsAffine T.left := isAffine_of_isAffineHom T.hom
  let B := Γ(T.left, ⊤)
  let e : Spec B ≅ T.left := T.left.isoSpec.symm
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ T.hom)
  let : Algebra A B := φ.hom.toAlgebra
  let : Algebra K B := .compHom B (algebraMap K A)
  have : IsScalarTower K A B := .of_algebraMap_eq' rfl
  let β := multiplicativeLevelEquiv _ ((multiplicativeLevel _ M).map
    (W.toEllObjOverBaseChangeIso A e hφ.symm).hom.op (P.universal (W.toEllObjOver A)))
  have : IsMonHom β.val := β.property.1
  have : IsClosedImmersion β.val.left := β.property.2
  have hβ : levelStructure A _ β.val = (multiplicativeLevel _ M).map
      (W.toEllObjOverBaseChangeIso A e hφ.symm).hom.op (P.universal (W.toEllObjOver A)) := by
    -- the subtype element which `levelStructure` builds from `β.val` is `β`
    rw [levelStructure]
    exact Equiv.symm_apply_apply _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨W.map (algebraMap A B), β.val⟩, ?_, ?_, rfl, ?_⟩
  · have : Etale (Spec.map φ) := by rw [hφ]; infer_instance
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
  · refine RingHom.faithfullyFlat_algebraMap_iff.mp
      ((flat_and_surjective_SpecMap_iff φ).mp ?_)
    rw [hφ]
    exact ⟨inferInstance, inferInstance⟩
  · rintro D _ _ ψ ⟨V, γ⟩ rfl
    -- the structure homomorphism of the `A`-algebra `D` is `ψ` by definition
    let : Algebra A D := (ψ : A →+* D).toAlgebra
    have : IsScalarTower K A D := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
    obtain ⟨χ, hχ, huniq⟩ := W.existsUnique_map_eq P e hφ.symm hβ γ
    refine ⟨χ.restrictScalars K, ⟨AlgHom.ext χ.commutes, hχ⟩, fun χ' h ↦ AlgHom.ext fun x ↦ ?_⟩
    -- `χ'` is also a homomorphism of `A`-algebras, with the same values
    exact DFunLike.congr_fun
      (huniq { (χ' : B →+* D) with commutes' := DFunLike.congr_fun h.1 } h.2) x

end WeierstrassCurve
