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

/-!
# The universal marking of a Weierstrass curve

Let `W` be an elliptic Weierstrass curve over a ring `A` in which `M` is invertible. The closed
immersions of group schemes `μ_M ↪ W[M]` over `A`-algebras are represented by a finite étale
surjective scheme over `Spec A`, as the multiplicative level problem is relatively representable
(`ModuliProblem.multiplicativeLevelRelRepData`). This file states the result for marked Weierstrass
curves: there are a faithfully flat étale homomorphism `A →+* B` and a `μ_M`-marking of the base
change of `W` to `B` from which every `μ_M`-marking of every base change of `W` arises by base
change. In particular `W` acquires a marking over a faithfully flat étale `A`-algebra.

## Main results

* `TauCeti.MuMarkedWeierstrassCurve.exists_universal_marking`: the universal marking.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.7 and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry WeierstrassCurve Opposite
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme TauCeti.AlgebraicGeometry.ModuliProblem

universe u

namespace TauCeti.MuMarkedWeierstrassCurve

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] {M : ℕ} [NeZero M]

-- An elliptic Weierstrass curve `V` over an `A`-algebra as an object of `Ell/Spec A`.
private noncomputable abbrev algObj (φ : A →+* B) (V : WeierstrassCurve B) [V.IsElliptic] :
    EllObj (Spec (.of A)) :=
  ⟨_, Spec.map (CommRingCat.ofHom φ), V.toEllipticCurveGeom⟩

variable (W : WeierstrassCurve A) [W.IsElliptic]

-- The base change of `W` along `φ`, as an arrow of `Ell/Spec A`.
private noncomputable abbrev algObjHom (φ : A →+* B) : algObj φ (W.map φ) ⟶ W.toEllObj where
  base := Spec.map (CommRingCat.ofHom φ)
  base_structureMap := Category.comp_id _
  total := _
  isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ

-- The base change along `χ : B →+* D` of a marked curve over `B` with underlying curve `W.map φ` is
-- its pullback along any arrow over `W`, and over `Spec χ`, from the base change of `W` to `D`.
private theorem map_mk_eq_pullback {φ : A →+* B} {χ : B →+* D}
    {α : (mu (Spec (.of B)) M).X ⟶ ((W.map φ).toEllipticCurveGeom.torsion M).X} [IsMonHom α]
    [IsClosedImmersion α.left] (k : algObj (χ.comp φ) (W.map (χ.comp φ)) ⟶ algObj φ (W.map φ))
    (hk : k.base = Spec.map (CommRingCat.ofHom χ))
    (h : k ≫ algObjHom W φ = algObjHom W (χ.comp φ)) :
    (⟨W.map φ, α⟩ : MuMarkedWeierstrassCurve B M).map χ =
      (⟨W.map φ, α⟩ : MuMarkedWeierstrassCurve B M).pullback (W.map (χ.comp φ)) k.isPullback
        k.zero_total := by
  have h' := congrArg EllObj.Hom.total h
  rw [EllObj.comp_total] at h'
  have h2 := k.isPullback.w
  rw [map_def]
  refine pullback_congr _ _ _ _ _ (W.map_map φ χ) ?_
  dsimp only at h' h2 ⊢
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← eqToHom_comp_iff (congrArg projModel (W.map_map φ χ).symm)]
  -- two morphisms to the model of `W.map φ` agree if they agree over `Spec B` and over `W`
  refine (comp_projModelBaseChange_eq_iff _ _ ?_).mp ?_
  · rw [Category.assoc, projModelBaseChange_projModelOver, Category.assoc, Category.assoc,
      toEllipticCurveGeomIso_hom_projModelOver, h2, hk, Iso.eq_inv_comp,
      reassoc_of% eqToHom_projModelOver (W.map_map φ χ).symm,
      toEllipticCurveGeomIso_hom_projModelOver_assoc]
  · rw [← cancel_mono W.toEllipticCurveGeomIso.inv]
    simp only [Category.assoc]
    rw [h', Iso.inv_hom_id_assoc, projModelBaseChange_comp]
    simp only [Category.assoc]

-- The base change of `W` to an affine scheme `T` over `Spec A`, as an object of `Ell/Spec A`, is
-- isomorphic to the base change of `W` along the corresponding ring homomorphism.
private theorem exists_isIso_baseChangeFunctor (T : Over (Spec (.of A))) [IsAffine T.left] :
    ∃ (B : Type u) (_ : CommRing B) (φ : A →+* B) (e : Spec (.of B) ≅ T.left)
      (j : algObj φ (W.map φ) ⟶ W.toEllObj.baseChangeFunctor.obj T),
      Spec.map (CommRingCat.ofHom φ) = e.hom ≫ T.hom ∧ IsIso j ∧
        j ≫ W.toEllObj.baseChangeFunctorHom T = algObjHom W φ := by
  let e : Spec Γ(T.left, ⊤) ≅ T.left := T.left.isoSpec.symm
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ T.hom)
  have h : (algObjHom W φ.hom).base = e.hom ≫ (W.toEllObj.baseChangeFunctorHom T).base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact hφ
  let j : algObj φ.hom (W.map φ.hom) ⟶ W.toEllObj.baseChangeFunctor.obj T :=
    .lift _ (algObjHom W φ.hom) e.hom h.symm
  refine ⟨Γ(T.left, ⊤), inferInstance, φ.hom, e, j, hφ,
    (EllObj.isIso_iff_isIso_base _ _).mpr ?_, EllObj.Hom.lift_comp _ _ _ _⟩
  -- the base of `W.toEllObj.baseChangeFunctor.obj T` is `T.left` by definition
  rw [show j.base = e.hom from EllObj.Hom.lift_base _ _ _ _]
  exact e.isIso_hom

/-- **The universal marking of a Weierstrass curve.** Let `W` be an elliptic Weierstrass curve over
a ring `A` in which `M` is invertible. There are a faithfully flat étale homomorphism `φ : A →+* B`
and a `μ_M`-marked curve `Y` over `B` with underlying curve `W.map φ` such that every `μ_M`-marking
of a base change `W.map ψ` is the base change of `Y` along a homomorphism `χ` with `χ ∘ φ = ψ`. -/
theorem exists_universal_marking (hM : IsUnit (M : A)) :
    ∃ (B : Type u) (_ : CommRing B) (φ : A →+* B) (Y : MuMarkedWeierstrassCurve B M),
      φ.Etale ∧ φ.FaithfullyFlat ∧ Y.curve = W.map φ ∧
      ∀ (D : Type u) [CommRing D] (ψ : A →+* D) (Z : MuMarkedWeierstrassCurve D M),
        Z.curve = W.map ψ → ∃ χ : B →+* D, χ.comp φ = ψ ∧ Y.map χ = Z := by
  have hM' (b : Spec (.of A)) : (M : (Spec (.of A)).residueField b) ≠ 0 := by
    have h := (hM.map (Scheme.ΓSpecIso (.of A)).inv.hom).map ((Spec (.of A)).Γevaluation b).hom
    simpa using h.ne_zero
  let P := multiplicativeLevelRelRepData (B := Spec (.of A)) hM'
  have : IsFinite (P.rep W.toEllObj).hom :=
    P.hasProperty_iff.mp (hasProperty_isFinite_multiplicativeLevel hM' P) _
  have : Etale (P.rep W.toEllObj).hom :=
    P.hasProperty_iff.mp (hasProperty_etale_multiplicativeLevel hM' P) _
  have : Surjective (P.rep W.toEllObj).hom :=
    P.hasProperty_iff.mp (hasProperty_surjective_multiplicativeLevel hM' P) _
  have : IsAffine (P.rep W.toEllObj).left := isAffine_of_isAffineHom (P.rep W.toEllObj).hom
  obtain ⟨B, _, φ, e, j, hφ, _, hj⟩ := exists_isIso_baseChangeFunctor W (P.rep W.toEllObj)
  let β := multiplicativeLevelEquiv _ ((multiplicativeLevel _ M).map j.op (P.universal W.toEllObj))
  have : IsMonHom β.val := β.property.1
  have : IsClosedImmersion β.val.left := β.property.2
  refine ⟨B, inferInstance, φ, ⟨W.map φ, β.val⟩, ?_, ?_, rfl, ?_⟩
  · have : Etale (Spec.map (CommRingCat.ofHom φ)) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  · refine (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ)).mp ?_
    rw [hφ]
    exact ⟨inferInstance, inferInstance⟩
  · intro D _ ψ Z hZ
    obtain ⟨V, γ⟩ := Z
    dsimp only at hZ
    subst hZ
    let c := P.classify (algObjHom W ψ) ((multiplicativeLevelEquiv _).symm ⟨γ, ‹_›, ‹_›⟩)
    let k : algObj ψ (W.map ψ) ⟶ algObj φ (W.map φ) := c ≫ inv j
    have hk : k ≫ algObjHom W φ = algObjHom W ψ := by
      rw [Category.assoc, ← hj, IsIso.inv_hom_id_assoc]
      exact P.classify_comp_baseChangeFunctorHom _ _
    obtain ⟨χ, hχ⟩ := Spec.map_surjective k.base
    obtain rfl : χ.hom.comp φ = ψ := by
      have h := congrArg EllObj.Hom.base hk
      rw [EllObj.comp_base, ← hχ] at h
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((Spec.map_comp _ _).trans h))
    refine ⟨χ.hom, rfl, ?_⟩
    rw [map_mk_eq_pullback W k hχ.symm hk]
    refine mk_inj.mpr ?_
    have h1 := multiplicativeLevelEquiv_map k
      ((multiplicativeLevel _ M).map j.op (P.universal W.toEllObj))
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      P.map_classify_universal, Equiv.apply_symm_apply] at h1
    exact h1.symm

end TauCeti.MuMarkedWeierstrassCurve
