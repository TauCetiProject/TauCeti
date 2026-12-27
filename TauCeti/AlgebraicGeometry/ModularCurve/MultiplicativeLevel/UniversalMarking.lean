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

variable {A : Type u} [CommRing A] {M : ℕ} [NeZero M] (W : WeierstrassCurve A) [W.IsElliptic]

section Algebra

variable {B D : Type u} [CommRing B] [Algebra A B] [CommRing D] [Algebra A D]

-- The base change of `W` to an `A`-algebra `B`, as an arrow of `Ell/Spec A`.
variable (B) in
private noncomputable abbrev baseChangeHom :
    (W.map (algebraMap A B)).toEllObjOver A ⟶ W.toEllObjOver A :=
  toEllObjOverMap (Algebra.ofId A B)
    (show W.map (algebraMap A B) = W.map (Algebra.ofId A B : A →+* B) from rfl)

-- The base change along `χ : B →ₐ[A] D` of a marked curve over `B` whose underlying curve is the
-- base change of `W` is its pullback along any arrow over `W`, and over `Spec χ`, from the base
-- change of `W` to `D`.
private theorem map_mk_eq_pullback {χ : B →ₐ[A] D}
    {α : (mu (Spec (.of B)) M).X ⟶ ((W.map (algebraMap A B)).toEllipticCurveGeom.torsion M).X}
    [IsMonHom α] [IsClosedImmersion α.left]
    (k : (W.map (algebraMap A D)).toEllObjOver A ⟶ (W.map (algebraMap A B)).toEllObjOver A)
    (hk : k.base = Spec.map (CommRingCat.ofHom (χ : B →+* D)))
    (h : k ≫ baseChangeHom W B = baseChangeHom W D) :
    (⟨W.map (algebraMap A B), α⟩ : MuMarkedWeierstrassCurve B M).map (χ : B →+* D) =
      (⟨W.map (algebraMap A B), α⟩ : MuMarkedWeierstrassCurve B M).pullback
        (W.map (algebraMap A D)) k.isPullback k.zero_total := by
  have hW : W.map (algebraMap A D) = (W.map (algebraMap A B)).map (χ : B →+* D) := by
    rw [WeierstrassCurve.map_map, χ.comp_algebraMap]
  obtain rfl : k = toEllObjOverMap χ hW := by
    refine EllObj.hom_ext_of_comp (baseChangeHom W B) ?_ (hk.trans (toEllObjOverMap_base χ hW).symm)
    simp only [h, toEllObjOverMap_comp, Algebra.comp_ofId]
  rw [map_def]
  exact pullback_congr _ _ _ _ _ hW.symm (by simp)

end Algebra

-- The base change of `W` to an affine scheme `T` over `Spec A`, as an object of `Ell/Spec A`, is
-- isomorphic to the base change of `W` to the corresponding `A`-algebra.
private theorem exists_isIso_baseChangeFunctor (T : Over (Spec (.of A))) [IsAffine T.left] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (e : Spec (.of B) ≅ T.left)
      (j : (W.map (algebraMap A B)).toEllObjOver A ⟶ (W.toEllObjOver A).baseChangeFunctor.obj T),
      Spec.map (CommRingCat.ofHom (algebraMap A B)) = e.hom ≫ T.hom ∧ IsIso j ∧
        j ≫ (W.toEllObjOver A).baseChangeFunctorHom T = baseChangeHom W B := by
  let e : Spec Γ(T.left, ⊤) ≅ T.left := T.left.isoSpec.symm
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ T.hom)
  let : Algebra A Γ(T.left, ⊤) := φ.hom.toAlgebra
  have h : (baseChangeHom W Γ(T.left, ⊤)).base =
      e.hom ≫ ((W.toEllObjOver A).baseChangeFunctorHom T).base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact (toEllObjOverMap_base _ _).trans hφ
  let j : (W.map (algebraMap A Γ(T.left, ⊤))).toEllObjOver A ⟶
      (W.toEllObjOver A).baseChangeFunctor.obj T :=
    .lift _ (baseChangeHom W Γ(T.left, ⊤)) e.hom h.symm
  refine ⟨Γ(T.left, ⊤), inferInstance, inferInstance, e, j, hφ,
    (EllObj.isIso_iff_isIso_base _ _).mpr ?_, EllObj.Hom.lift_comp _ _ _ _⟩
  -- the base of `(W.toEllObjOver A).baseChangeFunctor.obj T` is `T.left` by definition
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
  have : IsFinite (P.rep (W.toEllObjOver A)).hom :=
    P.hasProperty_iff.mp (hasProperty_isFinite_multiplicativeLevel hM' P) _
  have : Etale (P.rep (W.toEllObjOver A)).hom :=
    P.hasProperty_iff.mp (hasProperty_etale_multiplicativeLevel hM' P) _
  have : Surjective (P.rep (W.toEllObjOver A)).hom :=
    P.hasProperty_iff.mp (hasProperty_surjective_multiplicativeLevel hM' P) _
  have : IsAffine (P.rep (W.toEllObjOver A)).left :=
    isAffine_of_isAffineHom (P.rep (W.toEllObjOver A)).hom
  obtain ⟨B, _, _, e, j, hφ, _, hj⟩ := exists_isIso_baseChangeFunctor W (P.rep (W.toEllObjOver A))
  let β := multiplicativeLevelEquiv _
    ((multiplicativeLevel _ M).map j.op (P.universal (W.toEllObjOver A)))
  have : IsMonHom β.val := β.property.1
  have : IsClosedImmersion β.val.left := β.property.2
  refine ⟨B, inferInstance, algebraMap A B, ⟨W.map (algebraMap A B), β.val⟩, ?_, ?_, rfl, ?_⟩
  · have : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  · refine (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A B))).mp ?_
    rw [hφ]
    exact ⟨inferInstance, inferInstance⟩
  · intro D _ ψ Z hZ
    obtain ⟨V, γ⟩ := Z
    dsimp only at hZ
    subst hZ
    let : Algebra A D := ψ.toAlgebra
    let c := P.classify (baseChangeHom W D) ((multiplicativeLevelEquiv _).symm ⟨γ, ‹_›, ‹_›⟩)
    let k : (W.map (algebraMap A D)).toEllObjOver A ⟶ (W.map (algebraMap A B)).toEllObjOver A :=
      c ≫ inv j
    have hk : k ≫ baseChangeHom W B = baseChangeHom W D := by
      rw [Category.assoc, ← hj, IsIso.inv_hom_id_assoc]
      exact P.classify_comp_baseChangeFunctorHom _ _
    obtain ⟨χ, hχ⟩ := exists_algHom_SpecMap_eq (R := A) (A := B) k.base k.base_structureMap
    refine ⟨χ, χ.comp_algebraMap, ?_⟩
    rw [map_mk_eq_pullback W k hχ.symm hk]
    refine mk_inj.mpr ?_
    have h1 := multiplicativeLevelEquiv_map k
      ((multiplicativeLevel _ M).map j.op (P.universal (W.toEllObjOver A)))
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      P.map_classify_universal, Equiv.apply_symm_apply] at h1
    exact h1.symm

end TauCeti.MuMarkedWeierstrassCurve
