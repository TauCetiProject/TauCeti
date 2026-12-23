/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Similitude
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Similitude

/-!
# Similitudes and the centre of the even Clifford algebra

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, which is split over a faithfully flat `R`-algebra.
A similitude `(g, c)` of `q`, with `q(g x) = c q(x)`, acts on the even Clifford algebra by
`v w ↦ c⁻¹ g(v) g(w)` (`CliffordAlgebra.evenEquivOfSimilitude`), hence on its centre. This file
identifies the Dickson invariant of similitudes (`TauCeti.QuadraticSimilitude.dicksonMap`) with the
action on the centre: over an algebra over which `q` splits, a similitude with Dickson invariant `D`
sends the central idempotent `z` to `D (1 - z) + (1 - D) z`. For `c = 1` this is the definition of
the Dickson invariant of an orthogonal automorphism (`TauCeti.splitEvenDickson`).

## Main results

* `TauCeti.QuadraticSimilitude.evenEquivOfSimilitude_splitEvenCentralIdempotent`: the action of a
  similitude on the central idempotent of the even Clifford algebra.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the action on the centre of
  the even Clifford algebra and the Dickson invariant.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsFlatLocallySplit IsSplitting)

namespace TauCeti.QuadraticSimilitude

universe u w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q) {A : Type w} [CommRing A] [Algebra R A]

omit [NeZero n] in
/-- If `(g, c) = (s h, s²)` over `B`, the automorphism of the even Clifford algebra of `(g, c)`
becomes that of the isometry `h`. -/
private theorem splitEvenEvenBaseChange_evenEquivOfSimilitude {B : Type*} [CommRing B] [Algebra A B]
    (G : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) (c : Aˣ)
    (hG : ∀ v, splitEvenForm A n (G v) = c * splitEvenForm A n v)
    (g : QuadraticMap.orthogonalGroup (splitEvenForm B n)) {s : Bˣ}
    (hs : Units.map (algebraMap A B : A →* B) c = s ^ 2)
    (hg : ∀ v, splitEvenSpaceBaseChange A B n (G v) =
      (s : B) • (g : SplitEvenSpace B n ≃ₗ[B] SplitEvenSpace B n)
        (splitEvenSpaceBaseChange A B n v))
    (x : CliffordAlgebra.even (splitEvenForm A n)) :
    splitEvenEvenBaseChange A B n (CliffordAlgebra.evenEquivOfSimilitude G c hG x) =
      CliffordAlgebra.evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g)
        (splitEvenEvenBaseChange A B n x) := by
  have hs' : algebraMap A B ↑c⁻¹ * (s * s) = 1 := by
    have h := congrArg Units.val hs
    rw [Units.coe_map, Units.val_pow_eq_pow_val, pow_two] at h
    rw [← h, MonoidHom.coe_ofClass, ← map_mul, Units.inv_mul, map_one]
  have hcomm : (splitEvenEvenBaseChange A B n).comp
        (CliffordAlgebra.evenEquivOfSimilitude G c hG :
          CliffordAlgebra.even (splitEvenForm A n) →ₐ[A] _) =
      ((CliffordAlgebra.evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g) :
          CliffordAlgebra.even (splitEvenForm B n) →ₐ[B] _).restrictScalars A).comp
        (splitEvenEvenBaseChange A B n) := by
    refine CliffordAlgebra.even.algHom_ext _ (CliffordAlgebra.EvenHom.ext
      (LinearMap.ext₂ fun v w ↦ ?_))
    simp only [CliffordAlgebra.EvenHom.compr₂_bilin, LinearMap.compr₂_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgHom.coe_restrictScalars', CliffordAlgebra.evenEquivOfIsometry_ι,
      CliffordAlgebra.evenEquivOfSimilitude_ι, splitEvenEvenBaseChange_ι, map_smul,
      QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv, hg, LinearMap.smul_apply, smul_smul]
    rw [← algebraMap_smul B, smul_smul, hs', one_smul]
  exact DFunLike.congr_fun hcomm x

omit [NeZero n] in
/-- If the similitude `p` becomes `(s h, s²)` over `B`, its action on the split even space over `B`
is `s` times that of `h`. -/
private theorem splitEvenSpaceBaseChange_similitude {B : Type*} [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (k : GL (Fin (2 * n)) A) (G : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n)
    (hG : ∀ x, G (splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x)) =
      splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ
        ((k : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x)))
    {s : Bˣ} (h : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R B))
    (hk : GeneralLinearGroup.map (algebraMap A B) k = GeneralLinearGroup.scalar (Fin (2 * n)) s *
      (QuadraticOrthogonal.pointsMulEquiv R (2 * n) q B h : GL (Fin (2 * n)) B))
    (v : SplitEvenSpace A n) :
    splitEvenSpaceBaseChange A B n (G v) =
      (s : B) • (QuadraticOrthogonal.splitPointsMulEquiv R n B (QuadraticOrthogonal.splitConj
        (hP.map (IsScalarTower.toAlgHom R A B)) h) : SplitEvenSpace B n ≃ₗ[B] SplitEvenSpace B n)
          (splitEvenSpaceBaseChange A B n v) := by
  have hmap (M : GL (Fin (2 * n)) A) (x : Fin (2 * n) → A) :
      algebraMap A B ∘ ((M : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
        ((GeneralLinearGroup.map (algebraMap A B) M : GL (Fin (2 * n)) B) :
          Matrix (Fin (2 * n)) (Fin (2 * n)) B) *ᵥ (algebraMap A B ∘ x) :=
    funext fun i ↦ RingHom.map_mulVec (algebraMap A B) _ x i
  obtain ⟨x, rfl⟩ : ∃ x, splitFormIsometryEquiv A n
      ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) = v :=
    ⟨((P⁻¹ : GL (Fin (2 * n)) A) : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ
      (splitFormIsometryEquiv A n).symm v, by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec, QuadraticMap.IsometryEquiv.apply_symm_apply]⟩
  rw [hG, splitEvenSpaceBaseChange_splitFormIsometryEquiv,
    splitEvenSpaceBaseChange_splitFormIsometryEquiv, hmap, hmap, hmap, hk,
    QuadraticOrthogonal.splitPointsMulEquiv_apply,
    QuadraticOrthogonal.coe_pointsMulEquiv_splitConj, QuadraticMap.IsometryEquiv.symm_apply_apply,
    ← map_smul]
  refine congrArg _ ?_
  have hP' : GeneralLinearGroup.map ((IsScalarTower.toAlgHom R A B : A →ₐ[R] B) : A →+* B) P =
      GeneralLinearGroup.map (algebraMap A B) P := rfl
  rw [hP', mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right,
    ← mul_assoc, ← GeneralLinearGroup.scalar_commute, mul_assoc, Units.val_mul _ (_ * _),
    ← mulVec_mulVec, GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_one_eq_diagonal,
    smul_mulVec, one_mulVec]

/-- **The Dickson invariant of a similitude is its action on the centre of the even Clifford
algebra.** Let `P` split `q` over `A`, let `(g, c)` be a similitude of `q_A`, and let `G` be the
similitude of the split even space with multiplier `c` to which `P` transports `g`. The automorphism
`v w ↦ c⁻¹ G(v) G(w)` of the even Clifford algebra sends the central idempotent `z` to
`D (1 - z) + (1 - D) z`, where `D` is the Dickson invariant of `(g, c)`. So `D` is the locus where
the similitude exchanges the two central idempotents. -/
theorem evenEquivOfSimilitude_splitEvenCentralIdempotent {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A))
    (G : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n)
    (hG : ∀ v, splitEvenForm A n (G v) =
      (pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).2 * splitEvenForm A n v)
    (hGp : ∀ x, G (splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x)) =
      splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ
        (((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).1 :
          Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x))) :
    CliffordAlgebra.evenEquivOfSimilitude G _ hG (splitEvenCentralIdempotent A n) =
      p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) •
          (1 - splitEvenCentralIdempotent A n) +
        (1 - p.ofConv
          ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))) •
          splitEvenCentralIdempotent A n := by
  set d := p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))
  -- the image of `z` is central, so it is `a (1 - z) + b z`
  obtain ⟨⟨a, b⟩, hab⟩ := (splitEvenProdEquivCenterEven A n).surjective
    ⟨CliffordAlgebra.evenEquivOfSimilitude G _ hG (splitEvenCentralIdempotent A n),
      MulEquivClass.apply_mem_center _ splitEvenCentralIdempotent_mem_center⟩
  replace hab := congrArg Subtype.val hab
  rw [coe_splitEvenProdEquivCenterEven_apply] at hab
  dsimp only at hab
  -- over `B` the similitude is `(s h, s²)`
  obtain ⟨B, _, _, _, _, _, s, h, hh⟩ := exists_faithfullyFlat_eq_scalarMulPoints p
  let ι : A →ₐ[R] B := IsScalarTower.toAlgHom R A B
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective A B
  have hP' : IsSplitting q (GeneralLinearGroup.map (ι : A →+* B) P) := hP.map ι
  set g := QuadraticOrthogonal.splitPointsMulEquiv R n B (QuadraticOrthogonal.splitConj hP' h)
  have hd : splitEvenDickson g = ι d := by
    have hD := congrArg (fun k ↦ k.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))
      (mapDomain_dicksonMap_of_eq_scalarMulPoints hq hh)
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply,
      ofConv_toConv, AlgHom.comp_apply] at hD
    rw [← QuadraticOrthogonal.dicksonMap_delta_eq_splitEvenDickson hq hP', ← hD]
  have hh' := congrArg Subtype.val hh
  rw [pointsMulEquiv_mapValue, coe_pointsSubgroupMap, coe_scalarMulPoints, Prod.ext_iff] at hh'
  have hg (v : SplitEvenSpace A n) : splitEvenSpaceBaseChange A B n (G v) =
      (s : B) • (g : SplitEvenSpace B n ≃ₗ[B] SplitEvenSpace B n)
        (splitEvenSpaceBaseChange A B n v) :=
    splitEvenSpaceBaseChange_similitude hP _ G hGp h hh'.1 v
  have hz := splitEvenEvenBaseChange_evenEquivOfSimilitude G _ hG g hh'.2 hg
    (splitEvenCentralIdempotent A n)
  rw [splitEvenEvenBaseChange_splitEvenCentralIdempotent,
    evenEquivOfIsometry_splitEvenCentralIdempotent, hd, ← hab] at hz
  simp only [map_add, map_smul, map_sub, map_one,
    splitEvenEvenBaseChange_splitEvenCentralIdempotent] at hz
  have hz' : splitEvenProdEquivCenterEven B n (ι a, ι b) =
      splitEvenProdEquivCenterEven B n (ι d, 1 - ι d) := by
    apply Subtype.ext
    rw [coe_splitEvenProdEquivCenterEven_apply, coe_splitEvenProdEquivCenterEven_apply, ← hz]
    simp only [ι, IsScalarTower.coe_toAlgHom', algebraMap_smul]
  obtain ⟨ha, hb⟩ := Prod.ext_iff.mp ((splitEvenProdEquivCenterEven B n).injective hz')
  have hb' : b = 1 - d := hι (hb.trans (by rw [map_sub, map_one]))
  rw [← hab, ← hb', hι ha]

end TauCeti.QuadraticSimilitude
