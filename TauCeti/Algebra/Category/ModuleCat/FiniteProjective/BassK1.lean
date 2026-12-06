/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Free
public import TauCeti.CategoryTheory.GrothendieckGroup.BassK1
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary

/-!
# Bass's `K₁` of finitely generated projective modules is algebraic `K₁`

Bass's presentation `TauCeti.BassK1` of the category of finitely generated projective right
`R`-modules has a generator `[P, a]` for every automorphism `a` of such a module `P`. This file
identifies it with the algebraic `K₁` of `R`, defined from invertible matrices. An invertible
matrix `u` acts on the free module `Rⁿ` of columns, which gives `[Rⁿ, u]`. Conversely, `[P, a]` is
sent to the class of the matrix of `a ⊕ 1` on any `P ⊕ Q ≅ Rⁿ`.

## Main definitions

* `TauCeti.FiniteProjectiveRight.bassK1Equiv R`: the isomorphism between Bass's `K₁` of finitely
  generated projective right `R`-modules and algebraic `K₁` of `R`.

## Main results

* `TauCeti.FiniteProjectiveRight.bassK1Equiv_of`: the image of `[P, a]` is the class of the
  matrix of `a ⊕ 1` on any `P ⊕ Q ≅ R^ι`.
* `TauCeti.FiniteProjectiveRight.bassK1Equiv_of_autFreeEquiv`: the image of `[R^ι, u]` is the
  class of `u`.

## Implementation notes

The class of the matrix of `a ⊕ 1` depends neither on the complement `Q` nor on the
trivialization: conjugate matrices have the same class, and so do `a ⊕ 1` and `1 ⊕ a` on
`(P ⊕ Q) ⊕ (P ⊕ Q')`, which are conjugate by the swap of the two copies of `P`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, Lemma 1.6
  and Corollary 1.6.3.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace TauCeti

universe u

variable {R : Type u} [Ring R]

namespace FiniteProjectiveRight

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Classes of trivialized automorphisms -/

/-- The class in `K₁(R)` of an automorphism `c` of an object `P` trivialized by
`t : P ≅ free R ι`: the class of the matrix of `t⁻¹ c t`. -/
private def trivClass {P : FiniteProjectiveRight R} (t : P ≅ free R ι) (c : P ≅ P) :
    Additive (AlgebraicK1 R) :=
  .ofMul (AlgebraicK1.mkOfFintype R ι ((autFreeEquiv R ι).symm (.of (t.symm ≪≫ c ≪≫ t))))

/-- The class of an automorphism that becomes the matrix `u` in the trivialization. -/
private theorem trivClass_eq_of_eq {P : FiniteProjectiveRight R} (t : P ≅ free R ι) (c : P ≅ P)
    (u : GL ι R) (h : t.symm ≪≫ c ≪≫ t = (autFreeEquiv R ι u).asIso) :
    trivClass t c = .ofMul (AlgebraicK1.mkOfFintype R ι u) := by
  have hu : (Aut.of (autFreeEquiv R ι u).asIso : Aut (free R ι)) = autFreeEquiv R ι u :=
    Aut.ext rfl
  rw [trivClass, h, hu, MulEquiv.symm_apply_apply]

/-- Composition of automorphisms adds their classes. -/
private theorem trivClass_trans {P : FiniteProjectiveRight R} (t : P ≅ free R ι) (c d : P ≅ P) :
    trivClass t (c ≪≫ d) = trivClass t c + trivClass t d := by
  have h : (Aut.of (t.symm ≪≫ (c ≪≫ d) ≪≫ t) : Aut (free R ι)) =
      Aut.of (t.symm ≪≫ d ≪≫ t) * Aut.of (t.symm ≪≫ c ≪≫ t) := by
    ext1; ext1; simp
  rw [trivClass, trivClass, trivClass, h, map_mul, map_mul, ofMul_mul, add_comm]

/-- The identity has class zero. -/
private theorem trivClass_refl {P : FiniteProjectiveRight R} (t : P ≅ free R ι) :
    trivClass t (Iso.refl P) = 0 := by
  have h : (Aut.of (t.symm ≪≫ Iso.refl P ≪≫ t) : Aut (free R ι)) = 1 := by
    ext1; ext1; simp
  rw [trivClass, h, map_one, map_one, ofMul_one]

/-- Conjugate automorphisms of the same object have the same class. -/
private theorem trivClass_conj {P : FiniteProjectiveRight R} (t : P ≅ free R ι) (g c : P ≅ P) :
    trivClass t (g.symm ≪≫ c ≪≫ g) = trivClass t c := by
  rw [trivClass_trans, trivClass_trans, add_left_comm, ← trivClass_trans t g.symm g,
    Iso.symm_self_id, trivClass_refl, add_zero]

/-- Precomposing the trivialization with an isomorphism `M` transports automorphisms along `M`. -/
private theorem trivClass_trans_left {P Q : FiniteProjectiveRight R} (M : Q ≅ P)
    (t : P ≅ free R ι) (c : Q ≅ Q) :
    trivClass (M ≪≫ t) c = trivClass t (M.symm ≪≫ c ≪≫ M) := by
  have h : (M ≪≫ t).symm ≪≫ c ≪≫ M ≪≫ t = t.symm ≪≫ (M.symm ≪≫ c ≪≫ M) ≪≫ t := by
    ext1; simp
  rw [trivClass, trivClass, h]

/-- The class of a biproduct of automorphisms, in the biproduct of the trivializations, is the sum
of their classes. -/
private theorem trivClass_biprod {P Q : FiniteProjectiveRight R} (t : P ≅ free R ι)
    (t' : Q ≅ free R κ) (c : P ≅ P) (c' : Q ≅ Q) :
    trivClass (biprod.mapIso t t' ≪≫ freeSumIso R ι κ) (biprod.mapIso c c') =
      trivClass t c + trivClass t' c' := by
  rw [trivClass_eq_of_eq _ _ (fromBlocksGL ((autFreeEquiv R ι).symm (.of (t.symm ≪≫ c ≪≫ t)),
    (autFreeEquiv R κ).symm (.of (t'.symm ≪≫ c' ≪≫ t'))))]
  · rw [AlgebraicK1.mkOfFintype_fromBlocksGL, ofMul_mul, trivClass, trivClass]
  · rw [autFreeEquiv_fromBlocksGL, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    ext1
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, biprod.mapIso_hom, biprod.mapIso_inv,
      Category.assoc, cancel_epi]
    rw [← Category.assoc, ← Category.assoc, cancel_mono]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

/-- **Independence of the complement and of the trivialization.** The class of `a ⊕ 1` is the
same for any two complements `Y₁`, `Y₂` and trivializations of `X ⊞ Y₁` and `X ⊞ Y₂`. -/
private theorem trivClass_mapIso_refl {X Y₁ Y₂ : FiniteProjectiveRight R}
    (t₁ : X ⊞ Y₁ ≅ free R ι) (t₂ : X ⊞ Y₂ ≅ free R κ) (a : X ≅ X) :
    trivClass t₁ (biprod.mapIso a (Iso.refl Y₁)) =
      trivClass t₂ (biprod.mapIso a (Iso.refl Y₂)) := by
  -- Swapping the two copies of `X` in `(X ⊞ Y₁) ⊞ (X ⊞ Y₂)` conjugates `a ⊕ 1` to `1 ⊕ a`.
  let σ : (X ⊞ Y₁) ⊞ (X ⊞ Y₂) ≅ (X ⊞ Y₁) ⊞ (X ⊞ Y₂) :=
    biprodFourMiddleIso X Y₁ X Y₂ ≪≫ biprod.mapIso (biprod.braiding X X) (Iso.refl _) ≪≫
      (biprodFourMiddleIso X Y₁ X Y₂).symm
  have hσ : σ.symm ≪≫ biprod.mapIso (biprod.mapIso a (Iso.refl Y₁)) (Iso.refl (X ⊞ Y₂)) ≪≫ σ =
      biprod.mapIso (Iso.refl (X ⊞ Y₁)) (biprod.mapIso a (Iso.refl Y₂)) := by
    ext1
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      apply biprod.hom_ext <;> simp [σ]
  have h₁ := trivClass_biprod t₁ t₂ (biprod.mapIso a (Iso.refl Y₁)) (Iso.refl (X ⊞ Y₂))
  have h₂ := trivClass_biprod t₁ t₂ (Iso.refl (X ⊞ Y₁)) (biprod.mapIso a (Iso.refl Y₂))
  rw [trivClass_refl, add_zero] at h₁
  rw [trivClass_refl, zero_add, ← hσ, trivClass_conj] at h₂
  rw [← h₁, h₂]

/-! ### The comparison isomorphism -/

/-- The class in `K₁(R)` of an automorphism `a` of `X`: the class of `a ⊕ 1` on a chosen
`X ⊕ Y ≅ Rⁿ`. -/
private def bassClass {X : FiniteProjectiveRight R} (a : X ≅ X) : Additive (AlgebraicK1 R) :=
  trivClass (exists_biprod_iso_free X).choose_spec.choose_spec.some
    (biprod.mapIso a (Iso.refl (exists_biprod_iso_free X).choose))

/-- `bassClass a` is the class of `a ⊕ 1` on any `X ⊕ Y ≅ R^ι`. -/
private theorem bassClass_eq {X Y : FiniteProjectiveRight R} (t : X ⊞ Y ≅ free R ι)
    (a : X ≅ X) : bassClass a = trivClass t (biprod.mapIso a (Iso.refl Y)) := by
  rw [bassClass]
  exact trivClass_mapIso_refl _ _ _

private theorem bassClass_congr {X X' : FiniteProjectiveRight R} (a : X ≅ X) (b : X' ≅ X')
    (e : X ≅ X') (h : a.hom ≫ e.hom = e.hom ≫ b.hom) : bassClass a = bassClass b := by
  obtain ⟨Y, n, ⟨t⟩⟩ := exists_biprod_iso_free X'
  rw [bassClass_eq t b, bassClass_eq (biprod.mapIso e (Iso.refl Y) ≪≫ t) a, trivClass_trans_left]
  congr 1
  ext1
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [reassoc_of% h]

private theorem bassClass_trans {X : FiniteProjectiveRight R} (a b : X ≅ X) :
    bassClass (a ≪≫ b) = bassClass a + bassClass b := by
  obtain ⟨Y, n, ⟨t⟩⟩ := exists_biprod_iso_free X
  rw [bassClass_eq t, bassClass_eq t, bassClass_eq t, ← trivClass_trans]
  congr 1
  ext1
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

private theorem bassClass_mapIso {X X' : FiniteProjectiveRight R} (a : X ≅ X) (b : X' ≅ X') :
    bassClass (biprod.mapIso a b) = bassClass a + bassClass b := by
  obtain ⟨Y, n, ⟨t⟩⟩ := exists_biprod_iso_free X
  obtain ⟨Y', n', ⟨t'⟩⟩ := exists_biprod_iso_free X'
  rw [bassClass_eq t a, bassClass_eq t' b, ← trivClass_biprod,
    bassClass_eq (biprodFourMiddleIso X X' Y Y' ≪≫ biprod.mapIso t t' ≪≫ freeSumIso R _ _),
    trivClass_trans_left]
  congr 1
  ext1
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    apply biprod.hom_ext <;> simp

variable (R) in
/-- The comparison map from Bass's `K₁` to algebraic `K₁`. -/
private def ofBassK1 : BassK1 (FiniteProjectiveRight R) →+ Additive (AlgebraicK1 R) :=
  BassK1.lift bassClass bassClass_congr bassClass_trans bassClass_mapIso

variable (R) in
/-- The comparison map from algebraic `K₁` to Bass's `K₁`: an invertible matrix acts on the free
module of columns. -/
private def toBassK1 : AlgebraicK1 R →* Multiplicative (BassK1 (FiniteProjectiveRight R)) :=
  AlgebraicK1.lift
    (fun n ↦ (BassK1.ofAut (free R (Fin n))).comp (autFreeEquiv R (Fin n)).toMonoidHom)
    fun m n h u ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, BassK1.ofAut_apply,
        stabilizeGL_eq_reindexGL_fromBlocksGL, autFreeEquiv_reindexGL, BassK1.of_conjugate]
      simp [autFreeEquiv_fromBlocksGL]

private theorem toBassK1_mk {n : ℕ} (u : GL (Fin n) R) :
    toBassK1 R (AlgebraicK1.mk R n u) = .ofAdd (BassK1.of (autFreeEquiv R (Fin n) u).asIso) := by
  simp [toBassK1]

private theorem ofBassK1_of_autFreeEquiv (u : GL ι R) :
    ofBassK1 R (BassK1.of (autFreeEquiv R ι u).asIso) =
      .ofMul (AlgebraicK1.mkOfFintype R ι u) := by
  rw [ofBassK1, BassK1.lift_of, bassClass_eq (biprod.mapIso (Iso.refl _) (Iso.refl _) ≪≫
    freeSumIso R ι (Fin 0)), trivClass_biprod, trivClass_refl, add_zero]
  exact trivClass_eq_of_eq _ _ _ (by simp)

variable (R) in
/-- **Bass's `K₁` of finitely generated projective right modules is algebraic `K₁`.** The class
`[Rⁿ, u]` of an invertible matrix acting on columns is sent to the class of `u`, and the class of
any automorphism `a` of `X` to the class of the matrix of `a ⊕ 1` on any `X ⊕ Y ≅ Rⁿ`. -/
def bassK1Equiv : BassK1 (FiniteProjectiveRight R) ≃+ Additive (AlgebraicK1 R) where
  toFun := ofBassK1 R
  invFun x := (toBassK1 R x.toMul).toAdd
  left_inv x := by
    refine DFunLike.congr_fun (BassK1.hom_ext (f := (MonoidHom.toAdditiveLeft (toBassK1 R)).comp
      (ofBassK1 R)) (g := AddMonoidHom.id _) fun {X} a ↦ ?_) x
    obtain ⟨Y, n, ⟨t⟩⟩ := exists_biprod_iso_free X
    simp [ofBassK1, bassClass_eq t, trivClass, toBassK1_mk]
  right_inv x := by
    obtain ⟨n, u, hu⟩ := AlgebraicK1.exists_mk x.toMul
    rw [← ofMul_toMul x, ← hu]
    dsimp only
    rw [toMul_ofMul, toBassK1_mk, toAdd_ofAdd, ofBassK1_of_autFreeEquiv,
      AlgebraicK1.mkOfFintype_fin]
  map_add' := map_add _

private theorem bassK1Equiv_apply (x : BassK1 (FiniteProjectiveRight R)) :
    bassK1Equiv R x = ofBassK1 R x :=
  (rfl)

/-- **Independence of the complement, the trivialization and the stabilization.** The class of an
automorphism `a` of `X` is sent to the class of the matrix of `a ⊕ 1` on any `X ⊕ Y ≅ R^ι`. -/
theorem bassK1Equiv_of {X Y : FiniteProjectiveRight R} (t : X ⊞ Y ≅ free R ι) (a : X ≅ X) :
    bassK1Equiv R (BassK1.of a) = .ofMul (AlgebraicK1.mkOfFintype R ι
      ((autFreeEquiv R ι).symm (.of (t.symm ≪≫ biprod.mapIso a (Iso.refl Y) ≪≫ t)))) := by
  rw [bassK1Equiv_apply, ofBassK1, BassK1.lift_of, bassClass_eq t, trivClass]

/-- The class of an invertible matrix acting on the free module of columns is sent to the class of
the matrix. -/
@[simp]
theorem bassK1Equiv_of_autFreeEquiv (u : GL ι R) :
    bassK1Equiv R (BassK1.of (autFreeEquiv R ι u).asIso) =
      .ofMul (AlgebraicK1.mkOfFintype R ι u) := by
  rw [bassK1Equiv_apply, ofBassK1_of_autFreeEquiv]

/-- The class of an invertible matrix `u` comes from the class `[R^ι, u]`. -/
@[simp]
theorem bassK1Equiv_symm_ofMul_mkOfFintype (u : GL ι R) :
    (bassK1Equiv R).symm (.ofMul (AlgebraicK1.mkOfFintype R ι u)) =
      BassK1.of (autFreeEquiv R ι u).asIso :=
  (bassK1Equiv R).symm_apply_eq.2 (bassK1Equiv_of_autFreeEquiv u).symm

/-- The class of an invertible matrix `u` of size `n` comes from the class `[Rⁿ, u]`. -/
@[simp]
theorem bassK1Equiv_symm_ofMul_mk {n : ℕ} (u : GL (Fin n) R) :
    (bassK1Equiv R).symm (.ofMul (AlgebraicK1.mk R n u)) =
      BassK1.of (autFreeEquiv R (Fin n) u).asIso := by
  rw [← AlgebraicK1.mkOfFintype_fin, bassK1Equiv_symm_ofMul_mkOfFintype]

end FiniteProjectiveRight

end TauCeti
