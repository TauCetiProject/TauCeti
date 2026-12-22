/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector
import TauCeti.RingTheory.Isocrystal.GeneralLinearGroup

/-!
# Examples of twisted conjugacy classes of Witt isocrystals

These examples test the dictionary between matrices up to Frobenius-twisted conjugacy and
isocrystals over the fraction field `K(p, k)` of the Witt vectors:

* in rank one, the matrices `(p ^ m)` and `(p ^ m')` are `φ`-conjugate exactly when `m = m'`, so
  the classes of `1` and `p` differ;
* every `n`-dimensional isocrystal is given by a matrix `b`, and the matrices giving it are exactly
  the `g b φ(g)⁻¹`;
* in rank zero there is exactly one class;
* for the identity in place of the Frobenius, twisted conjugacy is ordinary conjugacy.
-/

open Module MonoidHom WittVector TauCeti.WittVector
open scoped Isocrystal MatrixGroups

section RankOne

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

-- The Frobenius of the standard rank-one isocrystal of slope `m` has matrix `(p ^ m)` in the basis
-- consisting of a vector fixed by `φ`, for instance `1`.
example (m : ℤ) (e : Basis (Fin 1) K(p, k) (StandardOneDimIsocrystal p k m))
    (he : φ(p, k) (e 0) = e 0) :
    (Isocrystal.frobeniusMatrix e : Matrix (Fin 1) (Fin 1) K(p, k)) 0 0 = (p : K(p, k)) ^ m := by
  have h : Φ(p, k) (e 0) = (p : K(p, k)) ^ m • e 0 :=
    (StandardOneDimIsocrystal.frobenius_apply p k m (e 0)).trans (congrArg _ he)
  rw [Isocrystal.coe_frobeniusMatrix, Basis.toMatrix_apply, Function.comp_apply, h]
  simp

-- So the matrices `(p ^ m)` and `(p ^ m')` are `φ`-conjugate exactly when `m = m'`, and in
-- particular `1` and `p` are not `φ`-conjugate. Here `u` is `p` as a unit of `K(p, k)`.
example (u : K(p, k)ˣ) (hu : (u : K(p, k)) = p) :
    (∀ m m' : ℤ,
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k))
          (Matrix.GeneralLinearGroup.scalar (Fin 1) (u ^ m)) =
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k))
          (Matrix.GeneralLinearGroup.scalar (Fin 1) (u ^ m')) ↔ m = m') ∧
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) (1 : GL (Fin 1) K(p, k)) ≠
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k))
          (Matrix.GeneralLinearGroup.scalar (Fin 1) u) := by
  let e (m : ℤ) : Basis (Fin 1) K(p, k) (StandardOneDimIsocrystal p k m) :=
    Basis.singleton (Fin 1) K(p, k)
  have he (m : ℤ) : Isocrystal.frobeniusMatrix (e m) =
      Matrix.GeneralLinearGroup.scalar (Fin 1) (u ^ m) := by
    have h : Φ(p, k) (e m 0) = (p : K(p, k)) ^ m • e m 0 :=
      (StandardOneDimIsocrystal.frobenius_apply p k m (e m 0)).trans
        (congrArg _ ((congrArg φ(p, k) (Basis.singleton_apply _ _ _)).trans
          ((map_one φ(p, k)).trans (Basis.singleton_apply _ _ _).symm)))
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Isocrystal.coe_frobeniusMatrix,
      Basis.toMatrix_apply, Function.comp_apply, h]
    simp [hu, -map_zpow]
  have key (m m' : ℤ) : TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k))
        (Matrix.GeneralLinearGroup.scalar (Fin 1) (u ^ m)) =
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k))
        (Matrix.GeneralLinearGroup.scalar (Fin 1) (u ^ m')) ↔ m = m' := by
    rw [← he, ← he, ← Isocrystal.nonempty_equiv_iff_mk_frobeniusMatrix_eq,
      nonempty_standardOneDimIsocrystal_equiv_iff]
  exact ⟨key, by simpa using key 0 1⟩

end RankOne

-- Every `n`-dimensional isocrystal is given by a matrix `b`, and the matrices giving it are exactly
-- the `φ`-conjugates of `b`.
example (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] {n : ℕ}
    (V : Type*) [AddCommGroup V] [Isocrystal p k V] [FiniteDimensional K(p, k) V]
    (hV : finrank K(p, k) V = n) :
    ∃ b : GL (Fin n) K(p, k), ∀ c : GL (Fin n) K(p, k),
      Nonempty (MatrixIsocrystal p k c ≃ᶠⁱ[p, k] V) ↔
        ∃ g, c = g * b * (Matrix.GeneralLinearGroup.map φ(p, k) g)⁻¹ := by
  obtain ⟨x, hx, -⟩ := existsUnique_twistedConjClasses_forall_nonempty_equiv_iff
    (ι := Fin n) (hV.trans (Fintype.card_fin n).symm)
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ x
  exact ⟨b, fun c ↦ (hx c).trans <| TwistedConjClasses.mk_eq_mk_iff.trans <|
    exists_congr fun _ ↦ eq_comm⟩

-- In rank zero there is exactly one class.
example {R : Type*} [CommRing R] (σ : R →+* R) :
    Unique (Matrix.GeneralLinearGroup.map (n := Fin 0) σ).TwistedConjClasses where
  default := TwistedConjClasses.mk _ 1
  uniq c := by
    obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    rw [Subsingleton.elim b 1]

-- For the identity in place of the Frobenius, twisted conjugacy is ordinary conjugacy.
example {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (b c : GL ι R) :
    TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (RingHom.id R)) b =
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (RingHom.id R)) c ↔ IsConj c b := by
  simp [TwistedConjClasses.mk_eq_mk_iff, isConj_iff]
