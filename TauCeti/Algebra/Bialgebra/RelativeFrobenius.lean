/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.TensorAlong
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.Algebra.CharP.Lemmas

/-!
# The relative Frobenius of a commutative bialgebra

Let `p` be a prime which vanishes in the commutative semiring `k`, and let `σ : k →+* k` be the
Frobenius `c ↦ c ^ p`, here `TauCeti.powRingHom k p hk`. The Frobenius twist of a commutative
`k`-algebra `A` is the base change `A^(p) = k ⊗[k, σ] A`, here `TauCeti.TensorAlong σ A`. The
relative Frobenius is the homomorphism of `k`-algebras

`A^(p) →ₐ[k] A`, `c ⊗ a ↦ c • a ^ p`.

For a commutative bialgebra `H` it is a homomorphism `H^(p) →ₐc[k] H` of bialgebras.
Contravariantly, this is the relative Frobenius homomorphism `G ⟶ G^(p)` of the affine monoid scheme
`G = Spec H` over a base which need be neither a field nor perfect.

## Main definitions

* `TauCeti.relativeFrobeniusAlgHom hk A`: the relative Frobenius of a commutative algebra.
* `TauCeti.relativeFrobeniusBialgHom hk H`: the relative Frobenius of a commutative bialgebra.

## Main results

* `TauCeti.one_tmul_relativeFrobeniusAlgHom`: followed by `a ↦ 1 ⊗ a`, the relative Frobenius is the
  absolute Frobenius of the twist.
* `TauCeti.relativeFrobeniusAlgHom_map`, `TauCeti.relativeFrobeniusBialgHom_naturality`: every
  homomorphism of algebras, or of bialgebras, commutes with the relative Frobenius.
* `TauCeti.relativeFrobeniusBialgHom_baseChange`: the relative Frobenius commutes with base change.

## References

* R. Pink, *Finite group schemes*, lecture notes, ETH Zürich, 2004/05, §14.
* The Stacks Project, chapter Varieties, section Frobenii.
-/

public section

noncomputable section

open Coalgebra
open scoped TensorProduct

namespace TauCeti

open TensorAlong

variable {k : Type*} [CommSemiring k] {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0)

section Algebra

variable (A : Type*) [CommSemiring A] [Algebra k A]

/-- The **relative Frobenius** `A^(p) →ₐ[k] A`, `c ⊗ a ↦ c • a ^ p`, of a commutative algebra `A`
over a semiring `k` in which the prime `p` vanishes. -/
def relativeFrobeniusAlgHom : TensorAlong (powRingHom k p hk) A →ₐ[k] A where
  __ := liftRingHom (algebraMap k A) (powRingHom A p (natCast_eq_zero_of_algebra hk A)) fun c ↦ by
    simp
  commutes' c := by
    rw [algebraMap_apply]
    exact (liftRingHom_tmul _ _ _ c 1).trans (by simp)

variable {A}

@[simp]
theorem relativeFrobeniusAlgHom_tmul (c : k) (a : A) :
    relativeFrobeniusAlgHom hk A (tmul c a) = c • a ^ p := by
  rw [Algebra.smul_def, ← powRingHom_apply (natCast_eq_zero_of_algebra hk A)]
  exact liftRingHom_tmul _ _ _ c a

/-- The relative Frobenius followed by the tautological map `a ↦ 1 ⊗ a` is the absolute Frobenius
of the twist. -/
theorem one_tmul_relativeFrobeniusAlgHom (x : TensorAlong (powRingHom k p hk) A) :
    (tmul 1 (relativeFrobeniusAlgHom hk A x) : TensorAlong (powRingHom k p hk) A) = x ^ p := by
  rw [← powRingHom_apply (natCast_eq_zero_of_algebra hk _)]
  induction x using TensorAlong.inductionOn with
  | tmul c a => simp [tmul_smul]
  | add x y hx hy => rw [map_add, tmul_add, hx, hy, map_add]

/-- Every homomorphism of commutative algebras commutes with the relative Frobenius. -/
theorem relativeFrobeniusAlgHom_map {A' : Type*} [CommSemiring A'] [Algebra k A'] (g : A →ₐ[k] A')
    (x : TensorAlong (powRingHom k p hk) A) :
    relativeFrobeniusAlgHom hk A' (TensorAlong.map _ g.toLinearMap x) =
      g (relativeFrobeniusAlgHom hk A x) := by
  induction x using TensorAlong.inductionOn with
  | tmul c a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Algebra

section Bialgebra

variable (H : Type*) [CommSemiring H] [Bialgebra k H]

/-- The **relative Frobenius** `H^(p) →ₐc[k] H`, `c ⊗ h ↦ c • h ^ p`, of a commutative bialgebra `H`
over a semiring `k` in which the prime `p` vanishes. It is the comorphism of the relative Frobenius
homomorphism of the affine monoid scheme `Spec H`. -/
def relativeFrobeniusBialgHom : TensorAlong (powRingHom k p hk) H →ₐc[k] H :=
  .ofAlgHom (relativeFrobeniusAlgHom hk H) (by ext h; simp) <| by
    have key (z : H ⊗[k] H) :
        Algebra.TensorProduct.map (relativeFrobeniusAlgHom hk H) (relativeFrobeniusAlgHom hk H)
          (TensorProduct.map (includeRight _ H) (includeRight _ H) z) = z ^ p := by
      rw [← powRingHom_apply (natCast_eq_zero_of_algebra hk _)]
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp [Algebra.TensorProduct.tmul_pow]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    ext h
    simp [comul_one_tmul, key]

/-- The algebra homomorphism underlying the relative Frobenius of a bialgebra. -/
@[simp]
theorem toAlgHom_relativeFrobeniusBialgHom :
    (relativeFrobeniusBialgHom hk H).toAlgHom = relativeFrobeniusAlgHom hk H :=
  (rfl)

variable {H}

/-- The relative Frobenius of a bialgebra is that of its underlying algebra. -/
theorem relativeFrobeniusBialgHom_apply (x : TensorAlong (powRingHom k p hk) H) :
    relativeFrobeniusBialgHom hk H x = relativeFrobeniusAlgHom hk H x :=
  (rfl)

@[simp]
theorem relativeFrobeniusBialgHom_tmul (c : k) (h : H) :
    relativeFrobeniusBialgHom hk H (tmul c h) = c • h ^ p :=
  relativeFrobeniusAlgHom_tmul hk c h

/-- The relative Frobenius of a bialgebra followed by the tautological map `h ↦ 1 ⊗ h` is the
absolute Frobenius of the twist. -/
theorem one_tmul_relativeFrobeniusBialgHom (x : TensorAlong (powRingHom k p hk) H) :
    (tmul 1 (relativeFrobeniusBialgHom hk H x) : TensorAlong (powRingHom k p hk) H) = x ^ p :=
  one_tmul_relativeFrobeniusAlgHom hk x

/-- Every homomorphism of commutative bialgebras commutes with the relative Frobenius. -/
theorem relativeFrobeniusBialgHom_naturality {K : Type*} [CommSemiring K] [Bialgebra k K]
    (g : H →ₐc[k] K) :
    (relativeFrobeniusBialgHom hk K).comp (mapBialgHom _ g) =
      g.comp (relativeFrobeniusBialgHom hk H) := by
  ext; simp

variable (H) in
/-- **The relative Frobenius commutes with base change.** For `f : k →+* B`, the relative Frobenius
of `B ⊗[k, f] H` over `B` is the base change of that of `H` over `k`, once the twist of the base
change is identified with the base change of the twist. -/
theorem relativeFrobeniusBialgHom_baseChange {B : Type*} [CommSemiring B] (hB : (p : B) = 0)
    (f : k →+* B) :
    relativeFrobeniusBialgHom hB (TensorAlong f H) =
      (mapBialgHom f (relativeFrobeniusBialgHom hk H)).comp
        (squareBialgEquiv H (f.powRingHom_comm hk hB).symm).toBialgHom := by
  refine BialgHom.coe_toAlgHom_injective <| algHom_ext fun x ↦ ?_
  induction x using TensorAlong.inductionOn with
  | tmul b h => simp
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]

end Bialgebra

end TauCeti
