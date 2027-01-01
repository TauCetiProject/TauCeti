/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Tensor.Along
public import TauCeti.Algebra.CharP.Frobenius.Relative
import TauCeti.Algebra.CharP.Lemmas

/-!
# The relative Frobenius of a commutative bialgebra

Let `p` be a prime which vanishes in the commutative semiring `k`, and let `H^(p) = k ⊗[k, σ] H` be
the twist of a commutative bialgebra `H` along the Frobenius `σ : c ↦ c ^ p` of `k`, here
`TauCeti.TensorAlong (TauCeti.powRingHom k p hk) H`. The relative Frobenius
`TauCeti.relativeFrobeniusAlgHom` of the underlying algebra is a homomorphism of bialgebras

`H^(p) →ₐc[k] H`, `c ⊗ h ↦ c • h ^ p`.

Contravariantly, this is the relative Frobenius homomorphism `G ⟶ G^(p)` of the affine monoid scheme
`G = Spec H` over a base which need be neither a field nor perfect.

## Main definitions

* `TauCeti.relativeFrobeniusBialgHom hk H`: the relative Frobenius of a commutative bialgebra.

## Main results

* `TauCeti.toConv_relativeFrobeniusBialgHom_eq_one_iff`: the relative Frobenius of `H` is trivial if
  and only if `x ^ p` is the constant `ε(x) ^ p` for every `x` in `H`, where `ε` is the counit.
* `TauCeti.one_tmul_relativeFrobeniusBialgHom`: followed by `h ↦ 1 ⊗ h`, the relative Frobenius is
  the absolute Frobenius of the twist.
* `TauCeti.relativeFrobeniusBialgHom_naturality`: every homomorphism of bialgebras commutes with the
  relative Frobenius.
* `TauCeti.relativeFrobeniusBialgHom_baseChange`: the relative Frobenius commutes with base change.

## References

* R. Pink, *Finite group schemes*, lecture notes, ETH Zürich, 2004/05, §14.
* The Stacks Project, chapter Varieties, section Frobenii.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

open TensorAlong WithConv

variable {k : Type*} [CommSemiring k] {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0)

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
    simp [key]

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

@[simp, grind =]
theorem relativeFrobeniusBialgHom_tmul (c : k) (h : H) :
    relativeFrobeniusBialgHom hk H (tmul c h) = c • h ^ p :=
  relativeFrobeniusAlgHom_tmul hk c h

/-- The relative Frobenius of a commutative bialgebra `H` is trivial if and only if `x ^ p` is the
constant `ε(x) ^ p` for every `x` in `H`, where `ε` is the counit. -/
theorem toConv_relativeFrobeniusBialgHom_eq_one_iff :
    toConv (relativeFrobeniusBialgHom hk H) = 1 ↔
      ∀ x : H, x ^ p = algebraMap k H (Coalgebra.counit x ^ p) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ofConv_injective ?_⟩
  · simpa using DFunLike.congr_fun (congrArg ofConv h) (TensorAlong.tmul 1 x)
  · ext x
    refine (relativeFrobeniusBialgHom_tmul hk 1 x).trans ?_
    rw [one_smul, h]
    simp

/-- The relative Frobenius of a bialgebra followed by the tautological map `h ↦ 1 ⊗ h` is the
absolute Frobenius of the twist. -/
theorem one_tmul_relativeFrobeniusBialgHom (x : TensorAlong (powRingHom k p hk) H) :
    (tmul 1 (relativeFrobeniusBialgHom hk H x) : TensorAlong (powRingHom k p hk) H) = x ^ p :=
  one_tmul_relativeFrobeniusAlgHom hk x

/-- Every homomorphism of commutative bialgebras commutes with the relative Frobenius. -/
theorem relativeFrobeniusBialgHom_naturality {K : Type*} [CommSemiring K] [Bialgebra k K]
    (g : H →ₐc[k] K) :
    (relativeFrobeniusBialgHom hk K).comp ((powRingHom k p hk).tensorAlongMapBialgHom g) =
      g.comp (relativeFrobeniusBialgHom hk H) := by
  ext; simp

variable (H) in
/-- **The relative Frobenius commutes with base change.** For `f : k →+* B`, the relative Frobenius
of `B ⊗[k, f] H` over `B` is the base change of that of `H` over `k`, once the twist of the base
change is identified with the base change of the twist. -/
theorem relativeFrobeniusBialgHom_baseChange {B : Type*} [CommSemiring B] (hB : (p : B) = 0)
    (f : k →+* B) :
    relativeFrobeniusBialgHom hB (TensorAlong f H) =
      (f.tensorAlongMapBialgHom (relativeFrobeniusBialgHom hk H)).comp
        (squareBialgEquiv H (f.powRingHom_comm hk hB).symm).toBialgHom := by
  refine BialgHom.coe_toAlgHom_injective <| algHom_ext fun x ↦ ?_
  induction x using TensorAlong.inductionOn with
  | tmul b h => simp
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]

end TauCeti
