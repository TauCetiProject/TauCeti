/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.RelativeFrobenius
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Along
import TauCeti.Algebra.CharP.Lemmas

/-!
# The Verschiebung of a finite projective cocommutative bialgebra

Let `k` be a commutative semiring in which the prime `p` vanishes, and let `H` be a cocommutative
bialgebra which is finite projective over `k`. Write `H^(p) = k ⊗[k, x ↦ x ^ p] H` for the Frobenius
twist. The finite dual `H*` is commutative, and the Verschiebung `H →ₐc[k] H^(p)` is the finite dual
of the relative Frobenius of `H*`.

If `H` is also commutative, then `G = Spec H` is a finite locally free commutative monoid scheme,
and `H →ₐc[k] H^(p)` is the comorphism of the Verschiebung `V : G^(p) ⟶ G`, the Cartier dual of the
relative Frobenius of the Cartier dual of `G`. This file relates it to the relative Frobenius `F` of
`G`, whose comorphism `H^(p) →ₐc[k] H` is `TauCeti.relativeFrobeniusBialgHom`.

The relations between `F` and `V` come from one formula. Linear maps from `H` to a commutative
`k`-algebra `A` form a commutative ring under convolution, and the `p`-th power of `g : H →ₗ[k] A`
in this ring is the composite `H ⟶ H^(p) ⟶ A^(p) ⟶ A` of the Verschiebung, the twist of `g`, and
the relative Frobenius of `A`. Both sides are additive in `g`, which reduces the formula to the maps
`h ↦ φ h • a`, where it is the definition of the Verschiebung.

## Main definitions

* `TauCeti.verschiebungBialgHom`: the comorphism of the Verschiebung.

## Main results

* `TauCeti.map_verschiebungBialgHom`, `TauCeti.map_relativeFrobeniusBialgHom`: finite duality
  exchanges the relative Frobenius and the Verschiebung.
* `TauCeti.toConv_pow_eq_relativeFrobeniusAlgHom_comp_verschiebungBialgHom`: the formula for the
  convolution `p`-th power of a linear map.
* `TauCeti.relativeFrobeniusBialgHom_comp_verschiebungBialgHom`,
  `TauCeti.verschiebungBialgHom_comp_relativeFrobeniusBialgHom`: the two composites of `F` and `V`
  are multiplication by `p` on `G` and on `G^(p)`.
* `TauCeti.verschiebungBialgHom_naturality`: every homomorphism commutes with the Verschiebung.
* `TauCeti.verschiebungBialgHom_baseChange`: the Verschiebung commutes with base change.
* `TauCeti.verschiebungBialgHom_of_isGroupLikeElem`: the Verschiebung sends a group-like `g` to
  `1 ⊗ g`.

## References

* R. Pink, *Finite group schemes*, lecture notes, ETH Zürich, 2004/05, §14.
* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé VII_A, §4.
-/

public section

noncomputable section

open Coalgebra WithConv
open scoped TensorProduct

namespace TauCeti

open TensorAlong ConvolutionDual

variable {k : Type*} [CommSemiring k] {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0)
  (H : Type*) [Semiring H] [Bialgebra k H] [IsCocomm k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The **Verschiebung** `H →ₐc[k] H^(p)` of a finite projective cocommutative bialgebra `H`
over a semiring `k` in which the prime `p` vanishes: the finite dual of the relative Frobenius
`(H*)^(p) →ₐc[k] H*` of the finite dual of `H`, once `(H*)^(p)` is identified with `(H^(p))*` and
double duals with the original bialgebras. For commutative `H` it is the comorphism of the
Verschiebung `G^(p) ⟶ G` of `G = Spec H`. -/
def verschiebungBialgHom : H →ₐc[k] TensorAlong (powRingHom k p hk) H :=
  ((evalBialgEquiv k (TensorAlong (powRingHom k p hk) H)).symm.toBialgHom.comp
    (ConvolutionDual.map k ((relativeFrobeniusBialgHom hk (ConvolutionDual k H)).comp
      ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H).symm.toBialgHom))).comp
    (evalBialgEquiv k H).toBialgHom

variable {H}

/-- The Verschiebung is the transpose of the relative Frobenius of the finite dual, for the pairing
of `(H*)^(p)` with `H^(p)`. -/
theorem tensorAlongConvolutionDualBialgEquiv_apply_verschiebungBialgHom
    (x : TensorAlong (powRingHom k p hk) (ConvolutionDual k H)) (h : H) :
    ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H x).ofConv
        (verschiebungBialgHom hk H h) =
      (relativeFrobeniusBialgHom hk (ConvolutionDual k H) x).ofConv h := by
  simp [verschiebungBialgHom]

variable (H) in
/-- **The dual of the Verschiebung is the relative Frobenius of the dual.** -/
theorem map_verschiebungBialgHom :
    (ConvolutionDual.map k (verschiebungBialgHom hk H)).comp
        ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H).toBialgHom =
      relativeFrobeniusBialgHom hk (ConvolutionDual k H) := by
  ext φ h
  simp [tensorAlongConvolutionDualBialgEquiv_apply_verschiebungBialgHom]

/-- **The dual of the relative Frobenius is the Verschiebung of the dual.** -/
theorem map_relativeFrobeniusBialgHom (H : Type*) [CommSemiring H] [Bialgebra k H]
    [Module.Finite k H] [Module.Projective k H] :
    ConvolutionDual.map k (relativeFrobeniusBialgHom hk H) =
      ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H).toBialgHom.comp
        (verschiebungBialgHom hk (ConvolutionDual k H)) := by
  ext φ : 1
  refine WithConv.ofConv_injective (TensorAlong.ext fun h ↦ ?_)
  simp [RingHom.tensorAlongConvolutionDualBialgEquiv_apply_tmul,
    tensorAlongConvolutionDualBialgEquiv_apply_verschiebungBialgHom, ← map_pow]

/-- **Convolution `p`-th powers factor through the Verschiebung.** For a commutative `k`-algebra
`A`, the `p`-th convolution power of a linear map `g : H →ₗ[k] A` is the composite
`H ⟶ H^(p) ⟶ A^(p) ⟶ A` of the Verschiebung of `H`, the twist of `g`, and the relative Frobenius
of `A`. -/
theorem toConv_pow_eq_relativeFrobeniusAlgHom_comp_verschiebungBialgHom {A : Type*}
    [CommSemiring A] [Algebra k A] (g : H →ₗ[k] A) :
    toConv g ^ p = toConv ((relativeFrobeniusAlgHom hk A).toLinearMap ∘ₗ
      TensorAlong.map _ g ∘ₗ (verschiebungBialgHom hk H : H →ₗ[k] _)) := by
  obtain ⟨z, rfl⟩ := (dualTensorHomEquiv k H A).surjective g
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    have hadd := map_add (powRingHom (WithConv (H →ₗ[k] A)) p (natCast_eq_zero_of_algebra hk _))
      (toConv (dualTensorHomEquiv k H A x)) (toConv (dualTensorHomEquiv k H A y))
    simp only [powRingHom_apply] at hadd
    rw [map_add, toConv_add, hadd, hx, hy]
    ext h
    simp
  | tmul φ a =>
    have hφ : toConv (dualTensorHomEquiv k H A (φ ⊗ₜ a)) =
        a • (Algebra.ofId k A).convPostcomp (C := H) (toConv φ) := by
      ext h
      simp [Algebra.smul_def (φ h) a, mul_comm]
    have key (z : TensorAlong (powRingHom k p hk) H) :
        relativeFrobeniusAlgHom hk A (TensorAlong.map _ (dualTensorHomEquiv k H A (φ ⊗ₜ a)) z) =
          a ^ p * algebraMap k A
            (((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H
              (tmul 1 (toConv φ))).ofConv z) := by
      induction z using TensorAlong.inductionOn with
      | tmul c x => simp [Algebra.smul_def, mul_pow]; ring
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    rw [hφ, smul_pow, ← map_pow]
    ext h
    simp [-map_pow, key, tensorAlongConvolutionDualBialgEquiv_apply_verschiebungBialgHom]

section Commutative

variable (H : Type*) [CommSemiring H] [Bialgebra k H] [IsCocomm k H]
  [Module.Finite k H] [Module.Projective k H]

/-- **`V ≫ F` on coordinate rings is multiplication by `p`**: the composite `H ⟶ H^(p) ⟶ H` of the
Verschiebung and the relative Frobenius is the `p`-th convolution power of the identity, which is
the comorphism of multiplication by `p` on `G = Spec H`. -/
theorem relativeFrobeniusBialgHom_comp_verschiebungBialgHom :
    toConv ((relativeFrobeniusBialgHom hk H).comp (verschiebungBialgHom hk H)) =
      toConv (BialgHom.id k H) ^ p := by
  refine WithConv.ofConv_injective (BialgHom.coe_linearMap_injective (WithConv.toConv_injective ?_))
  refine .trans ?_ (BialgHom.toLinearMap_convPow (toConv (BialgHom.id k H)) p).symm
  refine .trans ?_
    (toConv_pow_eq_relativeFrobeniusAlgHom_comp_verschiebungBialgHom hk LinearMap.id).symm
  ext h
  simp [relativeFrobeniusBialgHom_apply]

/-- **`F ≫ V` on coordinate rings is multiplication by `p`**: the composite `H^(p) ⟶ H ⟶ H^(p)` of
the relative Frobenius and the Verschiebung is the `p`-th convolution power of the identity, which
is the comorphism of multiplication by `p` on the twist `G^(p) = Spec H^(p)`. -/
theorem verschiebungBialgHom_comp_relativeFrobeniusBialgHom :
    toConv ((verschiebungBialgHom hk H).comp (relativeFrobeniusBialgHom hk H)) =
      toConv (BialgHom.id k (TensorAlong (powRingHom k p hk) H)) ^ p := by
  rw [← RingHom.tensorAlongMapBialgHom_id, ← ofConv_toConv (BialgHom.id k H),
    ← RingHom.tensorAlongMapBialgHom_convPow,
    ← relativeFrobeniusBialgHom_comp_verschiebungBialgHom hk]
  congr 1
  ext h
  simp [one_tmul_relativeFrobeniusBialgHom]

end Commutative

/-- Every homomorphism of finite projective cocommutative bialgebras commutes with the
Verschiebung. -/
theorem verschiebungBialgHom_naturality {K : Type*} [Semiring K] [Bialgebra k K]
    [IsCocomm k K] [Module.Finite k K] [Module.Projective k K] (g : H →ₐc[k] K) :
    (verschiebungBialgHom hk K).comp g =
      ((powRingHom k p hk).tensorAlongMapBialgHom g).comp (verschiebungBialgHom hk H) := by
  ext h
  refine tensorAlong_ext fun φ ↦ ?_
  simp [BialgHom.tensorAlongConvolutionDualBialgEquiv_naturality,
    tensorAlongConvolutionDualBialgEquiv_apply_verschiebungBialgHom, ← map_pow]

/-- The Verschiebung sends a group-like element `g` to `1 ⊗ g`. -/
theorem verschiebungBialgHom_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem k g) :
    verschiebungBialgHom hk H g = tmul 1 g := by
  refine tensorAlong_ext fun φ ↦ ?_
  have h := map_pow hg.evalConv φ p
  rw [hg.evalConv_apply, hg.evalConv_apply] at h
  simpa [tensorAlongConvolutionDualBialgEquiv_apply_verschiebungBialgHom] using h

variable (H) in
/-- **The Verschiebung commutes with base change.** For `f : k →+* B`, the Verschiebung of
`B ⊗[k, f] H` over `B` is the base change of that of `H` over `k`, once the twist of the base change
is identified with the base change of the twist. -/
theorem verschiebungBialgHom_baseChange {B : Type*} [CommSemiring B] (hB : (p : B) = 0)
    (f : k →+* B) :
    verschiebungBialgHom hB (TensorAlong f H) =
      (squareBialgEquiv H (f.powRingHom_comm hk hB).symm).symm.toBialgHom.comp
        (f.tensorAlongMapBialgHom (verschiebungBialgHom hk H)) := by
  have key (φ : ConvolutionDual k H) (x : TensorAlong (powRingHom k p hk) H) :
      ((powRingHom B p hB).tensorAlongConvolutionDualBialgEquiv (TensorAlong f H)
          (tmul 1 (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)))).ofConv
          ((squareBialgEquiv H (f.powRingHom_comm hk hB).symm).symm (tmul 1 x)) =
        f (((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)).ofConv x) := by
    induction x using TensorAlong.inductionOn with
    | tmul c h => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  ext h
  refine tensorAlong_ext fun ψ ↦ ?_
  obtain ⟨ψ, rfl⟩ := EquivLike.surjective (f.tensorAlongConvolutionDualBialgEquiv H) ψ
  induction ψ using TensorAlong.inductionOn with
  | tmul b φ =>
    -- Both sides are semilinear in `ψ`, so `b` may be taken to be `1`.
    have hb : (tmul 1 (f.tensorAlongConvolutionDualBialgEquiv H (tmul b φ)) :
          TensorAlong (powRingHom B p hB) _) =
        powRingHom B p hB b • tmul 1 (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)) := by
      have h1 : (tmul b φ : TensorAlong f (ConvolutionDual k H)) = b • tmul 1 φ := by simp
      rw [h1, map_smul]
      simpa only [includeRight_apply] using
        map_smulₛₗ (includeRight (powRingHom B p hB) (ConvolutionDual B (TensorAlong f H))) b
          (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ))
    simp only [hb, map_smul, ofConv_smul, LinearMap.smul_apply]
    congr 1
    simp [key, tensorAlongConvolutionDualBialgEquiv_apply_verschiebungBialgHom, -map_pow,
      ← map_pow, tmul_pow]
  | add x y hx hy => simp only [map_add, tmul_add, ofConv_add, LinearMap.add_apply, hx, hy]

end TauCeti
