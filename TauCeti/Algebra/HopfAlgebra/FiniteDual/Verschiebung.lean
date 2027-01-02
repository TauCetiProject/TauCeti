/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.RelativeFrobenius
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Along
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.Contraction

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
* `TauCeti.iterateVerschiebungBialgHom`: the comorphism `H →ₐc[k] H^(p^n)` of the `n`-fold
  Verschiebung.

## Main results

* `TauCeti.map_verschiebungBialgHom`, `TauCeti.map_relativeFrobeniusBialgHom`: finite duality
  exchanges the relative Frobenius and the Verschiebung.
* `TauCeti.toConv_pow_eq_relativeFrobeniusAlgHom_comp_tensorAlongMap_comp_verschiebungBialgHom`:
  the formula for the convolution `p`-th power of a linear map.
* `TauCeti.relativeFrobeniusBialgHom_comp_verschiebungBialgHom`,
  `TauCeti.verschiebungBialgHom_comp_relativeFrobeniusBialgHom`: the two composites of `F` and `V`
  are multiplication by `p` on `G` and on `G^(p)`.
* `TauCeti.verschiebungBialgHom_naturality`: every homomorphism commutes with the Verschiebung.
* `TauCeti.verschiebungBialgHom_baseChange`: the Verschiebung commutes with base change.
* `TauCeti.verschiebungBialgHom_of_isGroupLikeElem`: the Verschiebung sends a group-like `g` to
  `1 ⊗ g`.
* `TauCeti.map_iterateVerschiebungBialgHom`: the dual of the `n`-fold Verschiebung is the `n`-fold
  relative Frobenius of the dual.
* `TauCeti.iterateVerschiebungBialgHom_naturality`,
  `TauCeti.iterateVerschiebungBialgHom_baseChange`: the `n`-fold Verschiebung commutes with every
  homomorphism and with base change.
* `TauCeti.iterateRelativeFrobeniusBialgHom_comp_iterateVerschiebungBialgHom`,
  `TauCeti.iterateVerschiebungBialgHom_comp_iterateRelativeFrobeniusBialgHom`: the two composites of
  the `n`-fold relative Frobenius and the `n`-fold Verschiebung are multiplication by `p ^ n` on `G`
  and on `G^(p^n)`.
* `TauCeti.toConv_iterateVerschiebungBialgHom_eq_one_iff`: the `n`-fold Verschiebung is trivial if
  and only if the `n`-fold relative Frobenius of the dual is trivial.

## References

* R. Pink, *Finite group schemes*, lecture notes, ETH Zürich, 2004/05, §14.
* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé VII_A, §4.
-/

public section

noncomputable section

open Coalgebra WithConv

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
@[simp, grind =]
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
  simp

/-- **The dual of the relative Frobenius is the Verschiebung of the dual.** -/
theorem map_relativeFrobeniusBialgHom (H : Type*) [CommSemiring H] [Bialgebra k H]
    [Module.Finite k H] [Module.Projective k H] :
    ConvolutionDual.map k (relativeFrobeniusBialgHom hk H) =
      ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H).toBialgHom.comp
        (verschiebungBialgHom hk (ConvolutionDual k H)) := by
  ext φ : 1
  refine WithConv.ofConv_injective (TensorAlong.ext fun h ↦ ?_)
  simp [RingHom.tensorAlongConvolutionDualBialgEquiv_apply_tmul, ← map_pow]

/-- **Convolution `p`-th powers factor through the Verschiebung.** For a commutative `k`-algebra
`A`, the `p`-th convolution power of a linear map `g : H →ₗ[k] A` is the composite
`H ⟶ H^(p) ⟶ A^(p) ⟶ A` of the Verschiebung of `H`, the twist of `g`, and the relative Frobenius
of `A`. -/
theorem toConv_pow_eq_relativeFrobeniusAlgHom_comp_tensorAlongMap_comp_verschiebungBialgHom
    {A : Type*} [CommSemiring A] [Algebra k A] (g : H →ₗ[k] A) :
    toConv g ^ p = toConv ((relativeFrobeniusAlgHom hk A).toLinearMap ∘ₗ
      TensorAlong.map _ g ∘ₗ (verschiebungBialgHom hk H : H →ₗ[k] _)) := by
  induction g using LinearMap.induction_on_smulRight with
  | add g g' hg hg' =>
    have hadd := map_add (powRingHom (WithConv (H →ₗ[k] A)) p (natCast_eq_zero_of_algebra hk _))
      (toConv g) (toConv g')
    simp only [powRingHom_apply] at hadd
    rw [toConv_add, hadd, hg, hg']
    ext h
    simp
  | smulRight φ a =>
    have hφ : toConv (φ.smulRight a) =
        a • (Algebra.ofId k A).convPostcomp (C := H) (toConv φ) := by
      ext h
      simp [Algebra.smul_def (φ h) a, mul_comm]
    have key (z : TensorAlong (powRingHom k p hk) H) :
        relativeFrobeniusAlgHom hk A (TensorAlong.map _ (φ.smulRight a) z) =
          a ^ p * algebraMap k A
            (((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H
              (tmul 1 (toConv φ))).ofConv z) := by
      induction z using TensorAlong.inductionOn with
      | tmul c x => simp [Algebra.smul_def, mul_pow]; ring
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    rw [hφ, smul_pow, ← map_pow]
    ext h
    simp [-map_pow, key]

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
    (toConv_pow_eq_relativeFrobeniusAlgHom_comp_tensorAlongMap_comp_verschiebungBialgHom
      hk LinearMap.id).symm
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
  simp [BialgHom.tensorAlongConvolutionDualBialgEquiv_naturality, ← map_pow]

/-- The Verschiebung sends a group-like element `g` to `1 ⊗ g`. -/
theorem verschiebungBialgHom_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem k g) :
    verschiebungBialgHom hk H g = tmul 1 g := by
  refine tensorAlong_ext fun φ ↦ ?_
  have h := map_pow hg.evalConv φ p
  rw [hg.evalConv_apply, hg.evalConv_apply] at h
  simpa using h

omit [IsCocomm k H] in
variable (H) in
/-- Homomorphisms `V : H →ₐc[k] k ⊗[k, σ] H` whose transpose is the `q`-th power map of the finite
dual commute with base change. This covers the Verschiebung and its iterates. -/
private theorem baseChange_of_transpose_eq_pow {B : Type*} [CommSemiring B] {f : k →+* B}
    {σ : k →+* k} {τ : B →+* B} (hsq : f.comp σ = τ.comp f) {q : ℕ}
    {V : H →ₐc[k] TensorAlong σ H} {V' : TensorAlong f H →ₐc[B] TensorAlong τ (TensorAlong f H)}
    (hV : ∀ (φ : ConvolutionDual k H) (h : H),
      (σ.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)).ofConv (V h) = (φ ^ q).ofConv h)
    (hV' : ∀ (φ : ConvolutionDual B (TensorAlong f H)) (h : TensorAlong f H),
      (τ.tensorAlongConvolutionDualBialgEquiv _ (tmul 1 φ)).ofConv (V' h) = (φ ^ q).ofConv h) :
    V' = (squareBialgEquiv H hsq.symm).symm.toBialgHom.comp (f.tensorAlongMapBialgHom V) := by
  have key (φ : ConvolutionDual k H) (x : TensorAlong σ H) :
      (τ.tensorAlongConvolutionDualBialgEquiv (TensorAlong f H)
          (tmul 1 (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)))).ofConv
          ((squareBialgEquiv H hsq.symm).symm (tmul 1 x)) =
        f ((σ.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)).ofConv x) := by
    induction x using TensorAlong.inductionOn with
    | tmul c h =>
      have hφ : f (σ (φ.ofConv h)) = τ (f (φ.ofConv h)) := by simpa using congr($hsq (φ.ofConv h))
      simp [hφ]
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  ext h
  refine tensorAlong_ext fun ψ ↦ ?_
  obtain ⟨ψ, rfl⟩ := EquivLike.surjective (f.tensorAlongConvolutionDualBialgEquiv H) ψ
  induction ψ using TensorAlong.inductionOn with
  | tmul b φ =>
    -- Both sides are semilinear in `ψ`, so `b` may be taken to be `1`.
    have hb : (tmul 1 (f.tensorAlongConvolutionDualBialgEquiv H (tmul b φ)) : TensorAlong τ _) =
        τ b • tmul 1 (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)) := by
      have h1 : (tmul b φ : TensorAlong f (ConvolutionDual k H)) = b • tmul 1 φ := by simp
      rw [h1, map_smul]
      simpa only [includeRight_apply] using
        map_smulₛₗ (includeRight τ (ConvolutionDual B (TensorAlong f H))) b
          (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ))
    simp only [hb, map_smul, ofConv_smul, LinearMap.smul_apply]
    congr 1
    simp [key, hV, hV', -map_pow, ← map_pow, tmul_pow]
  | add x y hx hy => simp only [map_add, tmul_add, ofConv_add, LinearMap.add_apply, hx, hy]

variable (H) in
/-- **The Verschiebung commutes with base change.** For `f : k →+* B`, the Verschiebung of
`B ⊗[k, f] H` over `B` is the base change of that of `H` over `k`, once the twist of the base change
is identified with the base change of the twist. -/
theorem verschiebungBialgHom_baseChange {B : Type*} [CommSemiring B] (hB : (p : B) = 0)
    (f : k →+* B) :
    verschiebungBialgHom hB (TensorAlong f H) =
      (squareBialgEquiv H (f.powRingHom_comm hk hB).symm).symm.toBialgHom.comp
        (f.tensorAlongMapBialgHom (verschiebungBialgHom hk H)) :=
  baseChange_of_transpose_eq_pow H (f.powRingHom_comm hk hB) (q := p)
    (fun φ h ↦ by simp) fun φ h ↦ by simp

section Iterate

variable (H) in
/-- The **`n`-fold Verschiebung** `H →ₐc[k] H^(p^n)` of a finite projective cocommutative bialgebra
`H` over a semiring `k` in which the prime `p` vanishes. Here `H^(p^n)` is the base change of `H`
along the `n`-th power of the Frobenius of `k`. The `(n + 1)`-fold Verschiebung is the `n`-fold one
followed by the base change `H^(p^n) → (H^(p))^(p^n)` of the Verschiebung. -/
def iterateVerschiebungBialgHom : ∀ n : ℕ, H →ₐc[k] TensorAlong (powRingHom k p hk ^ n) H
  | 0 => ((powRingHom k p hk).tensorAlongPowZeroBialgEquiv H).symm.toBialgHom
  | n + 1 => (((powRingHom k p hk).tensorAlongPowSuccBialgEquiv n H).toBialgHom.comp
      ((powRingHom k p hk ^ n).tensorAlongMapBialgHom (verschiebungBialgHom hk H))).comp
        (iterateVerschiebungBialgHom n)

variable (H) in
@[simp]
theorem iterateVerschiebungBialgHom_zero :
    iterateVerschiebungBialgHom hk H 0 =
      ((powRingHom k p hk).tensorAlongPowZeroBialgEquiv H).symm.toBialgHom :=
  (rfl)

variable (H) in
theorem iterateVerschiebungBialgHom_succ (n : ℕ) :
    iterateVerschiebungBialgHom hk H (n + 1) =
      (((powRingHom k p hk).tensorAlongPowSuccBialgEquiv n H).toBialgHom.comp
        ((powRingHom k p hk ^ n).tensorAlongMapBialgHom (verschiebungBialgHom hk H))).comp
          (iterateVerschiebungBialgHom hk H n) :=
  (rfl)

/-- The `n`-fold Verschiebung is the transpose of the `n`-fold relative Frobenius of the finite
dual, for the pairing of `(H*)^(p^n)` with `H^(p^n)`. -/
@[simp, grind =]
theorem tensorAlongConvolutionDualBialgEquiv_apply_iterateVerschiebungBialgHom (n : ℕ)
    (x : TensorAlong (powRingHom k p hk ^ n) (ConvolutionDual k H)) (h : H) :
    ((powRingHom k p hk ^ n).tensorAlongConvolutionDualBialgEquiv H x).ofConv
        (iterateVerschiebungBialgHom hk H n h) =
      (iterateRelativeFrobeniusBialgHom hk (ConvolutionDual k H) n x).ofConv h := by
  induction n generalizing h with
  | zero =>
    induction x using TensorAlong.inductionOn with
    | tmul c φ => simp
    | add x y hx hy => simp only [map_add, ofConv_add, LinearMap.add_apply, hx, hy]
  | succ n ih =>
    -- The pairing of `(H*)^(p^(n+1))` with `H^(p^(n+1))` is computed in two stages.
    have key (c : k) (φ : ConvolutionDual k H)
        (z : TensorAlong (powRingHom k p hk ^ n) (TensorAlong (powRingHom k p hk) H)) :
        ((powRingHom k p hk ^ (n + 1)).tensorAlongConvolutionDualBialgEquiv H (tmul c φ)).ofConv
            ((powRingHom k p hk).tensorAlongPowSuccBialgEquiv n H z) =
          ((powRingHom k p hk ^ n).tensorAlongConvolutionDualBialgEquiv _
            (tmul c ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H
              (tmul 1 φ)))).ofConv z := by
      obtain ⟨w, rfl⟩ :=
        EquivLike.surjective ((powRingHom k p hk).tensorAlongPowSuccBialgEquiv n H).symm z
      induction w using TensorAlong.inductionOn with
      | tmul d h => simp [pow_succ]
      | add x y hx hy => simp only [map_add, hx, hy]
    induction x using TensorAlong.inductionOn with
    | tmul c φ =>
      have hφ : ConvolutionDual.map k (verschiebungBialgHom hk H)
          ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)) = φ ^ p := by
        simpa using congr($(map_verschiebungBialgHom hk H) (tmul 1 φ))
      simp [iterateVerschiebungBialgHom_succ, key, hφ, ih,
        BialgHom.tensorAlongConvolutionDualBialgEquiv_naturality, ← pow_mul, pow_succ', -map_pow]
    | add x y hx hy => simp only [map_add, ofConv_add, LinearMap.add_apply, hx, hy]

variable (H) in
/-- **The dual of the `n`-fold Verschiebung is the `n`-fold relative Frobenius of the dual.** -/
theorem map_iterateVerschiebungBialgHom (n : ℕ) :
    (ConvolutionDual.map k (iterateVerschiebungBialgHom hk H n)).comp
        ((powRingHom k p hk ^ n).tensorAlongConvolutionDualBialgEquiv H).toBialgHom =
      iterateRelativeFrobeniusBialgHom hk (ConvolutionDual k H) n := by
  ext φ h
  simp

/-- Every homomorphism of finite projective cocommutative bialgebras commutes with the `n`-fold
Verschiebung. -/
theorem iterateVerschiebungBialgHom_naturality {K : Type*} [Semiring K] [Bialgebra k K]
    [IsCocomm k K] [Module.Finite k K] [Module.Projective k K] (g : H →ₐc[k] K) (n : ℕ) :
    (iterateVerschiebungBialgHom hk K n).comp g =
      ((powRingHom k p hk ^ n).tensorAlongMapBialgHom g).comp
        (iterateVerschiebungBialgHom hk H n) := by
  ext h
  refine tensorAlong_ext fun φ ↦ ?_
  simp [BialgHom.tensorAlongConvolutionDualBialgEquiv_naturality, ← map_pow]

variable (H) in
/-- The onefold Verschiebung is the Verschiebung, once `H^(p^1)` is identified with `H^(p)`. -/
theorem iterateVerschiebungBialgHom_one :
    iterateVerschiebungBialgHom hk H 1 =
      (congrBialgEquiv H (pow_one (powRingHom k p hk)).symm).toBialgHom.comp
        (verschiebungBialgHom hk H) := by
  have key (z : TensorAlong (powRingHom k p hk) H) :
      (powRingHom k p hk).tensorAlongPowSuccBialgEquiv 0 H (tmul 1 z) =
        congrBialgEquiv H (pow_one (powRingHom k p hk)).symm z := by
    induction z using TensorAlong.inductionOn with
    | tmul c h => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  ext h
  simp [iterateVerschiebungBialgHom_succ, key]

/-- **The dual of the `n`-fold relative Frobenius is the `n`-fold Verschiebung of the dual.** -/
theorem map_iterateRelativeFrobeniusBialgHom (H : Type*) [CommSemiring H] [Bialgebra k H]
    [Module.Finite k H] [Module.Projective k H] (n : ℕ) :
    ConvolutionDual.map k (iterateRelativeFrobeniusBialgHom hk H n) =
      ((powRingHom k p hk ^ n).tensorAlongConvolutionDualBialgEquiv H).toBialgHom.comp
        (iterateVerschiebungBialgHom hk (ConvolutionDual k H) n) := by
  ext φ : 1
  refine WithConv.ofConv_injective (TensorAlong.ext fun h ↦ ?_)
  simp [RingHom.tensorAlongConvolutionDualBialgEquiv_apply_tmul, ← map_pow]

/-- **The composite of the `n`-fold Verschiebung and the `n`-fold relative Frobenius is
multiplication by `p ^ n`**: `H ⟶ H^(p^n) ⟶ H` is the `p ^ n`-th convolution power of the identity,
which is the comorphism of multiplication by `p ^ n` on `G = Spec H`. -/
theorem iterateRelativeFrobeniusBialgHom_comp_iterateVerschiebungBialgHom (H : Type*)
    [CommSemiring H] [Bialgebra k H] [IsCocomm k H] [Module.Finite k H] [Module.Projective k H]
    (n : ℕ) :
    toConv ((iterateRelativeFrobeniusBialgHom hk H n).comp (iterateVerschiebungBialgHom hk H n)) =
      toConv (BialgHom.id k H) ^ p ^ n := by
  induction n with
  | zero => exact WithConv.ofConv_injective (by ext; simp)
  | succ n ih =>
    -- Naturality of the `n`-fold relative Frobenius moves it past the inner `F ∘ V`.
    have h : (iterateRelativeFrobeniusBialgHom hk H (n + 1)).comp
          (iterateVerschiebungBialgHom hk H (n + 1)) =
        ((relativeFrobeniusBialgHom hk H).comp (verschiebungBialgHom hk H)).comp
          ((iterateRelativeFrobeniusBialgHom hk H n).comp
            (iterateVerschiebungBialgHom hk H n)) := by
      rw [← BialgHom.comp_assoc, ← iterateRelativeFrobeniusBialgHom_naturality,
        RingHom.tensorAlongMapBialgHom_comp]
      ext x
      simp [iterateRelativeFrobeniusBialgHom_succ, iterateVerschiebungBialgHom_succ]
    calc _ = toConv (((relativeFrobeniusBialgHom hk H).comp (verschiebungBialgHom hk H)).comp
              (toConv (BialgHom.id k H) ^ p ^ n).ofConv) := by rw [h, ← ih, ofConv_toConv]
      _ = toConv ((relativeFrobeniusBialgHom hk H).comp (verschiebungBialgHom hk H)) ^ p ^ n := by
        rw [BialgHom.comp_id_pow]
      _ = _ := by
        rw [relativeFrobeniusBialgHom_comp_verschiebungBialgHom, ← pow_mul, ← pow_succ']

/-- **The composite of the `n`-fold relative Frobenius and the `n`-fold Verschiebung is
multiplication by `p ^ n`**: `H^(p^n) ⟶ H ⟶ H^(p^n)` is the `p ^ n`-th convolution power of the
identity, which is the comorphism of multiplication by `p ^ n` on `G^(p^n) = Spec H^(p^n)`. -/
theorem iterateVerschiebungBialgHom_comp_iterateRelativeFrobeniusBialgHom (H : Type*)
    [CommSemiring H] [Bialgebra k H] [IsCocomm k H] [Module.Finite k H] [Module.Projective k H]
    (n : ℕ) :
    toConv ((iterateVerschiebungBialgHom hk H n).comp (iterateRelativeFrobeniusBialgHom hk H n)) =
      toConv (BialgHom.id k (TensorAlong (powRingHom k p hk ^ n) H)) ^ p ^ n := by
  rw [← RingHom.tensorAlongMapBialgHom_id, ← ofConv_toConv (BialgHom.id k H),
    ← RingHom.tensorAlongMapBialgHom_convPow,
    ← iterateRelativeFrobeniusBialgHom_comp_iterateVerschiebungBialgHom hk]
  congr 1
  ext h
  simp [one_tmul_iterateRelativeFrobeniusBialgHom]

/-- The `n`-fold Verschiebung sends a group-like element `g` to `1 ⊗ g`. -/
theorem iterateVerschiebungBialgHom_of_isGroupLikeElem (n : ℕ) {g : H} (hg : IsGroupLikeElem k g) :
    iterateVerschiebungBialgHom hk H n g = tmul 1 g := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [iterateVerschiebungBialgHom_succ, ih, verschiebungBialgHom_of_isGroupLikeElem hk hg]

variable (H) in
/-- **The `n`-fold Verschiebung commutes with base change**, once the twist of the base change is
identified with the base change of the twist. -/
theorem iterateVerschiebungBialgHom_baseChange {B : Type*} [CommSemiring B] (hB : (p : B) = 0)
    (f : k →+* B) (n : ℕ) :
    iterateVerschiebungBialgHom hB (TensorAlong f H) n =
      (squareBialgEquiv H (f.powRingHom_pow_comm hk hB n).symm).symm.toBialgHom.comp
        (f.tensorAlongMapBialgHom (iterateVerschiebungBialgHom hk H n)) :=
  baseChange_of_transpose_eq_pow H (f.powRingHom_pow_comm hk hB n) (q := p ^ n)
    (fun φ h ↦ by simp) fun φ h ↦ by simp

/-- The `n`-fold Verschiebung is trivial if and only if the `n`-fold relative Frobenius of the
finite dual is trivial. -/
theorem toConv_iterateVerschiebungBialgHom_eq_one_iff (H : Type*) [CommSemiring H] [Bialgebra k H]
    [IsCocomm k H] [Module.Finite k H] [Module.Projective k H] (n : ℕ) :
    toConv (iterateVerschiebungBialgHom hk H n) = 1 ↔
      toConv (iterateRelativeFrobeniusBialgHom hk (ConvolutionDual k H) n) = 1 := by
  rw [← ConvolutionDual.toConv_map_eq_one_iff k, BialgHom.toConv_eq_one_iff,
    BialgHom.toConv_eq_one_iff, ← map_iterateVerschiebungBialgHom,
    (EquivLike.surjective
      ((powRingHom k p hk ^ n).tensorAlongConvolutionDualBialgEquiv H)).forall]
  simp

end Iterate

end TauCeti
