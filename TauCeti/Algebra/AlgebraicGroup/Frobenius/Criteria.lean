/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Verschiebung
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.KilledByRank
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Etale.Weakly.Frobenius
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.Ideal.PowerStabilization
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Étale and infinitesimal group schemes through Frobenius and Verschiebung

Let `p` be a prime which vanishes in the commutative ring `k`, and let `G = Spec H` be an affine
monoid scheme over `k`, with relative Frobenius `F : G ⟶ G^(p)`. If `G` is commutative and finite
locally free, let `V : G^(p) ⟶ G` be its Verschiebung and let `G* = Spec H*` be its Cartier dual,
where `H*` is `TauCeti.ConvolutionDual k H`. This file reads off properties of `G` and `G*` from `F`
and `V`.

* If `G` is étale, then `F` is an isomorphism. If `G` is flat of finite presentation and `F` is a
  closed immersion, then `G` is étale.
* If `G` is of finite type, then some iterate of `F` is trivial if and only if `G` is infinitesimal,
  that is, the augmentation ideal of `H` is nilpotent. For finite `G` over a connected Artinian
  base, for instance over a field, this says that `G` is connected.
* Cartier duality exchanges `F` and `V`. So `G*` is étale if and only if `V` is an isomorphism, and
  some iterate of `V` is trivial if and only if `G*` is infinitesimal.

As an application, let `G` be finite and commutative, and étale with étale Cartier dual. If
multiplication by `p ^ n` is trivial on `G`, then `G` is trivial, because multiplication by `p` is
the composite of the isomorphisms `V` and `F`. By Deligne's theorem this applies to group schemes of
order `p ^ n`.

A homomorphism `f` of bialgebras is the comorphism of the trivial homomorphism of monoid schemes
when `toConv f = 1`, where `1` is the counit of the source followed by the unit of the target. This
composite is defined, and is what `1` means here, even if `G` is not commutative, when bialgebra
homomorphisms need not form a monoid under convolution.

## Main results

* `TauCeti.relativeFrobeniusBialgHom_bijective`: `F` is an isomorphism if `G` is weakly étale, for
  instance étale.
* `TauCeti.etale_iff_relativeFrobeniusBialgHom_surjective`: a flat `G` of finite presentation is
  étale if and only if `F` is a closed immersion.
* `TauCeti.exists_toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff_isNilpotent_augmentationIdeal`:
  for `G` of finite type, some iterate of `F` is trivial if and only if `G` is infinitesimal.
* `TauCeti.exists_toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff_connectedSpace`: for finite `G`
  over a connected Artinian base, some iterate of `F` is trivial if and only if `G` is connected.
* `TauCeti.etale_convolutionDual_iff_verschiebungBialgHom_bijective`: for finite locally free
  commutative `G`, the dual `G*` is étale if and only if `V` is an isomorphism.
* `TauCeti.exists_toConv_iterateVerschiebungBialgHom_eq_one_iff_isNilpotent_augmentationIdeal`: for
  finite locally free commutative `G`, some iterate of `V` is trivial if and only if `G*` is
  infinitesimal.
* `TauCeti.exists_toConv_iterateVerschiebungBialgHom_eq_one_iff_connectedSpace`: for finite locally
  free commutative `G` over a connected Artinian base, some iterate of `V` is trivial if and only if
  `G*` is connected.
* `TauCeti.bijective_algebraMap_of_etale_of_etale_convolutionDual`,
  `TauCeti.bijective_algebraMap_of_etale_of_etale_convolutionDual_of_rankAtStalk`: a finite
  commutative monoid scheme killed by a power of `p`, for instance a group scheme of `p`-power
  order, which is étale with étale Cartier dual is trivial.

## References

* R. Pink, *Finite group schemes*, lecture notes, ETH Zürich, 2004/05, §§14 and 15.
-/

public section

open Coalgebra WithConv

namespace TauCeti

open TensorAlong

variable {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0)

section Frobenius

variable (H : Type*) [CommRing H] [Bialgebra k H]

/-- **The relative Frobenius of a weakly étale affine monoid scheme is an isomorphism.** -/
theorem relativeFrobeniusBialgHom_bijective [Algebra.WeaklyEtale k H] :
    Function.Bijective (relativeFrobeniusBialgHom hk H) := by
  rw [funext (relativeFrobeniusBialgHom_apply hk)]
  exact relativeFrobeniusAlgHom_bijective hk H

/-- **A flat affine monoid scheme of finite presentation is étale if and only if its relative
Frobenius is a closed immersion**, in which case it is an isomorphism by
`TauCeti.relativeFrobeniusBialgHom_bijective`. -/
theorem etale_iff_relativeFrobeniusBialgHom_surjective [Module.Flat k H]
    [Algebra.FinitePresentation k H] :
    Algebra.Etale k H ↔ Function.Surjective (relativeFrobeniusBialgHom hk H) := by
  rw [funext (relativeFrobeniusBialgHom_apply hk)]
  exact etale_iff_relativeFrobeniusAlgHom_surjective hk

/-- The `n`-fold relative Frobenius of an affine monoid scheme is trivial if and only if the
`p ^ n`-th power of every element of the augmentation ideal vanishes. -/
theorem toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff (n : ℕ) :
    toConv (iterateRelativeFrobeniusBialgHom hk H n) = 1 ↔
      ∀ x ∈ Bialgebra.AugmentationIdeal k H, x ^ p ^ n = 0 := by
  have hF (x : H) : iterateRelativeFrobeniusBialgHom hk H n (tmul 1 x) =
      algebraMap k H (counit (R := k) (tmul 1 x : TensorAlong (powRingHom k p hk ^ n) H)) ↔
        (x - algebraMap k H (counit x)) ^ p ^ n = 0 := by
    have h := map_sub (powRingHom H p (natCast_eq_zero_of_algebra hk H) ^ n) x
      (algebraMap k H (counit x))
    simp only [RingHom.coe_pow, iterate_powRingHom] at h
    simp [h, sub_eq_zero]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hx' : counit (R := k) x = 0 := by simpa [RingHom.mem_ker] using hx
    simpa [hx'] using (hF x).1 (BialgHom.toConv_eq_one_iff.1 h _)
  · rw [← toConv_ofConv 1, toConv_injective.eq_iff]
    exact bialgHom_ext fun x ↦
      ((hF x).2 (h _ (by simp [RingHom.mem_ker]))).trans (BialgHom.convOne_apply _).symm

/-- **An affine monoid scheme of finite type is infinitesimal if and only if some iterate of its
relative Frobenius is trivial.** Infinitesimal means that the augmentation ideal is nilpotent. -/
theorem exists_toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff_isNilpotent_augmentationIdeal
    [Algebra.FiniteType k H] :
    (∃ n, toConv (iterateRelativeFrobeniusBialgHom hk H n) = 1) ↔
      IsNilpotent (Bialgebra.AugmentationIdeal k H) := by
  simp_rw [toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n, fun x hx ↦ ?_⟩⟩
  · exact (_root_.Bialgebra.counitAlgHom k H).fg_ker_of_finiteType.isNilpotent_iff_le_nilradical.2
      fun x hx ↦ ⟨p ^ n, hn x hx⟩
  · exact Ideal.pow_eq_zero_of_mem hn (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hx

variable {H} in
/-- An affine monoid scheme over a connected base is connected if some iterate of its relative
Frobenius is trivial. -/
theorem connectedSpace_of_toConv_iterateRelativeFrobeniusBialgHom_eq_one
    [ConnectedSpace (PrimeSpectrum k)] {n : ℕ}
    (h : toConv (iterateRelativeFrobeniusBialgHom hk H n) = 1) :
    ConnectedSpace (PrimeSpectrum H) :=
  RingHom.connectedSpace_primeSpectrum_of_ker_le_nilradical
    (_root_.Bialgebra.counitAlgHom k H : H →+* k)
    fun x hx ↦ ⟨p ^ n, (toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff hk H n).1 h x hx⟩

/-- **A finite monoid scheme over a connected Artinian base, for instance over a field, is connected
if and only if some iterate of its relative Frobenius is trivial.** -/
theorem exists_toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff_connectedSpace
    [IsArtinianRing k] [ConnectedSpace (PrimeSpectrum k)] [Module.Finite k H] :
    (∃ n, toConv (iterateRelativeFrobeniusBialgHom hk H n) = 1) ↔
      ConnectedSpace (PrimeSpectrum H) := by
  refine ⟨fun ⟨n, h⟩ ↦ connectedSpace_of_toConv_iterateRelativeFrobeniusBialgHom_eq_one hk h,
    fun _ ↦ ?_⟩
  rw [exists_toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff_isNilpotent_augmentationIdeal]
  -- Some power of the augmentation ideal is idempotent, hence zero since `Spec H` is connected.
  have : IsArtinianRing H := .of_finite k H
  have : Nontrivial k := nontrivial_of_connectedSpace_primeSpectrum
  obtain ⟨n, hn⟩ := (Bialgebra.AugmentationIdeal k H).exists_isIdempotentElem_pow
  have hfg := ((_root_.Bialgebra.counitAlgHom k H).fg_ker_of_finiteType).pow (n := n + 2)
  exact ⟨n + 2, Ideal.eq_bot_of_isIdempotentElem_of_ne_top hfg hn fun h ↦
    RingHom.ker_ne_top _ (top_le_iff.1 (h ▸ Ideal.pow_le_self (by simp)))⟩

end Frobenius

section Verschiebung

/-- **The finite dual of a finite projective cocommutative bialgebra `H` is étale if and only if the
Verschiebung of `H` is bijective.** For commutative `H`, this says that the Cartier dual of the
commutative monoid scheme `Spec H` is étale if and only if its Verschiebung is an isomorphism. -/
theorem etale_convolutionDual_iff_verschiebungBialgHom_bijective (H : Type*) [Semiring H]
    [Bialgebra k H] [IsCocomm k H] [Module.Finite k H] [Module.Projective k H] :
    Algebra.Etale k (ConvolutionDual k H) ↔ Function.Bijective (verschiebungBialgHom hk H) := by
  have := Module.finitePresentation_of_projective k (ConvolutionDual k H)
  have hF : Function.Bijective (relativeFrobeniusBialgHom hk (ConvolutionDual k H)) ↔
      Function.Bijective (verschiebungBialgHom hk H) := by
    rw [← map_verschiebungBialgHom, BialgHom.coe_comp, BialgEquiv.coe_toBialgHom,
      ← ConvolutionDual.map_bijective_iff k]
    exact EquivLike.bijective_comp ((powRingHom k p hk).tensorAlongConvolutionDualBialgEquiv H) _
  rw [← hF]
  exact ⟨fun _ ↦ relativeFrobeniusBialgHom_bijective hk _,
    fun h ↦ (etale_iff_relativeFrobeniusBialgHom_surjective hk _).2 h.2⟩

variable (H : Type*) [CommSemiring H] [Bialgebra k H] [IsCocomm k H] [Module.Finite k H]
  [Module.Projective k H]

/-- **The Cartier dual of a finite locally free commutative monoid scheme is infinitesimal if and
only if some iterate of the Verschiebung is trivial.** -/
theorem exists_toConv_iterateVerschiebungBialgHom_eq_one_iff_isNilpotent_augmentationIdeal :
    (∃ n, toConv (iterateVerschiebungBialgHom hk H n) = 1) ↔
      IsNilpotent (Bialgebra.AugmentationIdeal k (ConvolutionDual k H)) := by
  simp_rw [toConv_iterateVerschiebungBialgHom_eq_one_iff,
    exists_toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff_isNilpotent_augmentationIdeal]

variable {H} in
/-- The Cartier dual of a finite locally free commutative monoid scheme over a connected base is
connected if some iterate of the Verschiebung is trivial. -/
theorem connectedSpace_convolutionDual_of_toConv_iterateVerschiebungBialgHom_eq_one
    [ConnectedSpace (PrimeSpectrum k)] {n : ℕ}
    (h : toConv (iterateVerschiebungBialgHom hk H n) = 1) :
    ConnectedSpace (PrimeSpectrum (ConvolutionDual k H)) :=
  connectedSpace_of_toConv_iterateRelativeFrobeniusBialgHom_eq_one hk
    ((toConv_iterateVerschiebungBialgHom_eq_one_iff hk H n).1 h)

/-- **The Cartier dual of a finite free commutative monoid scheme over a connected Artinian base,
for instance over a field, is connected if and only if some iterate of the Verschiebung is
trivial.** -/
theorem exists_toConv_iterateVerschiebungBialgHom_eq_one_iff_connectedSpace
    [IsArtinianRing k] [ConnectedSpace (PrimeSpectrum k)] :
    (∃ n, toConv (iterateVerschiebungBialgHom hk H n) = 1) ↔
      ConnectedSpace (PrimeSpectrum (ConvolutionDual k H)) := by
  simp_rw [toConv_iterateVerschiebungBialgHom_eq_one_iff,
    exists_toConv_iterateRelativeFrobeniusBialgHom_eq_one_iff_connectedSpace]

end Verschiebung

include hk in
/-- **A finite commutative monoid scheme killed by a power of `p` over a ring in which `p` vanishes
is trivial if it is étale and has étale Cartier dual.** Triviality is stated on coordinate rings:
the structure map `k → H` is bijective. -/
theorem bijective_algebraMap_of_etale_of_etale_convolutionDual {H : Type*} [CommRing H]
    [Bialgebra k H] [IsCocomm k H] [Module.Finite k H] [Algebra.Etale k H]
    [Algebra.Etale k (ConvolutionDual k H)] {n : ℕ}
    (hn : toConv (BialgHom.id k H) ^ p ^ n = 1) : Function.Bijective (algebraMap k H) := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation k H
  have : Module.Projective k H := Module.Flat.projective_of_finitePresentation
  -- Multiplication by `p` is the composite of the Verschiebung and the relative Frobenius.
  have hp : Function.Bijective (toConv (BialgHom.id k H) ^ p).ofConv := by
    rw [← relativeFrobeniusBialgHom_comp_verschiebungBialgHom hk, ofConv_toConv,
      BialgHom.coe_comp]
    exact (relativeFrobeniusBialgHom_bijective hk H).comp
      ((etale_convolutionDual_iff_verschiebungBialgHom_bijective hk H).1 inferInstance)
  have hpow (m : ℕ) : Function.Bijective (toConv (BialgHom.id k H) ^ p ^ m).ofConv := by
    induction m with
    | zero => simpa using Function.bijective_id
    | succ m ih =>
      rw [pow_succ, pow_mul, ← toConv_ofConv (toConv (BialgHom.id k H) ^ p ^ m),
        ← BialgHom.comp_id_pow, ofConv_toConv, BialgHom.coe_comp]
      exact ih.comp hp
  refine ⟨Bialgebra.algebraMap_injective H, fun h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (hn ▸ hpow n).2 h
  exact ⟨counit x, (BialgHom.toConv_eq_one_iff.1 (toConv_ofConv _) x).symm⟩

include hk in
/-- **A finite commutative group scheme of `p`-power order over a ring in which `p` vanishes is
trivial if it is étale and has étale Cartier dual**, since it is killed by its order. -/
theorem bijective_algebraMap_of_etale_of_etale_convolutionDual_of_rankAtStalk {H : Type*}
    [CommRing H] [HopfAlgebra k H] [IsCocomm k H] [Module.Finite k H] [Algebra.Etale k H]
    [Algebra.Etale k (ConvolutionDual k H)] {n : ℕ}
    (hn : ∀ q, Module.rankAtStalk (R := k) H q = p ^ n) : Function.Bijective (algebraMap k H) :=
  bijective_algebraMap_of_etale_of_etale_convolutionDual hk <|
    BialgHom.convToAlgHom_injective <| by
      rw [map_pow, map_one]
      exact AlgHom.convPow_eq_one_of_rankAtStalk hn _

end TauCeti
