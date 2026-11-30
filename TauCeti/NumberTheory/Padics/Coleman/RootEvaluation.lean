/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Padics.Coleman.Norm

import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Norm.FullSetOfSections.AdjoinRoot
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Root-of-unity evaluation of Coleman's trace and norm

For a prime `p`, a `(p)`-adically complete commutative ring `O`, a ring homomorphism `ρ : O →+* S`
into a complete Hausdorff linearly topologized domain `S`, and a primitive `p`-th root of unity
`ζ ∈ S` with `ζ - 1` topologically nilpotent, this file proves (using
`PowerSeries.eval₂_frobeniusSubst` from `TauCeti.RingTheory.PowerSeries.FrobeniusBasis`):
1. The sum of `(map ρ F)(ζ ^ i * (1 + X) - 1)` over `i : Fin p` equals `map ρ (Φ(τ(F)))`
   (`IsPrimitiveRoot.sum_eval₂_map_eq_map_frobeniusSubst_trace`).
2. The product of `(map ρ F)(ζ ^ i * (1 + X) - 1)` over `i : Fin p` equals `map ρ (Φ(N(F)))`
   (`IsPrimitiveRoot.prod_eval₂_map_eq_map_frobeniusSubst_norm`), giving the norm characterization
   `map ρ (Φ(G)) = ∏ i, (map ρ F)(ζ ^ i * (1 + X) - 1) ↔ G = N(F)` whenever `ρ` is injective
   (`IsPrimitiveRoot.map_frobeniusSubst_eq_prod_eval₂_map_iff`).

## Main results

* `IsPrimitiveRoot.sum_eval₂_map_eq_map_frobeniusSubst_trace`: trace identity at primitive `p`-th
  roots of unity.
* `IsPrimitiveRoot.prod_eval₂_map_eq_map_frobeniusSubst_norm`: norm product formula at primitive
  `p`-th roots of unity.
* `IsPrimitiveRoot.map_frobeniusSubst_eq_prod_eval₂_map_iff`: uniqueness characterization of
  Coleman's norm via root-of-unity products for injective `ρ`.

## References

* R. F. Coleman, *Division Values in Local Fields*, Invent. Math. 53 (1979), §IV (Thm. 11,
  Cor. 12(ii)).
* R. Sharifi, *Iwasawa Theory*, §5.4 (Lemma 5.4.14).
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions* (2025), Ch. 10
  (Lemmas 10.8–10.11).
* C. Birkbeck et al., `CBirkbeck/padic-L-functions` (`Coleman/NormOperator.lean`, commit
  `45307015169791f1316f23a459c8e92ed5961c54`), generalized here to arbitrary `(p)`-adically
  complete coefficient rings `O`.
-/

public noncomputable section

open PowerSeries
open scoped PowerSeries.WithPiTopology TensorProduct

namespace IsPrimitiveRoot

open TauCeti TauCeti.Coleman

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem eval₂Hom_map_frobeniusSubst_mul_pow
    {O S : Type*} [CommRing O] [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζp : ζ ^ p = 1) (hζ_nil : IsTopologicallyNilpotent (ζ - 1))
    (ρ : O →+* S) (i n : ℕ) (a : O⟦X⟧) :
    eval₂CPowMulOneAddXSubOneHom hζ_nil i
        (PowerSeries.map ρ ((1 + X) ^ n * frobeniusSubst O p a)) =
      PowerSeries.map ρ (frobeniusSubst O p a) * (C (ζ ^ i) * (1 + X)) ^ n := by
  have h1 : PowerSeries.map ρ (1 + X) = 1 + X := by simp
  simp only [map_mul, map_pow, h1, map_frobeniusSubst,
    eval₂CPowMulOneAddXSubOneHom_one_add_X]
  rw [eval₂CPowMulOneAddXSubOneHom_apply, eval₂_frobeniusSubst hζp hζ_nil i]
  simp [mul_comm]

private theorem trace_and_norm_eval₂_map
    {O : Type*} [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    {S : Type*} [CommRing S] [IsDomain S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ : IsPrimitiveRoot ζ p) (hζ_nil : IsTopologicallyNilpotent (ζ - 1))
    (ρ : O →+* S) (F : O⟦X⟧) :
    (∑ i : Fin p, eval₂ C (C (ζ ^ (i : ℕ)) * (1 + X) - 1) (PowerSeries.map ρ F) =
        PowerSeries.map ρ (frobeniusSubst O p (trace p O F))) ∧
      (∏ i : Fin p, eval₂ C (C (ζ ^ (i : ℕ)) * (1 + X) - 1) (PowerSeries.map ρ F) =
        PowerSeries.map ρ (frobeniusSubst O p (norm p O F))) := by
  have : Nontrivial O := ρ.domain_nontrivial
  -- 1. Set up the base-change algebra along `ψ = (map ρ) ∘ Φ` and the `AdjoinRoot` equivalence `e`.
  let ψ : O⟦X⟧ →+* S⟦X⟧ := (PowerSeries.map ρ).comp (frobeniusSubst O p).toRingHom
  have hψ (x : O⟦X⟧) : ψ x = PowerSeries.map ρ (frobeniusSubst O p x) := rfl
  let : Algebra O⟦X⟧ S⟦X⟧ := ψ.toAlgebra
  let g : Polynomial O⟦X⟧ := Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧)
  have hg : g.Monic := Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  have hgψ : (g.map (algebraMap O⟦X⟧ S⟦X⟧)).Monic := hg.map (algebraMap O⟦X⟧ S⟦X⟧)
  have : Module.Free S⟦X⟧ (AdjoinRoot (g.map (algebraMap O⟦X⟧ S⟦X⟧))) := hgψ.free_adjoinRoot
  have : Module.Finite S⟦X⟧ (AdjoinRoot (g.map (algebraMap O⟦X⟧ S⟦X⟧))) := hgψ.finite_adjoinRoot
  have h1X : (1 + X : S⟦X⟧) ^ p = ψ (1 + X) := by simp [ψ]
  let e := (AdjoinRoot.algebraTensorAlgEquiv S⟦X⟧ g).symm.trans
    (@Algebra.TensorProduct.congr O⟦X⟧ S⟦X⟧ S⟦X⟧ (AdjoinRoot g) S⟦X⟧ O⟦X⟧
      _ _ ψ.toAlgebra _ ψ.toAlgebra _ _ _ _ _ ψ.toAlgebra _ _ _ (frobeniusAlgebra O p)
      AlgEquiv.refl (adjoinRootEquiv p O))
  have he_root :
      e (AdjoinRoot.root (g.map (algebraMap O⟦X⟧ S⟦X⟧))) =
        @TensorProduct.tmul O⟦X⟧ _ S⟦X⟧ O⟦X⟧ _ _ _ (frobeniusAlgebra O p).toModule
          (1 : S⟦X⟧) (1 + X : O⟦X⟧) := by
    rw [AlgEquiv.trans_apply, AdjoinRoot.algebraTensorAlgEquiv_symm_root]
    exact congrArg
      (@TensorProduct.tmul O⟦X⟧ _ S⟦X⟧ O⟦X⟧ _ _ _ (frobeniusAlgebra O p).toModule (1 : S⟦X⟧))
      adjoinRootEquiv_root
  let : Algebra O⟦X⟧ O⟦X⟧ := frobeniusAlgebra O p
  let : Module O⟦X⟧ O⟦X⟧ := (frobeniusAlgebra O p).toModule
  have : Module.Free O⟦X⟧ O⟦X⟧ := module_free_frobeniusAlgebra p
  have : Module.Finite O⟦X⟧ O⟦X⟧ := module_finite_frobeniusAlgebra p
  -- 2. Construct the full set of `S⟦X⟧`-algebra sections `s i` sending `root ↦ ζ ^ i * (1 + X)`.
  let s (i : Fin p) : AdjoinRoot (g.map (algebraMap O⟦X⟧ S⟦X⟧)) →ₐ[S⟦X⟧] S⟦X⟧ :=
    AdjoinRoot.liftAlgHom (g.map (algebraMap O⟦X⟧ S⟦X⟧)) (AlgHom.id S⟦X⟧ S⟦X⟧)
      (C (ζ ^ (i : ℕ)) * (1 + X)) <| by
      have hid : ((AlgHom.id S⟦X⟧ S⟦X⟧ : S⟦X⟧ →+* S⟦X⟧)).comp (algebraMap O⟦X⟧ S⟦X⟧) = ψ :=
        RingHom.ext fun _ ↦ rfl
      dsimp only [g]
      rw [Polynomial.eval₂_map, hid, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C, ← h1X, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul,
        hζ.pow_eq_one, one_pow, map_one, one_mul, sub_self]
  have hs_root (i : Fin p) :
      s i (AdjoinRoot.root (g.map (algebraMap O⟦X⟧ S⟦X⟧))) = C (ζ ^ (i : ℕ)) * (1 + X) :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfull : TauCeti.IsFullSetOfSections s := by
    rw [TauCeti.isFullSetOfSections_iff_eq_prod_X_sub_C hgψ]
    have hprod := X_pow_sub_C_eq_prod (hζ.map_of_injective C_injective)
      (Fact.out : p.Prime).pos h1X
    simp only [hs_root, Fin.prod_univ_eq_prod_range
      (fun i ↦ Polynomial.X - Polynomial.C (C (ζ ^ i) * (1 + X))) p]
    simpa only [g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      RingHom.algebraMap_toAlgebra, map_pow] using hprod
  -- 3. Lift `F` along its Frobenius coordinates to `b` and check `e b = 1 ⊗ₜ F` and `s i b`.
  let b : AdjoinRoot (g.map (algebraMap O⟦X⟧ S⟦X⟧)) :=
    ∑ j : Fin p, AdjoinRoot.of (g.map (algebraMap O⟦X⟧ S⟦X⟧)) (ψ (frobeniusCoord O p j F)) *
      AdjoinRoot.root (g.map (algebraMap O⟦X⟧ S⟦X⟧)) ^ (j : ℕ)
  have heb : e b = (1 : S⟦X⟧) ⊗ₜ[O⟦X⟧] F := by
    have he_of (x : S⟦X⟧) : e (AdjoinRoot.of _ x) = x ⊗ₜ[O⟦X⟧] (1 : O⟦X⟧) := by
      rw [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply]
    have he_alg (c : O⟦X⟧) (y : O⟦X⟧) :
        (ψ c ⊗ₜ[O⟦X⟧] (1 : O⟦X⟧)) * ((1 : S⟦X⟧) ⊗ₜ[O⟦X⟧] y) =
          (1 : S⟦X⟧) ⊗ₜ[O⟦X⟧] (frobeniusSubst O p c * y) := by
      calc (ψ c ⊗ₜ[O⟦X⟧] (1 : O⟦X⟧)) * ((1 : S⟦X⟧) ⊗ₜ[O⟦X⟧] y)
          = (c • (1 : S⟦X⟧)) ⊗ₜ[O⟦X⟧] y := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
                show ψ c = c • (1 : S⟦X⟧) from
                  (mul_one (ψ c)).symm.trans (Algebra.smul_def c 1).symm]
        _ = c • ((1 : S⟦X⟧) ⊗ₜ[O⟦X⟧] y) :=
              ((TensorProduct.mk O⟦X⟧ S⟦X⟧ O⟦X⟧).flip y).map_smul c 1
        _ = (1 : S⟦X⟧) ⊗ₜ[O⟦X⟧] (frobeniusSubst O p c * y) := by
              rw [← @algebraMap_frobeniusAlgebra_apply O _ p c,
                ← @Algebra.smul_def O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p) c y]
              exact ((TensorProduct.mk O⟦X⟧ S⟦X⟧ O⟦X⟧ (1 : S⟦X⟧)).map_smul c y).symm
    simp only [b, map_sum, map_mul, map_pow, he_of, he_root, Algebra.TensorProduct.tmul_pow,
      one_pow]
    simp_rw [he_alg, mul_comm (frobeniusSubst O p _), ← TensorProduct.tmul_sum,
      sum_one_add_X_pow_mul_frobeniusSubst_frobeniusCoord]
  have hsb (i : Fin p) :
      s i b = eval₂ C (C (ζ ^ (i : ℕ)) * (1 + X) - 1) (PowerSeries.map ρ F) := by
    rw [← eval₂CPowMulOneAddXSubOneHom_apply hζ_nil (i : ℕ)]
    conv_rhs =>
      rw [← sum_one_add_X_pow_mul_frobeniusSubst_frobeniusCoord p F, map_sum, map_sum]
    conv_lhs =>
      simp only [b, map_sum, map_mul, map_pow, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes,
        AlgHom.id_apply, hs_root]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval₂Hom_map_frobeniusSubst_mul_pow hζ.pow_eq_one hζ_nil, Algebra.algebraMap_self_apply,
      hψ, map_pow]
  -- 4. Deduce the trace and norm identities from `hfull` by base change along `e` and `ψ`.
  constructor
  · have htr := hfull.trace_eq_sum b
    simp_rw [hsb] at htr
    rw [← htr, ← Algebra.trace_eq_of_algEquiv e, heb, TauCeti.Algebra.trace_baseChange_tmul,
      trace_def, RingHom.algebraMap_toAlgebra, hψ]
  · have hnm := hfull.norm_eq_prod b
    simp_rw [hsb] at hnm
    rw [← hnm, ← Algebra.norm_eq_of_algEquiv e, heb, TauCeti.Algebra.norm_baseChange_tmul,
      norm_def, RingHom.algebraMap_toAlgebra, hψ]

/-- **Root-of-unity sum equals Frobenius of Coleman's trace** (Sharifi, Lemma 5.4.14; RJW,
Lemma 10.8): for prime `p`, `(p)`-adically complete `O`, a homomorphism `ρ : O →+* S` into a
complete Hausdorff linearly topologized domain `S`, and primitive `p`-th root `ζ ∈ S` with
`ζ - 1` topologically nilpotent,
`∑ i : Fin p, (map ρ F)(ζ ^ i * (1 + X) - 1) = map ρ (Φ(τ(F)))`. -/
theorem sum_eval₂_map_eq_map_frobeniusSubst_trace
    {O : Type*} [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    {S : Type*} [CommRing S] [IsDomain S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ : IsPrimitiveRoot ζ p) (hζ_nil : IsTopologicallyNilpotent (ζ - 1))
    (ρ : O →+* S) (F : O⟦X⟧) :
    ∑ i : Fin p, eval₂ C (C (ζ ^ (i : ℕ)) * (1 + X) - 1) (PowerSeries.map ρ F) =
      PowerSeries.map ρ (frobeniusSubst O p (trace p O F)) :=
  (trace_and_norm_eval₂_map hζ hζ_nil ρ F).1

/-- **Root-of-unity product equals Frobenius of Coleman's norm** (Sharifi, Lemma 5.4.14; RJW,
Lemmas 10.8–10.11): for prime `p`, `(p)`-adically complete `O`, a homomorphism `ρ : O →+* S` into a
complete Hausdorff linearly topologized domain `S`, and primitive `p`-th root `ζ ∈ S` with
`ζ - 1` topologically nilpotent,
`∏ i : Fin p, (map ρ F)(ζ ^ i * (1 + X) - 1) = map ρ (Φ(N(F)))`. -/
theorem prod_eval₂_map_eq_map_frobeniusSubst_norm
    {O : Type*} [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    {S : Type*} [CommRing S] [IsDomain S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ : IsPrimitiveRoot ζ p) (hζ_nil : IsTopologicallyNilpotent (ζ - 1))
    (ρ : O →+* S) (F : O⟦X⟧) :
    ∏ i : Fin p, eval₂ C (C (ζ ^ (i : ℕ)) * (1 + X) - 1) (PowerSeries.map ρ F) =
      PowerSeries.map ρ (frobeniusSubst O p (norm p O F)) :=
  (trace_and_norm_eval₂_map hζ hζ_nil ρ F).2

/-- **Uniqueness of Coleman's norm via root-of-unity products** (Sharifi, Lemma 5.4.14; RJW,
Lemmas 10.8–10.11): for prime `p`, `(p)`-adically complete `O`, an injective homomorphism
`ρ : O →+* S` into a complete Hausdorff linearly topologized domain `S`, and primitive `p`-th root
`ζ ∈ S` with `ζ - 1` topologically nilpotent,
`map ρ (Φ(G)) = ∏ i, (map ρ F)(ζ ^ i * (1 + X) - 1)` iff `G = N(F)`. -/
theorem map_frobeniusSubst_eq_prod_eval₂_map_iff
    {O : Type*} [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    {S : Type*} [CommRing S] [IsDomain S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ : IsPrimitiveRoot ζ p) (hζ_nil : IsTopologicallyNilpotent (ζ - 1))
    {ρ : O →+* S} (hρ : Function.Injective ρ) (F G : O⟦X⟧) :
    PowerSeries.map ρ (frobeniusSubst O p G) =
        ∏ i : Fin p, eval₂ C (C (ζ ^ (i : ℕ)) * (1 + X) - 1) (PowerSeries.map ρ F) ↔
      G = norm p O F := by
  rw [hζ.prod_eval₂_map_eq_map_frobeniusSubst_norm hζ_nil ρ F,
    (PowerSeries.map_injective ρ hρ).eq_iff, (frobeniusSubst_injective (R := O) p).eq_iff]

end IsPrimitiveRoot
