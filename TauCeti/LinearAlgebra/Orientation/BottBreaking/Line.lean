/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.BottBreaking.Basic
public import TauCeti.LinearAlgebra.Orientation.FiberProduct.Line

/-!
# Coefficient transports at broken Morse–Bott trajectories

The negative normal bundles `ν⁻_C` of the critical submanifolds of a Morse–Bott function need not
be orientable, so the Morse–Bott complex has coefficients in their orientation lines
`o(ν⁻_C)` (`TauCeti.orientationLine`) rather than in chosen orientations. This file restates the
orientation identities of `TauCeti.LinearAlgebra.Orientation.BottBreaking.Basic` at a trajectory
broken at a critical submanifold `E` as identities of coefficient transports between orientation
lines, built from the transports of short exact sequences
(`TauCeti.orientationLineShortExact`, `TauCeti.orientationLineShortExactLeft`) and of transverse
fibre products (`TauCeti.orientationLineFiberProduct`).

The setting is that of `TauCeti.LinearAlgebra.Orientation.BottBreaking.Basic`. At a point of a
trajectory from `C` to `E`, the comparison map `A : P → K × N × T` reads the tangent space `P` of
the unstable manifold of `C` against the flow line `K`, the negative normal fibre `N = ν⁻_E` and
the tangent space `T = TE`; its `K × N`-component has kernel `M₁ = T𝓜(C, E)`, and the
`T`-component restricts to the endpoint map `τ : M₁ → T`, with kernel `ker A`. At a point of a
trajectory from `E` to `D` the comparison map `B = (B₁, B₂) : N × T → K × Q`, `Q = ν⁻_D`, has
kernel `M₂ = T𝓜(E, D)`. The flow line `K` carries the generator `TauCeti.orientationLineSelf`
of its orientation line.

At a point, the coefficient form of the trajectory identification
`det T W^u(C) ≃ det T𝓜(C, E) ⊗ ℝ_flow ⊗ det ν⁻_E` is the transport
`o(P) × o(K × N) → o(M₁)` of `0 → M₁ → P → K × N → 0`, with `o(P)` itself the transport
`o(ν⁻_C) × o(TC) → o(P)` of the fibre-first convention `[T W^u(C)] = [ν⁻_C][TC]`. With these
transports:

* **The fibre of the endpoint map.** Transporting `(κ, τ)` from `o(ker A) × o(T)` to `o(M₁)`
  and then, with the coefficient of `L × N`, to `o(P)` is `(-1) ^ (dim T · (dim L + dim N))`
  times the transport of `κ` with the coefficient of `L × N × T`
  (`TauCeti.orientationLineShortExact_orientationLineShortExact_endpointOfProdMapFst`).
* **The limiting tangent space.** The coefficient of `ker G`, `G = (id × B₂) ∘ A`, the limit of
  the tangent spaces of `𝓜(C, D)` at the broken trajectory, is `(-1) ^ (dim M₂ + 1 +
  dim T · (1 + dim N))` times the coefficient built from the fibre `ker A` of the endpoint map
  and from `M₂`
  (`TauCeti.smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact`).
* **The broken face.** Transported to the hyperplane `H` of `ker G` spanned by the broken stratum
  along an outward vector, the coefficient of `ker G` is `(-1) ^ (m_CE + e λ_E)` times the
  fibre product coefficient of `𝓜(C, E) ×_E 𝓜(E, D)`, with `m_CE = dim M₁`, `e = dim T` and
  `λ_E = dim N`
  (`TauCeti.smul_orientationLineCongrOfMap_transverse_eq_orientationLineFiberProduct`). This is
  the coefficient form of the outward-first sign of the broken face.

The coefficients of `N` and `T` enter the broken side twice, once in each trajectory space, and
the glued side not at all. So the last two identities hold up to the pairings
`(n, n') ↦ n oN * n' oN` and `(τ, τ') ↦ τ oT * τ' oT` of these orientation lines with themselves,
which do not depend on the orientations `oN` and `oT`. Each identity is read off from the
corresponding orientation identity by evaluating at one orientation.

## Main results

* `TauCeti.orientationLineShortExact_orientationLineShortExact_endpointOfProdMapFst`:
  the coefficient of the fibre of the endpoint map.
* `TauCeti.smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact`: the
  coefficient of the limiting tangent space at a broken trajectory.
* `TauCeti.smul_orientationLineCongrOfMap_transverse_eq_orientationLineFiberProduct`: the sign of
  the broken face for coefficients.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (the orientation local systems of the negative
  bundles of a Morse–Bott function, and the fibre products of its trajectory spaces).
-/

public section

open Module LinearMap

namespace TauCeti

section Endpoint

variable {R : Type*} [CommRing R] {K P L N T : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup P] [Module K P] [AddCommGroup L] [Module K L]
  [AddCommGroup N] [Module K N] [AddCommGroup T] [Module K T] [FiniteDimensional K P]
  [FiniteDimensional K L] [FiniteDimensional K N] [FiniteDimensional K T]
  {A : P →ₗ[K] L × N × T} {k l ν e : ℕ}

/-- **The coefficient of the fibre of the endpoint map.** Let `A : P → L × N × T` be onto, with
`M = ker ((id × fst) ∘ A)` and endpoint map `τ : M → T`, whose kernel is `ker A`. Transporting
`(κ, τ)` along `0 → ker A → M → T → 0` and then, with the product coefficient of `ℓ` and `n`, along
`0 → M → P → L × N → 0` gives `(-1) ^ (dim T · (dim L + dim N))` times the transport of `κ` with the
product coefficient of `ℓ`, `n` and `τ` along `0 → ker A → P → L × N × T → 0`, reindexed. This is
the coefficient form of
`Orientation.shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst`. -/
theorem orientationLineShortExact_orientationLineShortExact_endpointOfProdMapFst
    (hA : Function.Surjective A)
    (hk : finrank K (ker A) = k) (hl : finrank K L = l) (hν : finrank K N = ν)
    (he : finrank K T = e) (κ : orientationLine R K (ker A) (Fin k))
    (ℓ : orientationLine R K L (Fin l)) (n : orientationLine R K N (Fin ν))
    (τ : orientationLine R K T (Fin e)) :
    orientationLineShortExact R (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_prodMap_fst_comp A hA) (finrank_ker_prodMap_fst_comp_eq A hA hk he)
        (by rw [finrank_prod, hl, hν])
        (orientationLineShortExact R (Submodule.inclusion_injective _)
          (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
          κ τ)
        (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := L) (M₂ := N))
          Function.Exact.inl_snd LinearMap.snd_surjective hl hν ℓ n) =
      (-1 : R) ^ (e * (l + ν)) •
        orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
          (Orientation.reindex_neg _)
          ((Fintype.card_fin _).trans (by
            rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
              finrank_prod, hk, hl, hν, he]; omega))
          ((Fintype.card_fin _).trans (by
            rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
              finrank_prod, hk, hl, hν, he]; omega))
          (orientationLineShortExact R (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA
            hk (by rw [finrank_prod, finrank_prod, hl, hν, he]) κ
            (orientationLineShortExact R
              (LinearMap.inl_injective (R := K) (M := L) (M₂ := N × T))
              Function.Exact.inl_snd LinearMap.snd_surjective hl
              (by rw [finrank_prod, hν, he]) ℓ
              (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := N) (M₂ := T))
                Function.Exact.inl_snd LinearMap.snd_surjective hν he n τ))) := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin k).trans hk.symm)
  obtain ⟨oL⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin l).trans hl.symm)
  obtain ⟨oN⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin ν).trans hν.symm)
  obtain ⟨oT⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin e).trans he.symm)
  refine orientationLine_ext ((Fintype.card_fin _).trans (by
      rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
        finrank_prod, hk, hl, hν, he]; omega))
    (Orientation.shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
      (surjective_prodMap_fst_comp A hA)
      (Orientation.shortExact (Submodule.inclusion_injective _)
        (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) o oT hk he)
      (Orientation.prod oL oN hl hν) (finrank_ker_prodMap_fst_comp_eq A hA hk he)
      (by rw [finrank_prod, hl, hν])) ?_
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  rw [orientationLineShortExact_apply_shortExact, orientationLineShortExact_apply_shortExact,
    orientationLineShortExact_inl_snd_apply_prod,
    Orientation.shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst hA o oL oN oT hk hl hν
      he, orientationLine_apply_neg_one_pow_smul, orientationLineCongrOfMap_apply_map,
    orientationLineShortExact_apply_shortExact, orientationLineShortExact_inl_snd_apply_prod,
    orientationLineShortExact_inl_snd_apply_prod, ← mul_assoc ((-1 : R) ^ _), ← pow_add,
    ← two_mul, pow_mul]
  simp only [even_two, Even.neg_pow, one_pow, one_mul]
  ring

end Endpoint

section Broken

variable {R : Type*} [CommRing R] {K P N T Q : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup P] [Module K P] [AddCommGroup N] [Module K N]
  [AddCommGroup T] [Module K T] [AddCommGroup Q] [Module K Q] [FiniteDimensional K P]
  [FiniteDimensional K N] [FiniteDimensional K T] [FiniteDimensional K Q]
  {A : P →ₗ[K] K × N × T} {B₁ : N × T →ₗ[K] K} {B₂ : N × T →ₗ[K] Q} {k m₂ ν e c : ℕ}

/-- **The coefficient of the limiting tangent space at a broken trajectory.** Let
`A : P → K × N × T` and `B = (B₁, B₂) : N × T → K × Q` be onto. The coefficient of `ker G`,
`G = (id × B₂) ∘ A`, transported from `g ∈ o(P)` and `q ∈ o(Q)` along
`0 → ker G → P → K × Q → 0`, is, up to the pairings of the coefficients `n, n'` of `N` and
`τ, τ'` of `T`, `(-1) ^ (dim M₂ + 1 + dim T · (1 + dim N))` times the coefficient built along
`0 → ker A → ker G → ker B₂ → 0` from:

* the coefficient of the fibre `ker A` of the endpoint map, transported from `g` and `n` to
  `o(M₁)` and then with `τ` to `o(ker A)`;
* the coefficient of `ker B₂ ≃ ker (id × B₂)` built along `0 → M₂ → ker B₂ → K → 0` from the
  coefficient of `M₂ = ker B`, transported from `n'`, `τ'` and `q`.

The flow line `K` carries the generator `TauCeti.orientationLineSelf`. This is the coefficient form
of `Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst`. -/
theorem smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact
    (hA : Function.Surjective A) (hB : Function.Surjective (B₁.prod B₂))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hν : finrank K N = ν) (he : finrank K T = e) (hc : finrank K Q = c)
    (hR : ν + e = m₂ + (1 + c))
    (g : orientationLine R K P (Fin (k + (1 + (m₂ + (1 + c))))))
    (n n' : orientationLine R K N (Fin ν)) (τ τ' : orientationLine R K T (Fin e))
    (q : orientationLine R K Q (Fin c)) (oN : Orientation K N (Fin ν))
    (oT : Orientation K T (Fin e)) :
    (((n : Orientation K N (Fin ν) → R) oN * (n' : Orientation K N (Fin ν) → R) oN) *
      ((τ : Orientation K T (Fin e) → R) oT * (τ' : Orientation K T (Fin e) → R) oT)) •
      orientationLineShortExactLeft R (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (by
          rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap K B₂).finrank_eq,
            finrank_ker_eq_of_surjective_prod hB, hk, hm₂, finrank_self])
        (by rw [finrank_prod, finrank_self, hc])
        (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
          (Orientation.reindex_neg _) ((Fintype.card_fin _).trans (by
            rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
              finrank_prod, finrank_self, hk, hν, he]; omega)) ((Fintype.card_fin _).trans (by
            rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
              finrank_prod, finrank_self, hk, hν, he]; omega)) g)
        (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
          Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
          (orientationLineSelf R K) q) =
      (-1 : R) ^ (m₂ + 1 + e * (1 + ν)) •
        orientationLineShortExact R
          (Submodule.inclusion_injective (ker_le_ker_comp A (id.prodMap B₂)))
          (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA) hk
          ((kerEquivKerIdProdMap K B₂).finrank_eq.symm.trans (by
            rw [finrank_ker_eq_of_surjective_prod hB, hm₂, finrank_self]))
          (orientationLineShortExactLeft R (Submodule.inclusion_injective _)
            (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
            (orientationLineShortExactLeft R (Submodule.injective_subtype _)
              (exact_subtype_ker_map _) (surjective_prodMap_fst_comp A hA)
              (finrank_ker_prodMap_fst_comp_eq A hA hk he)
              (by rw [finrank_prod, finrank_self, hν])
              (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
                (Orientation.reindex_neg _) ((Fintype.card_fin _).trans (by
            rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
              finrank_prod, finrank_self, hk, hν, he]; omega)) ((Fintype.card_fin _).trans (by
            rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
              finrank_prod, finrank_self, hk, hν, he]; omega)) g)
              (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := N))
                Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hν
                (orientationLineSelf R K) n))
            τ)
          ((kerEquivKerIdProdMap K B₂).orientationLineCongr R
            (orientationLineShortExact R
              (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
              (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB) hm₂
              (finrank_self K)
              (orientationLineShortExactLeft R (Submodule.injective_subtype _)
                (exact_subtype_ker_map _) hB hm₂ (by rw [finrank_prod, finrank_self, hc])
                (orientationLineCongrOfMap R (Orientation.reindex K (N × T) (finCongr hR))
                  (Orientation.reindex_neg _)
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he]))
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he, hR]))
                  (orientationLineShortExact R
                    (LinearMap.inl_injective (R := K) (M := N) (M₂ := T))
                    Function.Exact.inl_snd LinearMap.snd_surjective hν he n' τ'))
                (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
                  Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
                  (orientationLineSelf R K) q))
              (orientationLineSelf R K))) := by
  have hP : finrank K P = k + (1 + (m₂ + (1 + c))) := by
    rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
      finrank_prod, finrank_self, hk, hν, he]; omega
  obtain ⟨op⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin _).trans hP.symm)
  obtain ⟨oq⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  refine orientationLine_ext ((Fintype.card_fin _).trans (by
      rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap K B₂).finrank_eq,
        finrank_ker_eq_of_surjective_prod hB, hk, hm₂, finrank_self]))
    (Orientation.shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
      (surjective_comp (surjective_prodMap Function.surjective_id
        (surjective_of_surjective_prod_right hB)) hA)
      (by
        rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap K B₂).finrank_eq,
          finrank_ker_eq_of_surjective_prod hB, hk, hm₂, finrank_self])
      (by rw [finrank_prod, finrank_self, hc])
      (Orientation.reindex K P (finCongr (by omega)) op)
      ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)) ?_
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  rw [orientationLineShortExactLeft_apply_shortExactLeft, orientationLineCongrOfMap_apply_map,
    orientationLineShortExact_inl_snd_apply_prod,
    Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst hA hB
      op oN oT oq hk hm₂ hν he hc hR, orientationLine_apply_neg_one_pow_smul,
    orientationLineShortExact_apply_shortExact, orientationLineShortExactLeft_apply_shortExactLeft,
    orientationLineShortExactLeft_apply_shortExactLeft, orientationLineCongrOfMap_apply_map,
    orientationLineShortExact_inl_snd_apply_prod, LinearEquiv.orientationLineCongr_apply_map,
    orientationLineShortExact_apply_shortExact, orientationLineShortExactLeft_apply_shortExactLeft,
    orientationLineCongrOfMap_apply_map, orientationLineShortExact_inl_snd_apply_prod,
    orientationLineShortExact_inl_snd_apply_prod, orientationLineSelf_apply_singleton,
    ← mul_assoc ((-1 : R) ^ _), ← pow_add, ← two_mul, pow_mul]
  simp only [even_two, Even.neg_pow, one_pow, one_mul]
  ring

/-- **The sign of the broken face, for coefficients.** In the setting of
`TauCeti.smul_orientationLineShortExactLeft_ker_prodMap_comp_eq_orientationLineShortExact`, let
`φ : M₁ ×_T M₂ ≃ H` identify the fibre product of the endpoint map `M₁ → T` and the source map
`M₂ → T` with the hyperplane `H = ker ((id × B) ∘ A)` of `ker G`, compatibly with the two
extensions of `M₂` by `ker A`, and let `v ∈ ker G` satisfy `B₁ (A v)_{N × T} < 0`. Transport the
coefficient of `ker G`, built from `g ∈ o(P)` and `q ∈ o(Q)`, to `H` along the orientation induced
by `v`, outward first. Up to the pairings of the coefficients `n, n'` of `N` and `τ, τ'` of `T`,
this is `(-1) ^ (m_CE + e λ_E)` times the image under `φ` of the fibre product coefficient of the
coefficient of `M₁` (from `g` and `n`), of `τ`, and of the coefficient of `M₂` (from `n'`, `τ'` and
`q`), where `m_CE = dim M₁ = dim ker A + dim T`, `e = dim T` and `λ_E = dim N`.

This is the coefficient form of
`Orientation.transverse_shortExactLeft_ker_prodMap_comp_eq_map_fiberProduct`. For a broken
Morse–Bott trajectory through `E`, with the flow line oriented by the flow, it is the
outward-first summand `m_CE + e λ_E` of the sign of the face `𝓜(C, E) ×_E 𝓜(E, D)` of the
compactified trajectory space on coefficients in the orientation lines of the negative bundles,
conditionally on the comparisons described there. -/
theorem smul_orientationLineCongrOfMap_transverse_eq_orientationLineFiberProduct
    (hA : Function.Surjective A) (hB : Function.Surjective (B₁.prod B₂))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hν : finrank K N = ν) (he : finrank K T = e) (hc : finrank K Q = c)
    (hR : ν + e = m₂ + (1 + c))
    (φ : ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))) ≃ₗ[K]
      ker ((LinearMap.id : K →ₗ[K] K).prodMap (B₁.prod B₂) ∘ₗ A))
    (hφ₁ : ∀ x : ker A, (φ (fiberProductInlOfComp (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
      (exact_inclusion_endpointOfProdMapFst A).linearMap_comp_eq_zero x) : P) = x)
    (hφ₂ : ∀ z, (A (φ z)).2 = (z.val.2 : N × T))
    {v : ker ((LinearMap.id : K →ₗ[K] K).prodMap B₂ ∘ₗ A)} (hv : B₁ (A v).2 < 0)
    (g : orientationLine R K P (Fin (k + (1 + (m₂ + (1 + c))))))
    (n n' : orientationLine R K N (Fin ν)) (τ τ' : orientationLine R K T (Fin e))
    (q : orientationLine R K Q (Fin c)) (oN : Orientation K N (Fin ν))
    (oT : Orientation K T (Fin e)) :
    (((n : Orientation K N (Fin ν) → R) oN * (n' : Orientation K N (Fin ν) → R) oN) *
      ((τ : Orientation K T (Fin e) → R) oT * (τ' : Orientation K T (Fin e) → R) oT)) •
      orientationLineCongrOfMap R
        (·.transverse (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
          (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
            ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂)
          (notMem_range_inclusion_ker_id_prodMap_comp A hv.ne))
        (Orientation.transverse_neg · _ _ _)
        ((Fintype.card_fin _).trans (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk
          hm₂).symm)
        ((Fintype.card_fin _).trans (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
            ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂).symm)
        (orientationLineShortExactLeft R (Submodule.injective_subtype _) (exact_subtype_ker_map _)
          (surjective_comp (surjective_prodMap Function.surjective_id
            (surjective_of_surjective_prod_right hB)) hA)
          (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
          (by rw [finrank_prod, finrank_self, hc])
          (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
            (Orientation.reindex_neg _) ((Fintype.card_fin _).trans (by
              rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
                finrank_prod, finrank_self, hk, hν, he]; omega)) ((Fintype.card_fin _).trans (by
              rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
                finrank_prod, finrank_self, hk, hν, he]; omega)) g)
          (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
            Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
            (orientationLineSelf R K) q)) =
      (-1 : R) ^ (k + e + e * ν) •
        (LinearEquiv.ofInjective _ (Submodule.inclusion_injective (ker_id_prodMap_comp_mono A
            ((ker_prod B₁ B₂).trans_le inf_le_right)))).orientationLineCongr
          (N := range (Submodule.inclusion (ker_id_prodMap_comp_mono A
            ((ker_prod B₁ B₂).trans_le inf_le_right)))) R
          (LinearEquiv.orientationLineCongr
            (M := ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))))
            (ι := Fin (k + m₂)) φ R
            (orientationLineFiberProduct R (surjective_coprod_of_surjective_left
                (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))
                (surjective_endpointOfProdMapFst A hA))
              (finrank_ker_prodMap_fst_comp_eq A hA hk he) hm₂ he (add_right_comm k m₂ e)
              (orientationLineShortExactLeft R (Submodule.injective_subtype _)
                (exact_subtype_ker_map _) (surjective_prodMap_fst_comp A hA)
                (finrank_ker_prodMap_fst_comp_eq A hA hk he)
                (by rw [finrank_prod, finrank_self, hν])
                (orientationLineCongrOfMap R (Orientation.reindex K P (finCongr (by omega)))
                  (Orientation.reindex_neg _) ((Fintype.card_fin _).trans (by
              rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
                finrank_prod, finrank_self, hk, hν, he]; omega)) ((Fintype.card_fin _).trans (by
              rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
                finrank_prod, finrank_self, hk, hν, he]; omega)) g)
                (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := N))
                  Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hν
                  (orientationLineSelf R K) n))
              τ
              (orientationLineShortExactLeft R (Submodule.injective_subtype _)
                (exact_subtype_ker_map _) hB hm₂ (by rw [finrank_prod, finrank_self, hc])
                (orientationLineCongrOfMap R (Orientation.reindex K (N × T) (finCongr hR))
                  (Orientation.reindex_neg _)
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he]))
                  ((Fintype.card_fin _).trans (by rw [finrank_prod, hν, he, hR]))
                  (orientationLineShortExact R
                    (LinearMap.inl_injective (R := K) (M := N) (M₂ := T))
                    Function.Exact.inl_snd LinearMap.snd_surjective hν he n' τ'))
                (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := K) (M₂ := Q))
                  Function.Exact.inl_snd LinearMap.snd_surjective (finrank_self K) hc
                  (orientationLineSelf R K) q)))) := by
  have hP : finrank K P = k + (1 + (m₂ + (1 + c))) := by
    rw [← A.finrank_range_add_finrank_ker, range_eq_top.2 hA, finrank_top, finrank_prod,
      finrank_prod, finrank_self, hk, hν, he]; omega
  obtain ⟨op⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin _).trans hP.symm)
  obtain ⟨oq⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  refine orientationLine_ext ((Fintype.card_fin _).trans
    (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
      ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂).symm)
    ((Orientation.shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (by rw [finrank_prod, finrank_self, hc])
        (Orientation.reindex K P (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)).transverse
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
          ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂)
        (notMem_range_inclusion_ker_id_prodMap_comp A hv.ne)) ?_
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  rw [orientationLineCongrOfMap_apply_map, orientationLineShortExactLeft_apply_shortExactLeft,
    orientationLineCongrOfMap_apply_map, orientationLineShortExact_inl_snd_apply_prod,
    Orientation.transverse_shortExactLeft_ker_prodMap_comp_eq_map_fiberProduct hA hB op oN oT oq
      hk hm₂ hν he hc hR φ hφ₁ hφ₂ hv, orientationLine_apply_neg_one_pow_smul,
    LinearEquiv.orientationLineCongr_apply_map, LinearEquiv.orientationLineCongr_apply_map,
    orientationLineFiberProduct_apply_fiberProduct,
    orientationLineShortExactLeft_apply_shortExactLeft,
    orientationLineShortExactLeft_apply_shortExactLeft, orientationLineCongrOfMap_apply_map,
    orientationLineCongrOfMap_apply_map, orientationLineShortExact_inl_snd_apply_prod,
    orientationLineShortExact_inl_snd_apply_prod, orientationLineShortExact_inl_snd_apply_prod,
    orientationLineSelf_apply_singleton, ← mul_assoc ((-1 : R) ^ _), ← pow_add, ← two_mul, pow_mul]
  simp only [even_two, Even.neg_pow, one_pow, one_mul]
  ring

end Broken

end TauCeti
