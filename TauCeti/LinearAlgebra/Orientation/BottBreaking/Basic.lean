/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Breaking
public import TauCeti.LinearAlgebra.Orientation.FiberProduct.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# Orientations at broken Morse–Bott trajectories

This file proves the linear algebra of the orientation of the spaces of Morse–Bott trajectories
near a trajectory broken at a critical submanifold, the Bott analogue of
`TauCeti.LinearAlgebra.Orientation.Breaking` for isolated critical points.

Let `C`, `E`, `D` be critical submanifolds of a Morse–Bott function, with negative normal fibres
`ν⁻_C`, `N = ν⁻_E`, `Q = ν⁻_D` and tangent spaces `TC`, `T = TE`. At a point of a trajectory `u`
from `C` to `E`, the comparison map `A : P → K × N × T` reads, on the tangent space `P` of the
unstable manifold of `C`, the flow line `K`, the normal coordinates `N` of the stable manifold of
`E` and the derivative of the endpoint in `E`. Its `K × N`-component `(id × fst) ∘ A` has the
tangent space `M₁` of `𝓜(C, E)` as kernel, oriented by `[P] = [M₁][K][N]` (subspace first), and
its `T`-component restricts to the differential `τ : M₁ → T` of the endpoint map
(`LinearMap.endpointOfProdMapFst`), whose kernel is `ker A`. At a point of a trajectory `v` from
`E` to `D` the comparison map `B = (B₁, B₂) : N × T → K × Q` on the tangent space `[N][T]` of the
unstable manifold of `E` has the tangent space `M₂` of `𝓜(E, D)` as kernel, oriented by
`[N][T] = [M₂][K][Q]`, with source map the projection `M₂ → T`.

* **The fibre of the endpoint map.** Orient `ker A` as the fibre of `τ`, by `[M₁] = [ker A][T]`.
  Then `[P] = [ker A][T][K][N]`, which is `(-1) ^ (dim T · (1 + dim N))` times
  `[ker A][K][N][T]`
  (`Orientation.shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst`, for any first factor
  `L` in place of `K`).
* **The broken stratum.** When `A` is onto, so is `τ`, and the fibre product `M₁ ×_T M₂` of `τ`
  and the source map, oriented by the convention of `Orientation.fiberProduct`, is the
  subspace-first orientation `[ker A][M₂]` of `0 → ker A → M₁ ×_T M₂ → M₂ → 0`
  (`Orientation.fiberProduct_endpointOfProdMapFst_snd_eq_shortExact`). This is an instance of the
  general fact that over a surjection `α` with kernel `U`, the fibre product of `α` and any
  `β : Y → T` is oriented as `[U][Y]` (`Orientation.fiberProduct_shortExact_eq_shortExact`).
* **The limiting tangent space.** Trajectories from `C` to `D` near the broken trajectory `(u, v)`
  have comparison maps tending to `G = (id × B₂) ∘ A : P → K × Q`, as in the isolated case
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`), and `ker G` is
  oriented by `[P] = [ker G][K][Q]`. It contains `ker A` with quotient `ker B₂`, which contains
  `M₂` with quotient the line of `w₀`, `B w₀ = (1, 0)`. By the isolated computation
  `Orientation.shortExactLeft_ker_prodMap_comp_ker_prod` and the fibre of the endpoint map,

  `[ker G] = (-1) ^ (dim M₂ + 1 + dim T · (1 + dim N)) [ker A][M₂][w₀]`

  (`Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst`).

**The sign of the broken face.** The vectors `g ∈ ker G` with `A g = (0, w)` and `w ∈ M₂` form the
hyperplane `H = ker ((id × B) ∘ A)` of `ker G` (`LinearMap.ker_id_prodMap_comp_mono`,
`LinearMap.finrank_range_inclusion_ker_id_prodMap_comp_eq`) that the broken stratum
`𝓜(C, E) ×_E 𝓜(E, D)` spans. Like `M₁ ×_T M₂`, it is an extension `0 → ker A → H → M₂ → 0`, and
any lift `σ : N → P` of `n ↦ (0, n, 0)` along `A` identifies the two compatibly with these
extensions, by `(m, w) ↦ m + σ w_N` (`LinearMap.fiberProductEquivKerIdProdMapComp`).
Such an identification carries the fibre product orientation, which is the extension orientation
`[ker A][M₂]` by the second item, to the extension orientation `[ker A][M₂]` of `H`. With
`m_CE = dim M₁ = dim ker A + dim T`, `e = dim T` and `λ_E = dim N`, moving the line of `w₀` in
front of `[ker A][M₂]` costs `(-1) ^ (dim ker A + dim M₂)`, so

`[ker G] = (-1) ^ (m_CE + 1 + e λ_E) [w₀][ker A][M₂]`.

A vector `v ∈ ker G` with `B₁ (A v)_{N × T} < 0` is a positive multiple of `-w₀` modulo `H`, so the
orientation of `H` induced by `[ker G]` and `v`, outward first, is `(-1) ^ (m_CE + e λ_E)` times
the image of the fibre product orientation of `M₁ ×_T M₂`
(`Orientation.transverse_shortExactLeft_ker_prodMap_comp_eq_map_fiberProduct`).

Every identity above holds for either orientation of the flow line `K`: reversing it reverses
`M₁`, `M₂`, `ker A`, `ker G` and `w₀` together. The outward direction does depend on it. For
isolated critical points, `TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Direction` reads the
line through the coordinate `df`, which is positive on the negative flow, and shows that the
gluing direction, the lift of the vector `w` with `B w = (1, 0)`, points outward; so in the
coordinate `df` the outward direction is `+w₀`, and the outward-first face carries the sign
`(-1) ^ (m_CE + 1 + e λ_E)`. When instead `K` is oriented by the flow, through the coordinate
`-df`, the vector `w₀` is `-w`, the outward direction is `-w₀`, and the outward-first face carries
the sign `(-1) ^ (m_CE + e λ_E)`. In this convention it is the outward-first summand
`m_CE + e λ_E` of `TauCeti.bottBrokenFaceExponent` in the Morse–Bott complex, whose remaining
terms come from exchanging the two trajectory factors. This comparison is conditional: the
comparison of the outward direction with the lift of `w` for Morse–Bott trajectories, and the
collar charts of the compactified trajectory spaces, which identify the hyperplane with the
tangent space of the broken stratum, are not formalized here.

The theorems assume that `A` is onto, that is, that the endpoint map of `𝓜(C, E)` is a submersion
at `u`; without it the kernel of `G` need not have the dimension of `𝓜(C, D)`.

## Main definitions

* `LinearMap.endpointOfProdMapFst`: the `T`-component of `A : P → L × N × T` on the kernel of its
  `L × N`-component.
* `LinearMap.fiberProductEquivKerIdProdMapComp`: the identification of the fibre product
  `M₁ ×_T ker B` with the kernel of `(id × B) ∘ A`, given a lift of `n ↦ (0, n, 0)` along `A`.

## Main results

* `LinearMap.exact_inclusion_endpointOfProdMapFst`, `LinearMap.surjective_endpointOfProdMapFst`:
  `0 → ker A → M → T → 0` is short exact, with `M` the kernel of the `L × N`-component, so
  `dim M = dim (ker A) + dim T` (`LinearMap.finrank_ker_prodMap_fst_comp`).
* `Orientation.shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst`: the orientation of the
  fibre of the endpoint map.
* `Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst`: the
  orientation of the limiting tangent space at a broken Morse–Bott trajectory.
* `Orientation.fiberProduct_endpointOfProdMapFst_snd_eq_shortExact`: the orientation of the broken
  stratum.
* `Orientation.transverse_shortExactLeft_ker_prodMap_comp_eq_shortExact`: the outward-first
  orientation of the hyperplane of the limiting tangent space spanned by the broken stratum.
* `Orientation.transverse_shortExactLeft_ker_prodMap_comp_eq_map_fiberProduct`: the sign
  `(-1) ^ (m_CE + e λ_E)` of the broken face.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (the Morse–Bott complex, its fibre products over
  critical submanifolds and the signs of its broken faces).
-/

public section

noncomputable section

open Module LinearMap

namespace LinearMap

/-! ### The endpoint map of a comparison map -/

section Endpoint

variable {K P L N T : Type*} [Ring K] [AddCommGroup P] [Module K P] [AddCommGroup L]
  [Module K L] [AddCommGroup N] [Module K N] [AddCommGroup T] [Module K T]
  (A : P →ₗ[K] L × N × T)

/-- For `A : P → L × N × T`, the `T`-component of `A` on the kernel of its `L × N`-component
`(id × fst) ∘ A`. For the comparison map of a Morse–Bott trajectory ending on a critical
submanifold `E`, with `N` the negative normal fibre and `T` the tangent space of `E`, this is the
differential of the endpoint map of the space of trajectories.

It is the map `ker ((id × fst) ∘ A) → ker (id × fst)` given by `A` (`LinearMap.kerCompToKer`),
followed by the identification of `ker (id × fst) = 0 × ker fst = 0 × 0 × T` with `T`. -/
def endpointOfProdMapFst : ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A) →ₗ[K] T :=
  (snd K N T ∘ₗ (ker (fst K N T)).subtype ∘ₗ
    (kerEquivKerIdProdMap L (fst K N T)).symm.toLinearMap) ∘ₗ A.kerCompToKer _

@[simp]
theorem endpointOfProdMapFst_apply
    (p : ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A)) :
    A.endpointOfProdMapFst p = (A p).2.2 := by
  simp [endpointOfProdMapFst, -ker_fst]

/-- A vector of the kernel of the `L × N`-component of `A` is sent by `A` to `(0, 0, τ p)`, where
`τ` is the endpoint map. -/
theorem apply_eq_endpointOfProdMapFst
    (p : ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A)) :
    A p = (0, 0, A.endpointOfProdMapFst p) := by
  have h := mem_ker.1 p.property
  simp only [comp_apply, prodMap_apply, id_apply, fst_apply, Prod.mk_eq_zero] at h
  ext
  · exact h.1
  · exact h.2
  · simp

/-- The kernel of `A` is the kernel of the endpoint map: `0 → ker A → ker ((id × fst) ∘ A) → T`
is exact. -/
theorem exact_inclusion_endpointOfProdMapFst :
    Function.Exact (Submodule.inclusion (ker_le_ker_comp A
      ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T)))) A.endpointOfProdMapFst := by
  -- The identification `ker (id × fst) ≃ ker fst → T` is injective, so exactness is that of
  -- `kerCompToKer`.
  have h : Function.Injective (snd K N T ∘ₗ (ker (fst K N T)).subtype) := fun x y hxy ↦
    Subtype.ext (Prod.ext ((mem_ker.1 x.property).trans (mem_ker.1 y.property).symm) hxy)
  exact (exact_inclusion_kerCompToKer A _).comp_injective _
    (h.comp (kerEquivKerIdProdMap L (fst K N T)).symm.injective) (by simp [-ker_fst])

/-- If `A` is onto, so is its endpoint map. -/
theorem surjective_endpointOfProdMapFst (hA : Function.Surjective A) :
    Function.Surjective A.endpointOfProdMapFst := by
  -- `kerCompToKer` is onto, and `(0, t)` lies in `ker fst` for every `t : T`.
  have h : Function.Surjective (snd K N T ∘ₗ (ker (fst K N T)).subtype) := fun t ↦
    ⟨⟨(0, t), by simp⟩, rfl⟩
  exact (h.comp (kerEquivKerIdProdMap L (fst K N T)).symm.surjective).comp
    (surjective_kerCompToKer A _ hA)

/-- If `A : P → L × N × T` is onto, so is its `L × N`-component `(id × fst) ∘ A`. -/
theorem surjective_prodMap_fst_comp (hA : Function.Surjective A) :
    Function.Surjective ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A) :=
  surjective_comp (surjective_prodMap Function.surjective_id fst_surjective) hA

end Endpoint

/-- If `A : P → L × N × T` is onto, the kernel of its `L × N`-component has dimension
`dim (ker A) + dim T`. -/
theorem finrank_ker_prodMap_fst_comp {K P L N T : Type*} [DivisionRing K] [AddCommGroup P]
    [Module K P]
    [AddCommGroup L] [Module K L] [AddCommGroup N] [Module K N] [AddCommGroup T] [Module K T]
    [FiniteDimensional K P] (A : P →ₗ[K] L × N × T) (hA : Function.Surjective A) :
    finrank K (ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A)) =
      finrank K (ker A) + finrank K T := by
  rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap L (fst K N T)).finrank_eq,
    ker_fst, ← range_inr, finrank_range_of_inj inr_injective]

/-- If `A : P → L × N × T` is onto, `dim (ker A) = k` and `dim T = e`, the kernel of its
`L × N`-component has dimension `k + e`. -/
theorem finrank_ker_prodMap_fst_comp_eq {K P L N T : Type*} [DivisionRing K] [AddCommGroup P]
    [Module K P] [AddCommGroup L] [Module K L] [AddCommGroup N] [Module K N] [AddCommGroup T]
    [Module K T] [FiniteDimensional K P] (A : P →ₗ[K] L × N × T) (hA : Function.Surjective A)
    {k e : ℕ} (hk : finrank K (ker A) = k) (he : finrank K T = e) :
    finrank K (ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A)) = k + e := by
  rw [finrank_ker_prodMap_fst_comp A hA, hk, he]

/-- If `A : P → L × N × T` is onto, `dim (ker A) = k`, `dim L = l`, `dim N = ν` and `dim T = e`,
then `dim P = k + (l + (ν + e))`. -/
theorem finrank_eq_of_surjective_prod_prod {K P L N T : Type*} [DivisionRing K]
    [AddCommGroup P] [Module K P] [AddCommGroup L] [Module K L] [AddCommGroup N] [Module K N]
    [AddCommGroup T] [Module K T] [FiniteDimensional K P] [FiniteDimensional K L]
    [FiniteDimensional K N] [FiniteDimensional K T] (A : P →ₗ[K] L × N × T)
    (hA : Function.Surjective A) {k l ν e : ℕ} (hk : finrank K (ker A) = k)
    (hl : finrank K L = l) (hν : finrank K N = ν) (he : finrank K T = e) :
    finrank K P = k + (l + (ν + e)) := by
  rw [(exact_subtype_ker_map A).finrank_eq_add (Submodule.injective_subtype _) hA, finrank_prod,
    finrank_prod, hk, hl, hν, he]

/-- If `A : P → L × M` is onto and `ker g ≤ ker g'`, the kernel of `(id × g) ∘ A`, included in the
kernel of `(id × g') ∘ A`, has dimension `dim (ker A) + dim (ker g)`. -/
theorem finrank_range_inclusion_ker_id_prodMap_comp_eq {K P L M N N' : Type*} [DivisionRing K]
    [AddCommGroup P] [Module K P] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N'] [FiniteDimensional K P]
    {A : P →ₗ[K] L × M} (hA : Function.Surjective A) {g : M →ₗ[K] N} {g' : M →ₗ[K] N'}
    (h : ker g ≤ ker g') {k m : ℕ} (hk : finrank K (ker A) = k) (hm : finrank K (ker g) = m) :
    finrank K (range (Submodule.inclusion (ker_id_prodMap_comp_mono A h))) = k + m := by
  rw [finrank_range_of_inj (Submodule.inclusion_injective _), finrank_ker_comp_of_surjective _ hA,
    ← (kerEquivKerIdProdMap L g).finrank_eq, hk, hm]

/-- If `A : P → K × M` and `(f, g) : M → K × N` are onto, the kernel of `(id × g) ∘ A` has
dimension `dim (ker A) + dim (ker (f, g)) + 1`. -/
theorem finrank_ker_id_prodMap_comp_eq_of_surjective_prod {K P M N : Type*} [DivisionRing K]
    [AddCommGroup P] [Module K P] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [FiniteDimensional K P] [FiniteDimensional K M] {A : P →ₗ[K] K × M}
    (hA : Function.Surjective A) {f : M →ₗ[K] K} {g : M →ₗ[K] N}
    (hfg : Function.Surjective (f.prod g)) {k m : ℕ} (hk : finrank K (ker A) = k)
    (hm : finrank K (ker (f.prod g)) = m) :
    finrank K (ker ((LinearMap.id : K →ₗ[K] K).prodMap g ∘ₗ A)) = k + m + 1 := by
  rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap K g).finrank_eq,
    finrank_ker_eq_of_surjective_prod hfg, hk, hm, finrank_self, Nat.add_assoc]

section KerIdProdMapComp

variable {K P L M N : Type*} [Ring K] [AddCommGroup P] [Module K P] [AddCommGroup L] [Module K L]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The sequence `0 → ker A → ker ((id × g) ∘ A) → ker g`, whose second map is given by `A`
(`LinearMap.kerCompToKer`) followed by the identification `ker (id × g) ≃ ker g`, is exact. -/
theorem exact_inclusion_kerEquivKerIdProdMap_symm_comp_kerCompToKer (A : P →ₗ[K] L × M)
    (g : M →ₗ[K] N) :
    Function.Exact (Submodule.inclusion (ker_le_ker_comp A ((LinearMap.id : L →ₗ[K] L).prodMap g)))
      ((kerEquivKerIdProdMap L g).symm.toLinearMap ∘ₗ A.kerCompToKer _) :=
  (exact_inclusion_kerCompToKer A _).comp_injective (kerEquivKerIdProdMap L g).symm
    (kerEquivKerIdProdMap L g).symm.injective (map_zero _)

/-- If `A : P → L × M` is onto, so is the map `ker ((id × g) ∘ A) → ker g` given by `A`. -/
theorem surjective_kerEquivKerIdProdMap_symm_comp_kerCompToKer {A : P →ₗ[K] L × M}
    (g : M →ₗ[K] N) (hA : Function.Surjective A) :
    Function.Surjective ((kerEquivKerIdProdMap L g).symm.toLinearMap ∘ₗ
      A.kerCompToKer ((LinearMap.id : L →ₗ[K] L).prodMap g)) :=
  (kerEquivKerIdProdMap L g).symm.surjective.comp (surjective_kerCompToKer A _ hA)

end KerIdProdMapComp

/-! ### The broken hyperplane and the fibre product -/

section BrokenHyperplane

variable {K P L N T R : Type*} [Ring K] [AddCommGroup P] [Module K P] [AddCommGroup L]
  [Module K L] [AddCommGroup N] [Module K N] [AddCommGroup T] [Module K T] [AddCommGroup R]
  [Module K R] {A : P →ₗ[K] L × N × T} {B : N × T →ₗ[K] R}

/-- A pair `(m, w)` of the fibre product of the endpoint map `τ` and the projection `ker B → T`
has `τ m = w_T`. -/
theorem endpointOfProdMapFst_eq_of_mem_ker_coprod
    {m : ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A)} {w : ker B}
    (h : (m, w) ∈ ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype)))) :
    A.endpointOfProdMapFst m = (w : N × T).2 :=
  add_neg_eq_zero.1 (by simpa using mem_ker.1 h)

/-- For a pair `(m, w)` of the fibre product of the endpoint map and the projection `ker B → T`,
and a lift `σ` of `n ↦ (0, n, 0)` along `A`, `A` sends `m + σ w_N` to `(0, w)`. -/
private theorem apply_add_of_mem_ker_coprod (σ : N →ₗ[K] P) (hσ : ∀ n, A (σ n) = (0, n, 0))
    {m : ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A)} {w : ker B}
    (h : (m, w) ∈ ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype)))) :
    A (m + σ (w : N × T).1) = (0, (w : N × T)) := by
  rw [map_add, apply_eq_endpointOfProdMapFst, hσ, endpointOfProdMapFst_eq_of_mem_ker_coprod h]
  simp

/-- The map underlying `LinearMap.fiberProductEquivKerIdProdMapComp`: a pair `(m, w)` of the fibre
product goes to `m + σ w_N`, where `w_N` is the `N`-component of `w`. -/
private def fiberProductToKerIdProdMapComp (σ : N →ₗ[K] P) (hσ : ∀ n, A (σ n) = (0, n, 0)) :
    ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype))) →ₗ[K]
      ker ((LinearMap.id : L →ₗ[K] L).prodMap B ∘ₗ A) :=
  ((((ker _).subtype ∘ₗ fst K _ _) + σ ∘ₗ fst K N T ∘ₗ (ker B).subtype ∘ₗ snd K _ _) ∘ₗ
    (ker _).subtype).codRestrict _ fun z ↦ by
      rw [mem_ker_id_prodMap_comp_iff]
      simp [apply_add_of_mem_ker_coprod σ hσ z.property]

private theorem coe_fiberProductToKerIdProdMapComp_apply (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0))
    (z : ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype)))) :
    (fiberProductToKerIdProdMapComp σ hσ z : P) = (z.val.1 : P) + σ ((z.val.2 : N × T).1) := (rfl)

/-- `A` sends the image of `(m, w)` under `fiberProductToKerIdProdMapComp` to `(0, w)`. -/
private theorem apply_coe_fiberProductToKerIdProdMapComp (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0))
    (z : ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype)))) :
    A (fiberProductToKerIdProdMapComp σ hσ z) = (0, (z.val.2 : N × T)) :=
  apply_add_of_mem_ker_coprod σ hσ z.property

private theorem fiberProductToKerIdProdMapComp_injective (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0)) :
    Function.Injective (fiberProductToKerIdProdMapComp (B := B) σ hσ) := by
  -- `A` recovers `w` from the image, and then `m = -σ w_N`.
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have hz₀ := congrArg Subtype.val hz
  have hw : (z.val.2 : N × T) = 0 := by
    have := apply_coe_fiberProductToKerIdProdMapComp σ hσ z
    rw [hz₀, ZeroMemClass.coe_zero, map_zero] at this
    exact (Prod.mk_eq_zero.1 this.symm).2
  have hm : (z.val.1 : P) = 0 := by
    rw [coe_fiberProductToKerIdProdMapComp_apply, hw] at hz₀
    simpa using hz₀
  exact Subtype.ext (Prod.ext (Subtype.ext hm) (Subtype.ext hw))

private theorem fiberProductToKerIdProdMapComp_surjective (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0)) :
    Function.Surjective (fiberProductToKerIdProdMapComp (B := B) σ hσ) := by
  -- Given `x` with `A x = (0, w)`, the vector `m = x - σ w_N` lies in `M₁` with `τ m = w_T`.
  intro x
  obtain ⟨hx₁, hx₂⟩ := (mem_ker_id_prodMap_comp_iff A B).1 x.property
  set w := (A x).2
  have hAm : A (x - σ w.1) = (0, 0, w.2) := by
    rw [map_sub, hσ]
    ext <;> simp [hx₁, w]
  have hm : (x : P) - σ w.1 ∈ ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A) := by
    simp [hAm]
  have hτ : A.endpointOfProdMapFst ⟨_, hm⟩ = w.2 := by
    rw [endpointOfProdMapFst_apply, hAm]
  refine ⟨⟨(⟨_, hm⟩, ⟨w, hx₂⟩), by simp [hτ]⟩, Subtype.ext ?_⟩
  rw [coe_fiberProductToKerIdProdMapComp_apply]
  simp

/-- **The broken stratum as a hyperplane.** Let `M₁` be the kernel of the `L × N`-component of
`A : P → L × N × T`, with endpoint map `τ : M₁ → T` (`LinearMap.endpointOfProdMapFst`), and let
`σ : N → P` lift `n ↦ (0, n, 0)` along `A`. The fibre product `M₁ ×_T ker B` of `τ` and the
projection `ker B → T` is isomorphic to the kernel of `(id × B) ∘ A` by `(m, w) ↦ m + σ w_N`, where
`w_N` is the `N`-component of `w`: `A` sends `m + σ w_N` to `(0, w)`
(`LinearMap.apply_coe_fiberProductEquivKerIdProdMapComp`). The isomorphism restricts to the
identity of `ker A`, embedded in both sides
(`LinearMap.coe_fiberProductEquivKerIdProdMapComp_fiberProductInlOfComp`).

For a broken Morse–Bott trajectory, with `L = K` the flow line, `N` and `T` the negative normal
fibre and tangent space of the middle critical submanifold and `B = (B₁, B₂)` the comparison map of
the second component, the fibre product is the tangent space of the broken stratum
`𝓜(C, E) ×_E 𝓜(E, D)`, and the kernel of `(id × B) ∘ A` is the hyperplane of the limiting tangent
space `ker ((id × B₂) ∘ A)` that it spans. -/
noncomputable def fiberProductEquivKerIdProdMapComp (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0)) :
    ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype))) ≃ₗ[K]
      ker ((LinearMap.id : L →ₗ[K] L).prodMap B ∘ₗ A) :=
  LinearEquiv.ofBijective (fiberProductToKerIdProdMapComp σ hσ)
    ⟨fiberProductToKerIdProdMapComp_injective σ hσ,
      fiberProductToKerIdProdMapComp_surjective σ hσ⟩

/-- `LinearMap.fiberProductEquivKerIdProdMapComp` sends `(m, w)` to `m + σ w_N`. -/
theorem coe_fiberProductEquivKerIdProdMapComp_apply (σ : N →ₗ[K] P) (hσ : ∀ n, A (σ n) = (0, n, 0))
    (z : ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype)))) :
    (fiberProductEquivKerIdProdMapComp σ hσ z : P) = (z.val.1 : P) + σ ((z.val.2 : N × T).1) :=
  (rfl)

/-- `A` sends the image of `(m, w)` under `LinearMap.fiberProductEquivKerIdProdMapComp` to
`(0, w)`. -/
@[simp]
theorem apply_coe_fiberProductEquivKerIdProdMapComp (σ : N →ₗ[K] P) (hσ : ∀ n, A (σ n) = (0, n, 0))
    (z : ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker B).subtype)))) :
    A (fiberProductEquivKerIdProdMapComp σ hσ z) = (0, (z.val.2 : N × T)) :=
  apply_coe_fiberProductToKerIdProdMapComp σ hσ z

/-- `LinearMap.fiberProductEquivKerIdProdMapComp` restricts to the identity of `ker A`, embedded in
the fibre product as the pairs `(x, 0)`. -/
@[simp]
theorem coe_fiberProductEquivKerIdProdMapComp_fiberProductInlOfComp (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0)) (x : ker A) :
    (fiberProductEquivKerIdProdMapComp σ hσ (fiberProductInlOfComp (snd K N T ∘ₗ (ker B).subtype)
      (exact_inclusion_endpointOfProdMapFst A).linearMap_comp_eq_zero x) : P) = x := by
  simp [coe_fiberProductEquivKerIdProdMapComp_apply]

/-- The inverse of `LinearMap.fiberProductEquivKerIdProdMapComp` sends `x` to a pair whose
`ker B`-component is the `N × T`-component of `A x`. -/
@[simp]
theorem coe_fiberProductEquivKerIdProdMapComp_symm_apply_snd (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0)) (x : ker ((LinearMap.id : L →ₗ[K] L).prodMap B ∘ₗ A)) :
    (((fiberProductEquivKerIdProdMapComp σ hσ).symm x).val.2 : N × T) = (A x).2 := by
  conv_rhs => rw [← (fiberProductEquivKerIdProdMapComp σ hσ).apply_symm_apply x,
    apply_coe_fiberProductEquivKerIdProdMapComp]

/-- The inverse of `LinearMap.fiberProductEquivKerIdProdMapComp` sends `x` to a pair whose
`M₁`-component is `x - σ w_N`, where `w_N` is the `N`-component of `A x`. -/
@[simp]
theorem coe_fiberProductEquivKerIdProdMapComp_symm_apply_fst (σ : N →ₗ[K] P)
    (hσ : ∀ n, A (σ n) = (0, n, 0)) (x : ker ((LinearMap.id : L →ₗ[K] L).prodMap B ∘ₗ A)) :
    (((fiberProductEquivKerIdProdMapComp σ hσ).symm x).val.1 : P) = x - σ (A x).2.1 := by
  rw [← coe_fiberProductEquivKerIdProdMapComp_symm_apply_snd σ hσ x, eq_sub_iff_add_eq,
    ← coe_fiberProductEquivKerIdProdMapComp_apply σ hσ, LinearEquiv.apply_symm_apply]

end BrokenHyperplane

end LinearMap

namespace Orientation

/-! ### The fibre of the endpoint map -/

section Endpoint

variable {K P L N T : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup P] [Module K P] [AddCommGroup L] [Module K L] [AddCommGroup N] [Module K N]
  [AddCommGroup T] [Module K T] [FiniteDimensional K P] [FiniteDimensional K L]
  [FiniteDimensional K N] [FiniteDimensional K T]
  {A : P →ₗ[K] L × N × T} {k l ν e : ℕ}

/-- **Orienting the fibre of the endpoint map.** Let `A : P → L × N × T` be onto, with kernel of
its `L × N`-component `M = ker ((id × fst) ∘ A)` and endpoint map `τ : M → T`, whose kernel is
`ker A`. Orient `M` from `ker A` and `T` through `0 → ker A → M → T → 0`, and then `P` from `M`
and `[L][N]`, subspace first. This is `(-1) ^ (dim T · (dim L + dim N))` times `P` oriented from
`ker A` and `[L][N][T]` directly: the two orders `[ker A][T][L][N]` and `[ker A][L][N][T]` differ
by moving `T` past `L × N`. -/
theorem shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst (hA : Function.Surjective A)
    (o : Orientation K (ker A) (Fin k)) (oL : Orientation K L (Fin l))
    (oN : Orientation K N (Fin ν)) (oT : Orientation K T (Fin e)) (hk : finrank K (ker A) = k)
    (hl : finrank K L = l) (hν : finrank K N = ν) (he : finrank K T = e) :
    shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_prodMap_fst_comp A hA)
        (shortExact (Submodule.inclusion_injective _) (exact_inclusion_endpointOfProdMapFst A)
          (surjective_endpointOfProdMapFst A hA) o oT hk he)
        (prod oL oN hl hν)
        (finrank_ker_prodMap_fst_comp_eq A hA hk he)
        (by rw [finrank_prod, hl, hν]) =
      (-1 : Kˣ) ^ (e * (l + ν)) • reindex K P (finCongr (by omega))
        (shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA o
          (prod oL (prod oN oT hν he) hl (by rw [finrank_prod, hν, he])) hk
          (by rw [finrank_prod, finrank_prod, hl, hν, he])) := by
  set M := ker ((LinearMap.id : L →ₗ[K] L).prodMap (fst K N T) ∘ₗ A)
  -- The endpoint map is the restriction of the `T`-component of `A` to `M`.
  have hτ : (snd K N T ∘ₗ snd K L (N × T) ∘ₗ A) ∘ₗ M.subtype = A.endpointOfProdMapFst := by
    ext p
    exact (A.endpointOfProdMapFst_apply p).symm
  -- Collapse the tower `ker A ⊆ M ⊆ P` to the single sequence with quotient `T × (L × N)`.
  rw [shortExact_shortExact (Submodule.inclusion_injective _)
    (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA)
    (Submodule.injective_subtype _) (exact_subtype_ker_map _)
    (surjective_prodMap_fst_comp A hA)
    hτ o oT (prod oL oN hl hν) hk he
    (by rw [finrank_prod, hl, hν]) (finrank_ker_prodMap_fst_comp_eq A hA hk he)]
  -- Its quotient `T × (L × N)` is carried to `L × N × T` by moving `T` to the end.
  set eW : (T × L × N) ≃ₗ[K] L × N × T :=
    (LinearEquiv.prodComm K T (L × N)).trans (LinearEquiv.prodAssoc K L N T)
  have E := map_shortExact (injective_comp (Submodule.injective_subtype M)
      (Submodule.inclusion_injective (ker_le_ker_comp A _)))
    ((exact_inclusion_endpointOfProdMapFst A).comp_prod (exact_subtype_ker_map _) hτ)
    (surjective_prod_of_comp_eq_zero (exact_subtype_ker_map _).linearMap_comp_eq_zero
      (hτ ▸ surjective_endpointOfProdMapFst A hA)
      (surjective_prodMap_fst_comp A hA))
    hk (by rw [finrank_prod, finrank_prod, hl, hν, he])
    (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA
    (LinearEquiv.refl K (ker A)) (LinearEquiv.refl K P) eW (by ext; rfl) (by ext <;> simp [eW]) o
    (prod oT (prod oL oN hl hν) he (by rw [finrank_prod, hl, hν]))
  have hW : map (Fin (e + (l + ν))) eW (prod oT (prod oL oN hl hν) he
      (by rw [finrank_prod, hl, hν])) =
      (-1 : Kˣ) ^ (e * (l + ν)) • reindex K (L × N × T) (finCongr (by omega))
        (prod oL (prod oN oT hν he) hl (by rw [finrank_prod, hν, he])) := by
    rw [map_trans, map_prodComm_prod, map_units_smul, map_reindex, map_prodAssoc_prod]
    simp
  simp only [Orientation.map_refl, Equiv.refl_apply, hW] at E
  rw [shortExact_units_smul_right, shortExact_reindex_finCongr_right] at E
  rw [E]
  simp

end Endpoint

/-! ### The orientation at a broken Morse–Bott trajectory -/

section Broken

variable {K P N T Q : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup P] [Module K P] [AddCommGroup N] [Module K N] [AddCommGroup T] [Module K T]
  [AddCommGroup Q] [Module K Q] [FiniteDimensional K P] [FiniteDimensional K N]
  [FiniteDimensional K T] [FiniteDimensional K Q]
  {A : P →ₗ[K] K × N × T} {B₁ : N × T →ₗ[K] K} {B₂ : N × T →ₗ[K] Q} {k m₂ ν e c : ℕ}

/-- **The orientation at a broken Morse–Bott trajectory.** Let `A : P → K × N × T` and
`B = (B₁, B₂) : N × T → K × Q` be onto, and `P`, `N`, `T`, `Q` oriented. Orient
`M₁ = ker ((id × fst) ∘ A)` by `[P] = [M₁][K][N]`, the fibre `ker A` of its endpoint map
`τ : M₁ → T` by `[M₁] = [ker A][T]`, `M₂ = ker B` by `[N][T] = [M₂][K][Q]`, and the kernel of
`G = (id × B₂) ∘ A` by `[P] = [ker G][K][Q]`, all subspace first. Then the orientation of `ker G`
is `(-1) ^ (dim M₂ + 1 + dim T · (1 + dim N))` times the one built from `ker A` and
`ker (id × B₂)`, which is `ker B₂` in the second factor oriented as `[M₂][K]` through
`0 → M₂ → ker B₂ → K → 0` with quotient map `B₁`.

For a broken Morse–Bott trajectory through a critical submanifold `E`, `P` is the tangent space
`ν⁻_C × TC` of the unstable manifold of `C`, `A` the comparison map of the first component, with
values in the flow line, the negative normal fibre `N = ν⁻_E` and the tangent space `T = TE`, and
`B` the comparison map of the second component on `ν⁻_E × TE`. Then `M₁` and `M₂` are the tangent
spaces of `𝓜(C, E)` and `𝓜(E, D)`, and `ker G` is the limit of the tangent spaces of `𝓜(C, D)`
along trajectories breaking at `E`. -/
theorem shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst
    (hA : Function.Surjective A) (hB : Function.Surjective (B₁.prod B₂))
    (op : Orientation K P (Fin (k + (1 + (m₂ + (1 + c))))))
    (oN : Orientation K N (Fin ν)) (oT : Orientation K T (Fin e)) (oq : Orientation K Q (Fin c))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hν : finrank K N = ν) (he : finrank K T = e) (hc : finrank K Q = c)
    (hR : ν + e = m₂ + (1 + c)) :
    shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (by
          rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap K B₂).finrank_eq,
            finrank_ker_eq_of_surjective_prod hB, hk, hm₂, finrank_self])
        (by rw [finrank_prod, finrank_self, hc])
        (reindex K P (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) =
      (-1 : Kˣ) ^ (m₂ + 1 + e * (1 + ν)) •
        shortExact (Submodule.inclusion_injective (ker_le_ker_comp A (id.prodMap B₂)))
          (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA)
          (shortExactLeft (Submodule.inclusion_injective _)
            (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
            (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
              (surjective_prodMap_fst_comp A hA)
              (finrank_ker_prodMap_fst_comp_eq A hA hk he)
              (by rw [finrank_prod, finrank_self, hν])
              (reindex K P (finCongr (by omega)) op)
              ((Basis.singleton (Fin 1) K).orientation.prod oN (finrank_self K) hν))
            oT)
          (map (Fin (m₂ + 1)) (kerEquivKerIdProdMap K B₂)
            (shortExact (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
              (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB)
              (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _) hB hm₂
                (by rw [finrank_prod, finrank_self, hc])
                (reindex K (N × T) (finCongr hR) (prod oN oT hν he))
                ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc))
              (Basis.singleton (Fin 1) K).orientation hm₂ (finrank_self K))) hk
          ((kerEquivKerIdProdMap K B₂).finrank_eq.symm.trans (by
            rw [finrank_ker_eq_of_surjective_prod hB, hm₂, finrank_self])) := by
  have hR' : finrank K (N × T) = m₂ + (1 + c) := by rw [finrank_prod, hν, he, hR]
  rw [shortExactLeft_ker_prodMap_comp_ker_prod hA hB op
      (reindex K (N × T) (finCongr hR) (prod oN oT hν he)) oq hk hm₂ hc hR',
    show (-1 : Kˣ) ^ (m₂ + 1 + e * (1 + ν)) = (-1) ^ (m₂ + 1) * (-1) ^ (e * (1 + ν)) from
      pow_add _ _ _, mul_smul]
  congr 1
  rw [← shortExact_units_smul_left]
  congr 1
  -- The fibre of the endpoint map, oriented through `M₁`, against `ker A` oriented directly.
  rw [shortExactLeft_eq_iff, shortExact_units_smul_left]
  have E := shortExact_ker_prodMap_fst_shortExact_endpointOfProdMapFst hA
    (shortExactLeft (Submodule.inclusion_injective _)
      (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
      (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_prodMap_fst_comp A hA)
        (finrank_ker_prodMap_fst_comp_eq A hA hk he)
        (by rw [finrank_prod, finrank_self, hν])
        (reindex K P (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) K).orientation.prod oN (finrank_self K) hν))
      oT)
    (Basis.singleton (Fin 1) K).orientation oN oT hk (finrank_self K) hν he
  simp only [shortExact_shortExactLeft] at E
  rw [prod_reindex_finCongr_right, shortExact_reindex_finCongr_right]
  conv_rhs => rw [(reindex_finCongr_eq_iff _ _ _).1 E]
  simp

omit [FiniteDimensional K Q] in
/-- **The broken stratum as a fibre product.** In the setting of
`Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst`, let
`M₁` be oriented by `[P] = [M₁][K][N]` and `M₂` by `[N][T] = [M₂][K][Q]`. The fibre product
`M₁ ×_T M₂` of the endpoint map `τ : M₁ → T` and the source map `M₂ → T`, oriented by the fibre
product convention `[M₁][M₂] = (-1) ^ (dim M₂ · dim T) [M₁ ×_T M₂][T]`, is the subspace-first
orientation `[ker A][M₂]` of `0 → ker A → M₁ ×_T M₂ → M₂ → 0`, with `ker A` oriented as the fibre
of `τ`. For a broken Morse–Bott trajectory this is the orientation of the broken stratum
`𝓜(C, E) ×_E 𝓜(E, D)`. -/
theorem fiberProduct_endpointOfProdMapFst_snd_eq_shortExact (hA : Function.Surjective A)
    (oM₁ : Orientation K (ker ((LinearMap.id : K →ₗ[K] K).prodMap (fst K N T) ∘ₗ A))
      (Fin (k + e)))
    (oM₂ : Orientation K (ker (B₁.prod B₂)) (Fin m₂)) (oT : Orientation K T (Fin e))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (he : finrank K T = e) :
    fiberProduct (surjective_coprod_of_surjective_left
        (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)) (surjective_endpointOfProdMapFst A hA))
        oM₁ oM₂ oT
        (finrank_ker_prodMap_fst_comp_eq A hA hk he)
        hm₂ he (add_right_comm k m₂ e) =
      shortExact
        (V := ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))))
        (fiberProductInlOfComp_injective (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
          (exact_inclusion_endpointOfProdMapFst A).linearMap_comp_eq_zero
          (Submodule.inclusion_injective _))
        (exact_fiberProductInlOfComp (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
          (exact_inclusion_endpointOfProdMapFst A))
        (surjective_snd_comp_subtype_ker_coprod_neg (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
          (surjective_endpointOfProdMapFst A hA))
        (shortExactLeft (Submodule.inclusion_injective _)
          (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
          oM₁ oT)
        oM₂ hk hm₂ := by
  conv_lhs => rw [← shortExact_shortExactLeft (Submodule.inclusion_injective _)
    (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he oM₁ oT]
  rw [fiberProduct_shortExact_eq_shortExact]

omit [FiniteDimensional K Q] in
/-- The hyperplane `H = ker ((id × B) ∘ A)`, `B = (B₁, B₂)`, of `ker G`, `G = (id × B₂) ∘ A`,
oriented by an outward vector `v` (`B₁ (A v)_{N × T} < 0`) from the subspace-first orientation
`[ker A][ker B₂]` of `0 → ker A → ker G → ker B₂ → 0`, with `ker B₂` oriented as `[M₂][K]`,
`M₂ = ker B`: it is `(-1) ^ (dim ker A + dim M₂ + 1)` times the subspace-first orientation
`[ker A][M₂]` of `0 → ker A → H → M₂ → 0`. -/
private theorem transverse_shortExact_kerCompToKer_prodMap (hA : Function.Surjective A)
    (hB : Function.Surjective (B₁.prod B₂)) (oU : Orientation K (ker A) (Fin k))
    (oM₂ : Orientation K (ker (B₁.prod B₂)) (Fin m₂)) (hk : finrank K (ker A) = k)
    (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    {v : ker ((LinearMap.id : K →ₗ[K] K).prodMap B₂ ∘ₗ A)} (hv : B₁ (A v).2 < 0) :
    (shortExact (c := m₂ + 1) (Submodule.inclusion_injective (ker_le_ker_comp A _))
        (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA) oU
        (map (Fin (m₂ + 1)) (kerEquivKerIdProdMap K B₂)
          (shortExact (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
            (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB) oM₂
            (Basis.singleton (Fin 1) K).orientation hm₂ (finrank_self K)))
        hk (by rw [← (kerEquivKerIdProdMap K B₂).finrank_eq, finrank_ker_eq_of_surjective_prod hB,
          hm₂, finrank_self])).transverse (k := k + m₂)
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
          ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂)
        (notMem_range_inclusion_ker_id_prodMap_comp A hv.ne) =
      (-1 : Kˣ) ^ (k + (m₂ + 1)) • map (Fin (k + m₂)) (LinearEquiv.ofInjective _
          (Submodule.inclusion_injective (ker_id_prodMap_comp_mono A
            ((ker_prod B₁ B₂).trans_le inf_le_right))))
        (shortExact (Submodule.inclusion_injective (ker_le_ker_comp A _))
          (exact_inclusion_kerEquivKerIdProdMap_symm_comp_kerCompToKer A _)
          (surjective_kerEquivKerIdProdMap_symm_comp_kerCompToKer _ hA)
          oU oM₂ hk hm₂) := by
  have hle : ker (B₁.prod B₂) ≤ ker B₂ := (ker_prod B₁ B₂).trans_le inf_le_right
  set eB₂ := kerEquivKerIdProdMap K B₂
  have hW : finrank K (ker B₂) = m₂ + 1 := by
    rw [finrank_ker_eq_of_surjective_prod hB, hm₂, finrank_self]
  have hWι : finrank K (LinearMap.range (Submodule.inclusion hle)) = m₂ := by
    rw [finrank_range_of_inj (Submodule.inclusion_injective _), hm₂]
  -- Read the quotient `ker (id × B₂)` as `ker B₂`.
  have E := map_shortExact (Submodule.inclusion_injective (ker_le_ker_comp A _))
    (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA) hk
    (eB₂.finrank_eq.symm.trans hW) (Submodule.inclusion_injective (ker_le_ker_comp A _))
    (g' := eB₂.symm.toLinearMap ∘ₗ A.kerCompToKer _)
    (exact_inclusion_kerEquivKerIdProdMap_symm_comp_kerCompToKer A _)
    (surjective_kerEquivKerIdProdMap_symm_comp_kerCompToKer _ hA)
    (LinearEquiv.refl K _) (LinearEquiv.refl K _) eB₂.symm (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun _ ↦ rfl)
  simp only [Orientation.map_refl, Equiv.refl_apply, ← Orientation.map_symm] at E
  rw [E, Equiv.symm_apply_apply]
  -- The vector `v` reads as `w = (A v)_{N × T}` in `ker B₂`, with `B₁ w < 0`, so it is outward,
  -- and `[ker B₂] = [M₂][K]` induces `(-1) ^ (m₂ + 1) [M₂]` on `M₂`.
  set w : ker B₂ := eB₂.symm (A.kerCompToKer _ v)
  have hw : B₁ (w : N × T) = B₁ (A v).2 := by
    rw [coe_kerEquivKerIdProdMap_symm_apply, coe_kerCompToKer_apply]
  have hwι : w ∉ LinearMap.range (Submodule.inclusion hle) := by
    rintro ⟨x, hx⟩
    have h : B₁ (x : N × T) = 0 := mem_ker.1 ((ker_prod B₁ B₂).le x.property).1
    -- `B₁` vanishes on the image of the inclusion, but not at `w`.
    have hx' := congrArg (fun y : ker B₂ ↦ B₁ (y : N × T)) hx
    simp only [Submodule.coe_inclusion] at hx'
    rw [hx', hw] at h
    exact hv.ne h
  have hoW := transverse_shortExact_singleton_of_neg (Submodule.inclusion_injective hle)
    (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB) (by simpa [hw] using hv)
    hwι oM₂ hm₂ hW hWι
  rw [← Orientation.map_units_smul] at hoW
  -- Cut the hyperplane `H` out of the quotient `ker B₂` of `0 → ker A → ker G → ker B₂ → 0`.
  rw [transverse_shortExact_right (Submodule.inclusion_injective (ker_le_ker_comp A _))
    (g := eB₂.symm.toLinearMap ∘ₗ A.kerCompToKer _)
    (exact_inclusion_kerEquivKerIdProdMap_symm_comp_kerCompToKer A _)
    (surjective_kerEquivKerIdProdMap_symm_comp_kerCompToKer _ hA)
    (Submodule.inclusion_injective (ker_le_ker_comp A _))
    (g' := (kerEquivKerIdProdMap K (B₁.prod B₂)).symm.toLinearMap ∘ₗ A.kerCompToKer _)
    (exact_inclusion_kerEquivKerIdProdMap_symm_comp_kerCompToKer A _)
    (surjective_kerEquivKerIdProdMap_symm_comp_kerCompToKer _ hA)
    (Submodule.inclusion_injective _) (Submodule.inclusion_injective hle)
    (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ Subtype.ext (by simp [eB₂])) _ hwι _ _
    _ hk hW hm₂ hWι _ _ hoW, shortExact_units_smul_right, Orientation.map_units_smul, smul_smul,
    ← pow_add]

/-- **The outward-first orientation of the broken hyperplane.** In the setting of
`Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst`, let
`H = ker ((id × B) ∘ A)`, `B = (B₁, B₂)`: the hyperplane of `ker G`, `G = (id × B₂) ∘ A`, on which
`B₁` vanishes, which sits in the short exact sequence `0 → ker A → H → ker B → 0`. For a vector
`v ∈ ker G` with `B₁ (A v)_{N × T} < 0`, the orientation of `H` induced by the orientation
`[P] = [ker G][K][Q]` of `ker G` and the outward vector `v` is
`(-1) ^ (dim ker A + dim T + dim T · dim N)` times the subspace-first orientation `[ker A][M₂]`
of that sequence, with `ker A` oriented as the fibre of the endpoint map and `M₂ = ker B` by
`[N][T] = [M₂][K][Q]`. -/
theorem transverse_shortExactLeft_ker_prodMap_comp_eq_shortExact (hA : Function.Surjective A)
    (hB : Function.Surjective (B₁.prod B₂))
    (op : Orientation K P (Fin (k + (1 + (m₂ + (1 + c))))))
    (oN : Orientation K N (Fin ν)) (oT : Orientation K T (Fin e)) (oq : Orientation K Q (Fin c))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hν : finrank K N = ν) (he : finrank K T = e) (hc : finrank K Q = c)
    (hR : ν + e = m₂ + (1 + c)) {v : ker ((LinearMap.id : K →ₗ[K] K).prodMap B₂ ∘ₗ A)}
    (hv : B₁ (A v).2 < 0) :
    (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (by rw [finrank_prod, finrank_self, hc])
        (reindex K P (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)).transverse
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
          ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂)
        (notMem_range_inclusion_ker_id_prodMap_comp A hv.ne) =
      (-1 : Kˣ) ^ (k + e + e * ν) • map (Fin (k + m₂)) (LinearEquiv.ofInjective _
          (Submodule.inclusion_injective (ker_id_prodMap_comp_mono A
            ((ker_prod B₁ B₂).trans_le inf_le_right))))
        (shortExact (Submodule.inclusion_injective (ker_le_ker_comp A _))
          (exact_inclusion_kerEquivKerIdProdMap_symm_comp_kerCompToKer A _)
          (surjective_kerEquivKerIdProdMap_symm_comp_kerCompToKer _ hA)
          (shortExactLeft (Submodule.inclusion_injective _)
            (exact_inclusion_endpointOfProdMapFst A) (surjective_endpointOfProdMapFst A hA) hk he
            (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
              (surjective_prodMap_fst_comp A hA)
              (finrank_ker_prodMap_fst_comp_eq A hA hk he)
              (by rw [finrank_prod, finrank_self, hν])
              (reindex K P (finCongr (by omega)) op)
              ((Basis.singleton (Fin 1) K).orientation.prod oN (finrank_self K) hν))
            oT)
          (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _) hB hm₂
            (by rw [finrank_prod, finrank_self, hc])
            (reindex K (N × T) (finCongr hR) (prod oN oT hν he))
            ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc))
          hk hm₂) := by
  rw [shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst hA hB op oN oT
      oq hk hm₂ hν he hc hR, transverse_units_smul, transverse_shortExact_kerCompToKer_prodMap hA hB
      _ _ hk hm₂ hv, smul_smul]
  congr 1
  -- The signs: `(m₂ + 1 + e (1 + ν)) + (k + (m₂ + 1)) ≡ k + e + e ν` modulo two.
  rw [← pow_add, show m₂ + 1 + e * (1 + ν) + (k + (m₂ + 1)) =
      2 * (m₂ + 1) + (k + e + e * ν) by ring]
  simp [pow_add, pow_mul]

/-- **The sign of the outward-first broken face.** In the setting of
`Orientation.shortExactLeft_ker_prodMap_comp_ker_prod_eq_shortExact_endpointOfProdMapFst`, let
`φ : M₁ ×_T M₂ ≃ H` identify the fibre product of the endpoint map `τ : M₁ → T` and the source map
`M₂ → T` with the hyperplane `H = ker ((id × B) ∘ A)` of `ker G`, `G = (id × B₂) ∘ A`, compatibly
with the two extensions of `M₂` by `ker A`: `φ (x, 0) = x` for `x ∈ ker A`, and `A (φ z)` has
`N × T`-component the `M₂`-component of `z`. Such an identification exists
(`LinearMap.fiberProductEquivKerIdProdMapComp`). For `v ∈ ker G` with `B₁ (A v)_{N × T} < 0`, the
orientation of `H` induced by `[P] = [ker G][K][Q]` and the vector `v` is `(-1) ^ (m_CE + e λ_E)`
times the image under `φ` of the fibre product orientation of `M₁ ×_T M₂`, where
`m_CE = dim M₁ = dim ker A + dim T`, `e = dim T` and `λ_E = dim N`.

For a broken Morse–Bott trajectory through `E`, with the flow line `K` oriented by the flow
(through the coordinate `-df`), the outward direction is `-w₀`, which a vector `v` with
`B₁ (A v)_{N × T} < 0` represents modulo `H`. Conditionally on the comparison of the outward
direction with the lift of the gluing vector and on the collar charts identifying `H` with the
tangent space of the broken stratum, neither of which is formalized here, this is the sign
`(-1) ^ (m_CE + e λ_E)` of the face `𝓜(C, E) ×_E 𝓜(E, D)` in the outward-first boundary
orientation of the compactified trajectory space, the outward-first summand of
`TauCeti.bottBrokenFaceExponent`. -/
theorem transverse_shortExactLeft_ker_prodMap_comp_eq_map_fiberProduct
    (hA : Function.Surjective A) (hB : Function.Surjective (B₁.prod B₂))
    (op : Orientation K P (Fin (k + (1 + (m₂ + (1 + c))))))
    (oN : Orientation K N (Fin ν)) (oT : Orientation K T (Fin e)) (oq : Orientation K Q (Fin c))
    (hk : finrank K (ker A) = k) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hν : finrank K N = ν) (he : finrank K T = e) (hc : finrank K Q = c)
    (hR : ν + e = m₂ + (1 + c))
    (φ : ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))) ≃ₗ[K]
      ker ((LinearMap.id : K →ₗ[K] K).prodMap (B₁.prod B₂) ∘ₗ A))
    (hφ₁ : ∀ x : ker A, (φ (fiberProductInlOfComp (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
      (exact_inclusion_endpointOfProdMapFst A).linearMap_comp_eq_zero x) : P) = x)
    (hφ₂ : ∀ z, (A (φ z)).2 = (z.val.2 : N × T))
    {v : ker ((LinearMap.id : K →ₗ[K] K).prodMap B₂ ∘ₗ A)} (hv : B₁ (A v).2 < 0) :
    (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (by rw [finrank_prod, finrank_self, hc])
        (reindex K P (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)).transverse
        (finrank_ker_id_prodMap_comp_eq_of_surjective_prod hA hB hk hm₂)
        (finrank_range_inclusion_ker_id_prodMap_comp_eq hA
          ((ker_prod B₁ B₂).trans_le inf_le_right) hk hm₂)
        (notMem_range_inclusion_ker_id_prodMap_comp A hv.ne) =
      (-1 : Kˣ) ^ (k + e + e * ν) • map (Fin (k + m₂)) (LinearEquiv.ofInjective _
          (Submodule.inclusion_injective (ker_id_prodMap_comp_mono A
            ((ker_prod B₁ B₂).trans_le inf_le_right))))
        (map (Fin (k + m₂)) φ (fiberProduct (surjective_coprod_of_surjective_left
            (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)) (surjective_endpointOfProdMapFst A hA))
          (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
            (surjective_prodMap_fst_comp A hA)
            (finrank_ker_prodMap_fst_comp_eq A hA hk he)
            (by rw [finrank_prod, finrank_self, hν])
            (reindex K P (finCongr (by omega)) op)
            ((Basis.singleton (Fin 1) K).orientation.prod oN (finrank_self K) hν))
          (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _) hB hm₂
            (by rw [finrank_prod, finrank_self, hc])
            (reindex K (N × T) (finCongr hR) (prod oN oT hν he))
            ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc))
          oT (finrank_ker_prodMap_fst_comp_eq A hA hk he) hm₂ he (add_right_comm k m₂ e))) := by
  set eB := kerEquivKerIdProdMap K (B₁.prod B₂)
  -- `φ` is an isomorphism from `0 → ker A → M₁ ×_T M₂ → M₂ → 0` to `0 → ker A → H → M₂ → 0`.
  have h₁ : Submodule.inclusion (ker_le_ker_comp A ((LinearMap.id : K →ₗ[K] K).prodMap
      (B₁.prod B₂))) ∘ₗ (LinearEquiv.refl K (ker A)).toLinearMap =
      φ.toLinearMap ∘ₗ fiberProductInlOfComp (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
        (exact_inclusion_endpointOfProdMapFst A).linearMap_comp_eq_zero :=
    LinearMap.ext fun x ↦ Subtype.ext (by simpa using (hφ₁ x).symm)
  have h₂ : (eB.symm.toLinearMap ∘ₗ A.kerCompToKer _) ∘ₗ φ.toLinearMap =
      (LinearEquiv.refl K _).toLinearMap ∘ₗ (snd _ _ _ ∘ₗ (ker _).subtype) :=
    LinearMap.ext fun z ↦ Subtype.ext (by simp [eB, hφ₂])
  rw [transverse_shortExactLeft_ker_prodMap_comp_eq_shortExact hA hB op oN oT oq hk hm₂ hν he hc
      hR hv, fiberProduct_endpointOfProdMapFst_snd_eq_shortExact hA _ _ oT hk hm₂ he]
  have t₁ := fiberProductInlOfComp_injective (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
    (exact_inclusion_endpointOfProdMapFst A).linearMap_comp_eq_zero
    (Submodule.inclusion_injective (ker_le_ker_comp A _))
  have t₂ := exact_fiberProductInlOfComp (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
    (exact_inclusion_endpointOfProdMapFst A)
  have t₃ := surjective_snd_comp_subtype_ker_coprod_neg (snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype)
    (surjective_endpointOfProdMapFst A hA)
  have E3 := map_shortExact (U := ker A)
    (V := ker (A.endpointOfProdMapFst.coprod (-(snd K N T ∘ₗ (ker (B₁.prod B₂)).subtype))))
    (W := ker (B₁.prod B₂)) t₁ t₂ t₃ hk hm₂ (U' := ker A)
    (V' := ker ((LinearMap.id : K →ₗ[K] K).prodMap (B₁.prod B₂) ∘ₗ A)) (W' := ker (B₁.prod B₂))
    (Submodule.inclusion_injective _) (g' := eB.symm.toLinearMap ∘ₗ A.kerCompToKer _)
    (exact_inclusion_kerEquivKerIdProdMap_symm_comp_kerCompToKer A _)
    (surjective_kerEquivKerIdProdMap_symm_comp_kerCompToKer _ hA) _ _ _ h₁ h₂
  rw [E3]
  simp only [Orientation.map_refl, Equiv.refl_apply]

end Broken

end Orientation
