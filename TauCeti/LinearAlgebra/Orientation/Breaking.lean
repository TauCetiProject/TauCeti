/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.ShortExact
public import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# Orientations of kernels at a breaking

Let `A : P → L × R` and `β : R → Q` be surjective linear maps of finite-dimensional vector spaces
over a linearly ordered field, and let `G = (id × β) ∘ A : P → L × Q`. The kernel of `G` contains
that of `A`, with quotient the kernel of `id × β`, which is the kernel `N` of `β` placed in the
second factor (`LinearMap.kerEquivKerIdProdMap`). Orientations of `ker A`, `L`, `N` and `Q`
therefore orient `P` in two ways, subspace first:

* through `0 → ker A → P → L × R → 0`, with `R` oriented by `0 → N → R → Q → 0`, the order is
  `[ker A][L][N][Q]`;
* through `0 → ker G → P → L × Q → 0`, with `ker G` oriented by `0 → ker A → ker G → N → 0`, the
  order is `[ker A][N][L][Q]`.

They differ by the sign `(-1) ^ (dim L · dim N)` of exchanging `L` and `N`
(`Orientation.shortExact_ker_prodMap_comp`).

**Broken trajectories.** This is the linear algebra of the orientations of spaces of Morse
trajectories near a broken trajectory. At a point `y` of a trajectory `u` from `p` to `r`, the
comparison map `A = (df_y, N_r) : V_p → ℝ × V_r`, which reads the derivative of `f` and the normal
coordinates of `W^s(r)` on the unstable directions `V_p` of `p`, is onto, its kernel is the tangent
space of the space `𝓜(p, r)` of trajectories, and `[V_p] = [ker A][ℝ][V_r]` orients `𝓜(p, r)`.
At a point of a trajectory `v` from `r` to `q` the comparison map `B = (B₁, B₂) : V_r → ℝ × V_q`
orients `𝓜(r, q)` in the same way. Trajectories from `p` to `q` close to the broken trajectory
`(u, v)` read the normal coordinates of `W^s(q)` through `V_r`, and their comparison maps converge,
without rescaling, to `G = (df_y, B₂ ∘ N_r) = (id × B₂) ∘ A`
(`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`). The orientation
`[V_p] = [ker G][ℝ][V_q]` of the limiting tangent space is computed by
`Orientation.shortExact_ker_prodMap_comp_ker_prod` and
`Orientation.shortExactLeft_ker_prodMap_comp_ker_prod`: with `m₂ = dim ker B`, it is
`(-1) ^ (m₂ + 1)` times the orientation of `ker A` followed by that of `ker B₂`, which is
`[ker B]` followed by a vector `w₀` with `B w₀ = (1, 0)`. In particular, when
`ind p = ind r + 1 = ind q + 2`, the maps `A` and `B` are isomorphisms, the orientations of their
zero kernels are the signs `ε(u)` and `ε(v)` of the two trajectories, and the line `ker G` is
oriented by `-ε(u) ε(v)` times the gluing direction `g`, the vector with `A g = (0, w₀)`
(`Orientation.basis_orientation_eq_shortExactLeft_ker_iff_of_equiv`).
Comparing the gluing direction with the outward direction of the compactified space of
trajectories then gives the boundary orientation of the broken end.

**Configurations broken at the source of a pair.** For two isomorphisms `A : P ≃ K × R` and
`β : R ≃ Q`, the map `G = β ∘ snd ∘ A : P → Q` has the line `A⁻¹ (K × 0)` as kernel. If `A` carries
the orientation of `P` to `u₁ [K][R]` and `β` carries that of `R` to `u₂ [Q]`, the orientation
of `ker G` induced from `P` and `Q` is positive on `v` exactly when `u₁ u₂ (A v).1 > 0`
(`Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff`). For a pair of
pseudo-gradients this orients the limits of the tangent lines of the one-dimensional intersections
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at a trajectory of `X₀` from `p` to `a` followed by a point of
`W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, by the product of their signs
(`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken`).

**Configurations broken at the source of a family of pairs.** For isomorphisms `A : P ≃ K × R` and
`B : K × R ≃ Q`, the map `G = B ∘ (id × snd ∘ A) : K × P → Q` has the line `0 × A⁻¹ (K × 0)` as
kernel. If `A` carries the orientation of `P` to `u₁ [K][R]` and `B` carries `[K][R]` to `u₂ [Q]`,
the orientation of `ker G` induced from `[K][P]` and `Q` is positive on `(μ, v)` exactly when
`-u₁ u₂ (A v).1 > 0` (`Orientation.basis_orientation_eq_shortExactLeft_ker_comp_prodMap_snd_iff`):
the parameter line `K` is exchanged with the first factor of `A`. For a family of pairs of
pseudo-gradients this orients the limits of the tangent lines of the one-dimensional parametrized
intersections at a trajectory of `X₀` from `p` to `a` followed by a point of the rigid parametrized
intersection from `a` to `r`
(`basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

**Configurations broken at the target of a pair.** For an isomorphism `C : P ≃ K × Q`, the map
`G = snd ∘ C : P → Q` has the line `C⁻¹ (K × 0)` as kernel. If `C` carries the orientation of `P`
to `u [K][Q]`, the orientation of `ker G` induced from `P` and `Q` is positive on `v` exactly when
`u (C v).1 > 0` (`Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`). For a pair
of pseudo-gradients this orients the limits of the tangent lines of the one-dimensional
intersections `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` followed by a
trajectory of `X₁` from `b` to `r`, by the product of their signs
(`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken`).

## Main results

* `Orientation.prod_shortExact_eq_shortExact_ker_prodMap`: `[L][N][Q]` is `(-1) ^ (dim L · dim N)`
  times `[N][L][Q]` as orientations of `L × R`.
* `Orientation.shortExact_ker_prodMap_comp`: the orientations of `P` through `ker A` and through
  `ker ((id × β) ∘ A)` differ by `(-1) ^ (dim L · dim N)`.
* `Orientation.shortExact_ker_prodMap_comp_ker_prod`: the case of two comparison maps
  `A : P → K × R` and `(B₁, B₂) : R → K × Q`, where the sign is `(-1) ^ (dim ker (B₁, B₂) + 1)`.
* `Orientation.shortExactLeft_ker_prodMap_comp_ker_prod`: the same statement for the orientations
  of the kernels induced from orientations of `P`, `R` and `Q`, as the orientations of spaces of
  trajectories are defined.
* `Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_snoc`,
  `Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_cons`: the same
  statement read on bases of `ker G` made of positive bases of `ker A` and `ker B` and a lift of
  `w₀`, placed last or first.
* `Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff`: the orientation of the
  kernel of `β ∘ snd ∘ A` for isomorphisms `A` and `β`.
* `Orientation.basis_orientation_eq_shortExactLeft_ker_comp_prodMap_snd_iff`: the orientation of
  the kernel of `B ∘ (id × snd ∘ A)` for isomorphisms `A : P ≃ K × R` and `B : K × R ≃ Q`.
* `Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`: the orientation of the
  kernel of `snd ∘ C` for an isomorphism `C : P ≃ K × Q`.
* `Orientation.basis_orientation_eq_shortExactLeft_ker_iff_of_equiv`: the orientation of the
  kernel of `(id × snd ∘ B) ∘ A` for isomorphisms `A : P ≃ K × R` and `B : R ≃ K × Q`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 2.3 (orientations of the spaces of trajectories and
  the boundary of the compactified space of index-two trajectories).
-/

public section
noncomputable section

open Module LinearMap

namespace Orientation

variable {K P L R Q : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup P] [Module K P] [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
  [AddCommGroup Q] [Module K Q] [FiniteDimensional K P] [FiniteDimensional K L]
  [FiniteDimensional K R] [FiniteDimensional K Q]

/-! ### Exchanging a factor with a kernel -/

section Exchange

variable {β : R →ₗ[K] Q} {l ν c : ℕ}

/-- Let `β : R → Q` be onto with kernel `N`. Orient `R` from `N` and `Q`, subspace first, and
`L × R` as the product `[L][R] = [L][N][Q]`. Then `L × R` is `(-1) ^ (dim L · dim N)` times the
orientation `[N][L][Q]` of the short exact sequence `0 → N → L × R → L × Q → 0`, with `N` placed in
the second factor and the quotient map `id × β`. -/
theorem prod_shortExact_eq_shortExact_ker_prodMap (hβ : Function.Surjective β)
    (oL : Orientation K L (Fin l)) (n : Orientation K (ker β) (Fin ν))
    (q : Orientation K Q (Fin c)) (hl : finrank K L = l) (hν : finrank K (ker β) = ν)
    (hc : finrank K Q = c) (hR : finrank K R = ν + c) :
    prod oL (shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map β) hβ n q hν hc)
        hl hR =
      (-1 : Kˣ) ^ (l * ν) • reindex K (L × R) (finCongr (by omega))
        (shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
          (surjective_prodMap Function.surjective_id hβ) (map (Fin ν) (kerEquivKerIdProdMap L β) n)
          (prod oL q hl hc) ((kerEquivKerIdProdMap L β).finrank_eq.symm.trans hν)
          (by rw [finrank_prod, hl, hc])) := by
  -- `[L][R] = [L × N][Q]` with `[L × N] = [L][N]`.
  have A := shortExact_id_prodMap (Submodule.injective_subtype _) (exact_subtype_ker_map β) hβ
    oL n q hl hν hc
  -- `[L][N] = (-1) ^ (l ν) [N][L]`, and `[N][L]` is the subspace-first orientation of
  -- `0 → N → L × N → L → 0`.
  have B := map_prodComm_prod n oL hν hl
  have C := map_shortExact inl_injective (Function.Exact.inl_snd (R := K) (M := ker β) (N := L))
    snd_surjective hν hl inr_injective (Function.Exact.inr_fst (R := K) (M := L) (N := ker β))
    fst_surjective (LinearEquiv.refl K (ker β)) (LinearEquiv.prodComm K (ker β) L)
    (LinearEquiv.refl K L) (by ext <;> simp) (by ext <;> simp) n oL
  simp only [map_refl, Equiv.refl_apply, shortExact_inl_snd] at C
  rw [C] at B
  -- Collapse the tower `N ⊆ L × N ⊆ L × R` with quotients `L` and `Q`.
  have D := shortExact_shortExact inr_injective
    (Function.Exact.inr_fst (R := K) (M := L) (N := ker β)) fst_surjective
    (injective_prodMap Function.injective_id (Submodule.injective_subtype _))
    ((exact_subtype_ker_map β).id_prodMap_comp_snd (Z := L))
    (surjective_comp hβ snd_surjective) (h := fst K L R) (by ext <;> simp) n oL q hν hl hc
    (by rw [finrank_prod, hl, hν]; omega)
  -- Identify the collapsed sequence with `0 → ker (id × β) → L × R → L × Q → 0`.
  have hex : Function.Exact ((LinearMap.id : L →ₗ[K] L).prodMap (ker β).subtype)
      (β ∘ₗ snd K L R) := (exact_subtype_ker_map β).id_prodMap_comp_snd
  have hinj : Function.Injective
      ((LinearMap.id : L →ₗ[K] L).prodMap (ker β).subtype ∘ₗ inr K L (ker β)) :=
    injective_comp (injective_prodMap Function.injective_id (Submodule.injective_subtype _))
      inr_injective
  have hex' := (Function.Exact.inr_fst (R := K) (M := L) (N := ker β)).comp_prod hex
    (h := fst K L R) (by ext <;> simp)
  have hsurj : Function.Surjective ((fst K L R).prod (β ∘ₗ snd K L R)) :=
    surjective_prod_of_comp_eq_zero hex.linearMap_comp_eq_zero (fun x ↦ ⟨(x, 0), by simp⟩)
      (surjective_comp hβ snd_surjective)
  have E := map_shortExact hinj hex' hsurj hν (by rw [finrank_prod, hl, hc])
    (Submodule.injective_subtype _) (exact_subtype_ker_map _)
    (surjective_prodMap Function.surjective_id hβ) (kerEquivKerIdProdMap L β) (LinearEquiv.refl K _)
    (LinearEquiv.refl K _) (by ext <;> simp) (by ext <;> simp) n (prod oL q hl hc)
  simp only [map_refl, Equiv.refl_apply] at E
  -- Combine: `[L][R] = [L][N][Q] = (-1) ^ (l ν) [N][L][Q]`.
  have A' := (Equiv.eq_symm_apply _).2 A.symm
  have B' : oL.prod n hl hν = (-1 : Kˣ) ^ (ν * l) •
      reindex K (L × ker β) (finCongr (add_comm ν l))
        (shortExact inr_injective (Function.Exact.inr_fst (R := K) (M := L) (N := ker β))
          fst_surjective n oL hν hl) := by
    simp [B, smul_smul, ← mul_pow, reindex_finCongr_reindex_finCongr]
  rw [A', reindex_symm, finCongr_symm, B', shortExact_units_smul_left,
    shortExact_reindex_finCongr_left, D, E]
  simp only [reindex_units_smul, reindex_finCongr_reindex_finCongr, mul_comm l ν]

end Exchange

/-! ### The kernel of `(id × β) ∘ A` -/

section Comparison

variable {A : P →ₗ[K] L × R} {β : R →ₗ[K] Q} {m l ν c : ℕ}

/-- **Orienting the kernel of `(id × β) ∘ A`.** Let `A : P → L × R` and `β : R → Q` be onto, and
`G = (id × β) ∘ A`. Orient `ker G` from `ker A` and `ker (id × β)`, the kernel `N` of `β` placed in
the second factor, through `0 → ker A → ker G → ker (id × β) → 0`. Then `P` oriented from `ker G`
and `[L][Q]` is `(-1) ^ (dim L · dim N)` times `P` oriented from `ker A` and `[L][R]`, where `R` is
oriented from `N` and `Q`: the two orders `[ker A][N][L][Q]` and `[ker A][L][N][Q]` differ by the
exchange of `L` and `N`. -/
theorem shortExact_ker_prodMap_comp (hA : Function.Surjective A) (hβ : Function.Surjective β)
    (o : Orientation K (ker A) (Fin m)) (oL : Orientation K L (Fin l))
    (n : Orientation K (ker β) (Fin ν)) (q : Orientation K Q (Fin c))
    (hm : finrank K (ker A) = m) (hl : finrank K L = l) (hν : finrank K (ker β) = ν)
    (hc : finrank K Q = c) (hR : finrank K R = ν + c) :
    shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id hβ) hA)
        (shortExact (Submodule.inclusion_injective (ker_le_ker_comp A (id.prodMap β)))
          (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA) o
          (map (Fin ν) (kerEquivKerIdProdMap L β) n) hm
          ((kerEquivKerIdProdMap L β).finrank_eq.symm.trans hν))
        (prod oL q hl hc)
        (by
          rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap L β).finrank_eq, hm, hν])
        (by rw [finrank_prod, hl, hc]) =
      (-1 : Kˣ) ^ (l * ν) • reindex K P (finCongr (by omega))
        (shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA o
          (prod oL (shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map β) hβ n q
            hν hc) hl hR) hm (by rw [finrank_prod, hl, hR])) := by
  have hG : finrank K (ker (id.prodMap β ∘ₗ A)) = m + ν := by
    rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap L β).finrank_eq, hm, hν]
  -- Write `[L][R]` as `(-1) ^ (l ν) [N][L][Q]`, then pass the tower `ker A ⊆ ker G ⊆ P` through
  -- the quotient.
  rw [prod_shortExact_eq_shortExact_ker_prodMap hβ oL n q hl hν hc hR,
    shortExact_units_smul_right, shortExact_reindex_finCongr_right,
    shortExact_shortExact_right (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA
      (Submodule.injective_subtype _) (exact_subtype_ker_map _)
      (surjective_prodMap Function.surjective_id hβ)
      (Submodule.inclusion_injective (ker_le_ker_comp A (id.prodMap β)))
      (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA)
      (Submodule.injective_subtype _) (exact_subtype_ker_map _)
      (surjective_comp (surjective_prodMap Function.surjective_id hβ) hA)
      (Submodule.subtype_comp_inclusion _ _ _)
      (by ext <;> simp) rfl _ _ _ hm _ _ _ hG]
  simp [reindex_finCongr_reindex_finCongr, smul_smul, ← mul_pow]

end Comparison

/-! ### Two comparison maps -/

section Broken

variable {A : P →ₗ[K] K × R} {B₁ : R →ₗ[K] K} {B₂ : R →ₗ[K] Q} {m₁ m₂ c : ℕ}

/-- **The orientation at a broken trajectory.** Let `A : P → K × R` and
`B = (B₁, B₂) : R → K × Q` be onto, oriented kernels `ker A` and `ker B`, and `Q` oriented. Orient
`R` as `[ker B][K][Q]` and `P` as `[ker A][K][R]`, subspace first. The kernel of
`G = (id × B₂) ∘ A` is oriented from `ker A` and `ker (id × B₂)`, which is `ker B₂` placed in the
second factor, oriented as `[ker B][K]` through `0 → ker B → ker B₂ → K → 0` with the quotient
map `B₁`. Then `P` oriented as `[ker G][K][Q]` is `(-1) ^ (dim ker B + 1)` times `[ker A][K][R]`.

For comparison maps of Morse trajectories, `ker A`, `ker B` and `ker G` are the tangent spaces of
the spaces of trajectories from `p` to `r`, from `r` to `q`, and, in the limit along trajectories
breaking at `r`, from `p` to `q`. The line in `ker B₂` lifting `K`, spanned by `w₀` with
`B w₀ = (1, 0)`, is the image under `A` of the gluing direction `g ∈ ker G`, the vector with
`A g = (0, w₀)`. -/
theorem shortExact_ker_prodMap_comp_ker_prod (hA : Function.Surjective A)
    (hB : Function.Surjective (B₁.prod B₂)) (o₁ : Orientation K (ker A) (Fin m₁))
    (o₂ : Orientation K (ker (B₁.prod B₂)) (Fin m₂)) (oq : Orientation K Q (Fin c))
    (hm₁ : finrank K (ker A) = m₁) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hc : finrank K Q = c) (hR : finrank K R = m₂ + (1 + c)) :
    shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (shortExact (Submodule.inclusion_injective (ker_le_ker_comp A (id.prodMap B₂)))
          (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA) o₁
          (map (Fin (m₂ + 1)) (kerEquivKerIdProdMap K B₂)
            (shortExact (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
              (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB) o₂
              (Basis.singleton (Fin 1) K).orientation hm₂ (finrank_self K))) hm₁
          ((kerEquivKerIdProdMap K B₂).finrank_eq.symm.trans (by
            rw [finrank_ker_eq_of_surjective_prod hB, hm₂, finrank_self])))
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)
        (by
          rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap K B₂).finrank_eq,
            finrank_ker_eq_of_surjective_prod hB, hm₁, hm₂, finrank_self])
        (by rw [finrank_prod, finrank_self, hc]) =
      (-1 : Kˣ) ^ (m₂ + 1) • reindex K P (finCongr (by omega))
        (shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA o₁
          ((Basis.singleton (Fin 1) K).orientation.prod
            (shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _) hB o₂
              ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) hm₂
              (by rw [finrank_prod, finrank_self, hc])) (finrank_self K)
            (hR.trans (by omega))) hm₁ (by rw [finrank_prod, finrank_self, hR])) := by
  have hB₂ : Function.Surjective B₂ := surjective_of_surjective_prod_right hB
  have hν : finrank K (ker B₂) = m₂ + 1 := by
    rw [finrank_ker_eq_of_surjective_prod hB, hm₂, finrank_self]
  set n := shortExact (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
    (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB) o₂
    (Basis.singleton (Fin 1) K).orientation hm₂ (finrank_self K)
  -- `R` oriented from `ker B` and `K × Q` is `R` oriented from `ker B₂` and `Q`, once `ker B₂` is
  -- oriented from `ker B` and `K`.
  have T := shortExact_shortExact
    (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
    (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB)
    (Submodule.injective_subtype _) (exact_subtype_ker_map B₂) hB₂ (h := B₁) rfl o₂
    (Basis.singleton (Fin 1) K).orientation oq hm₂ (finrank_self K) hc hν
  have T' := map_shortExact (injective_comp (Submodule.injective_subtype _)
      (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right)))
    ((exact_inclusion_ker_prod B₁ B₂).comp_prod (exact_subtype_ker_map B₂) rfl)
    (surjective_prod_of_comp_eq_zero (exact_subtype_ker_map B₂).linearMap_comp_eq_zero
      (surjective_comp_subtype_ker hB) hB₂) hm₂ (by rw [finrank_prod, finrank_self, hc])
    (Submodule.injective_subtype _) (exact_subtype_ker_map _) hB (LinearEquiv.refl K _)
    (LinearEquiv.refl K _) (LinearEquiv.refl K _)
    (by ext; simp) (by ext <;> simp) o₂
    ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)
  simp only [map_refl, Equiv.refl_apply] at T'
  rw [shortExact_ker_prodMap_comp hA hB₂ o₁ _ n oq hm₁ (finrank_self K) hν hc (by omega), T,
    T', prod_reindex_finCongr_right, shortExact_reindex_finCongr_right]
  simp only [reindex_finCongr_reindex_finCongr, one_mul]

/-- **The orientation at a broken trajectory**, for the orientations of the kernels induced from
orientations `op` of `P`, `or` of `R` and `oq` of `Q`. Orient `ker A` by `[P] = [ker A][K][R]`,
`ker B` by `[R] = [ker B][K][Q]` and `ker G` by `[P] = [ker G][K][Q]`, for
`G = (id × B₂) ∘ A`. Then the orientation of `ker G` is `(-1) ^ (dim ker B + 1)` times the one
built from `ker A` and `ker (id × B₂)`, which is `ker B₂` in the second factor oriented as
`[ker B][K]`. -/
theorem shortExactLeft_ker_prodMap_comp_ker_prod (hA : Function.Surjective A)
    (hB : Function.Surjective (B₁.prod B₂)) (op : Orientation K P (Fin (m₁ + (1 + (m₂ + (1 + c))))))
    (or : Orientation K R (Fin (m₂ + (1 + c)))) (oq : Orientation K Q (Fin c))
    (hm₁ : finrank K (ker A) = m₁) (hm₂ : finrank K (ker (B₁.prod B₂)) = m₂)
    (hc : finrank K Q = c) (hR : finrank K R = m₂ + (1 + c)) :
    shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _)
        (surjective_comp (surjective_prodMap Function.surjective_id
          (surjective_of_surjective_prod_right hB)) hA)
        (by
          rw [finrank_ker_comp_of_surjective _ hA, ← (kerEquivKerIdProdMap K B₂).finrank_eq,
            finrank_ker_eq_of_surjective_prod hB, hm₁, hm₂, finrank_self])
        (by rw [finrank_prod, finrank_self, hc])
        (reindex K P (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) =
      (-1 : Kˣ) ^ (m₂ + 1) •
        shortExact (Submodule.inclusion_injective (ker_le_ker_comp A (id.prodMap B₂)))
          (exact_inclusion_kerCompToKer A _) (surjective_kerCompToKer A _ hA)
          (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map A) hA hm₁
            (by rw [finrank_prod, finrank_self, hR]) op
            ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR))
          (map (Fin (m₂ + 1)) (kerEquivKerIdProdMap K B₂)
            (shortExact (Submodule.inclusion_injective ((ker_prod B₁ B₂).trans_le inf_le_right))
              (exact_inclusion_ker_prod B₁ B₂) (surjective_comp_subtype_ker hB)
              (shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map _) hB hm₂
                (by rw [finrank_prod, finrank_self, hc]) or
                ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc))
              (Basis.singleton (Fin 1) K).orientation hm₂ (finrank_self K))) hm₁
          ((kerEquivKerIdProdMap K B₂).finrank_eq.symm.trans (by
            rw [finrank_ker_eq_of_surjective_prod hB, hm₂, finrank_self])) := by
  rw [shortExactLeft_eq_iff, shortExact_units_smul_left,
    shortExact_ker_prodMap_comp_ker_prod hA hB _ _ oq hm₁ hm₂ hc hR, shortExact_shortExactLeft,
    shortExact_shortExactLeft]
  simp [smul_smul, ← mul_pow]

end Broken

/-! ### Bases of the limiting kernel -/

section BrokenBasis

variable {A : P →ₗ[K] K × R} {B : R →ₗ[K] K × Q} {B₂ : R →ₗ[K] Q} {m₁ m₂ a d c : ℕ}

/-- **Positive bases at a broken trajectory, the lift of `w₀` last.** Let `A : P → K × R` and
`B : R → K × Q` be onto, `B₂` the second component of `B`, and `op`, `or`, `oq` orientations of
`P`, `R` and `Q`, with `dim P = m₁ + 1 + dim R` and `dim R = m₂ + 1 + dim Q`. Let `b₁` and `b₂`
be bases of `ker A` and `ker B`, positive for the orientations `[P] = [ker A][K][R]` and
`[R] = [ker B][K][Q]`, and let `w₀ ∈ R` with `B w₀ = (1, 0)`. A basis `b` of the kernel of
`G = (id × B₂) ∘ A` made of `b₁`, then of vectors `v` with `A v = (0, b₂ j)`, then of a vector `g`
with `A g = (0, w₀)`, has orientation `(-1) ^ (m₂ + 1)` times the orientation `[P] = [ker G][K][Q]`
of `ker G`.

This is `Orientation.shortExactLeft_ker_prodMap_comp_ker_prod` read on such bases. For comparison
maps of Morse trajectories, `b₁` and `b₂` are positive bases of the tangent spaces of the spaces
of trajectories `𝓜(p, r)` and `𝓜(r, q)` and `g` is the gluing direction. -/
theorem basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_snoc
    (hA : Function.Surjective A) (hB : Function.Surjective B) (hB₂ : ∀ x, B₂ x = (B x).2)
    (op : Orientation K P (Fin a)) (or : Orientation K R (Fin d)) (oq : Orientation K Q (Fin c))
    (hpr : a = m₁ + (1 + d)) (hrq : d = m₂ + (1 + c)) (hR : finrank K R = d)
    (hc : finrank K Q = c) (b₁ : Basis (Fin m₁) K (ker A))
    (b₂ : Basis (Fin m₂) K (ker B))
    (hb₁ : b₁.orientation = shortExactLeft (Submodule.injective_subtype _)
      (exact_subtype_ker_map A) hA ((finrank_eq_card_basis b₁).trans (Fintype.card_fin _))
      (by rw [finrank_prod, finrank_self, hR]) (reindex K P (finCongr hpr) op)
      ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR))
    (hb₂ : b₂.orientation = shortExactLeft (Submodule.injective_subtype _)
      (exact_subtype_ker_map _) hB ((finrank_eq_card_basis b₂).trans (Fintype.card_fin _))
      (by rw [finrank_prod, finrank_self, hc]) (reindex K R (finCongr hrq) or)
      ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc))
    {w₀ : R} (hw₀ : B w₀ = (1, 0))
    (b : Basis (Fin (m₁ + m₂ + 1)) K (ker (id.prodMap B₂ ∘ₗ A)))
    (hb_1 : ∀ i, (b (Fin.castSucc (Fin.castAdd m₂ i)) : P) = b₁ i)
    (hb_2 : ∀ j, A (b (Fin.castSucc (Fin.natAdd m₁ j))) = (0, (b₂ j : R)))
    (hb_3 : A (b (Fin.last (m₁ + m₂))) = (0, w₀)) :
    b.orientation = (-1 : Kˣ) ^ (m₂ + 1) • shortExactLeft (Submodule.injective_subtype _)
      (exact_subtype_ker_map _)
      (surjective_comp (surjective_prodMap Function.surjective_id
        fun y ↦ (hB (0, y)).imp fun x hx ↦ by rw [hB₂, hx]) hA)
      ((finrank_eq_card_basis b).trans (Fintype.card_fin _))
      (by rw [finrank_prod, finrank_self, hc]) (reindex K P (finCongr (by omega)) op)
      ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) := by
  subst hpr hrq
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply] at hb₁ hb₂
  -- Write `B` as the pair `(B₁, B₂)` of its components.
  obtain ⟨B₁, B₂', rfl⟩ : ∃ B₁ B₂', B = B₁.prod B₂' := ⟨fst K K Q ∘ₗ B, snd K K Q ∘ₗ B, rfl⟩
  obtain rfl : B₂ = B₂' := LinearMap.ext fun x ↦ by simpa using hB₂ x
  rw [shortExactLeft_ker_prodMap_comp_ker_prod hA hB op or oq
    ((finrank_eq_card_basis b₁).trans (Fintype.card_fin _))
    ((finrank_eq_card_basis b₂).trans (Fintype.card_fin _)) hc hR, ← hb₁, ← hb₂]
  have hν : Function.Exact (Submodule.inclusion ((ker_prod B₁ B₂).trans_le inf_le_right))
      (B₁ ∘ₗ (ker B₂).subtype) := exact_inclusion_ker_prod B₁ B₂
  have hw : w₀ ∈ ker B₂ := mem_ker.2 (congrArg Prod.snd hw₀)
  -- The basis of `ker B₂` made of `b₂` followed by `w₀`.
  set c₂ : Basis (Fin (m₂ + 1)) K (ker B₂) :=
    (Basis.ofExactLift (Submodule.inclusion_injective _) hν b₂ (Basis.singleton (Fin 1) K)
      (fun _ ↦ ⟨w₀, hw⟩) (fun _ ↦ by simpa using congrArg Prod.fst hw₀)).reindex finSumFinEquiv
  rw [Orientation.shortExact_basis_orientation _ _ _ _ _ b₂ (Basis.singleton (Fin 1) K) c₂
      (fun i ↦ by simp [c₂]) (fun j ↦ by simpa [c₂] using congrArg Prod.fst hw₀),
    ← Basis.orientation_map,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b₁ _ (b : Basis (Fin (m₁ + (m₂ + 1))) K _)
      (fun i ↦ Subtype.ext (hb_1 i)) (fun j ↦ ?_), smul_smul, ← mul_pow]
  · simp
  · refine Subtype.ext ?_
    induction j using Fin.lastCases with
    | last => simpa [c₂] using hb_3
    | cast j => simpa [c₂] using hb_2 j

/-- **Positive bases at a broken trajectory, the lift of `w₀` first.** With the notation of
`Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_snoc`, a basis `b` of
the kernel of `G = (id × B₂) ∘ A` made of a vector `g` with `A g = (0, w₀)`, then of `b₁`, then of
vectors `v` with `A v = (0, b₂ j)`, has orientation `(-1) ^ (m₁ + 1)` times the orientation
`[P] = [ker G][K][Q]` of `ker G`: moving `g` to the front costs `(-1) ^ (m₁ + m₂)`.

For comparison maps of Morse trajectories, `g` is the gluing direction, which points out of the
space of unbroken trajectories, so this is the orientation of the boundary face
`𝓜(p, r) × 𝓜(r, q)`, outward first. -/
theorem basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_cons
    (hA : Function.Surjective A) (hB : Function.Surjective B) (hB₂ : ∀ x, B₂ x = (B x).2)
    (op : Orientation K P (Fin a)) (or : Orientation K R (Fin d)) (oq : Orientation K Q (Fin c))
    (hpr : a = m₁ + (1 + d)) (hrq : d = m₂ + (1 + c)) (hR : finrank K R = d)
    (hc : finrank K Q = c) (b₁ : Basis (Fin m₁) K (ker A))
    (b₂ : Basis (Fin m₂) K (ker B))
    (hb₁ : b₁.orientation = shortExactLeft (Submodule.injective_subtype _)
      (exact_subtype_ker_map A) hA ((finrank_eq_card_basis b₁).trans (Fintype.card_fin _))
      (by rw [finrank_prod, finrank_self, hR]) (reindex K P (finCongr hpr) op)
      ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR))
    (hb₂ : b₂.orientation = shortExactLeft (Submodule.injective_subtype _)
      (exact_subtype_ker_map _) hB ((finrank_eq_card_basis b₂).trans (Fintype.card_fin _))
      (by rw [finrank_prod, finrank_self, hc]) (reindex K R (finCongr hrq) or)
      ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc))
    {w₀ : R} (hw₀ : B w₀ = (1, 0))
    (b : Basis (Fin (m₁ + m₂ + 1)) K (ker (id.prodMap B₂ ∘ₗ A)))
    (hb_0 : A (b 0) = (0, w₀)) (hb_1 : ∀ i, (b (Fin.castAdd m₂ i).succ : P) = b₁ i)
    (hb_2 : ∀ j, A (b (Fin.natAdd m₁ j).succ) = (0, (b₂ j : R))) :
    b.orientation = (-1 : Kˣ) ^ (m₁ + 1) • shortExactLeft (Submodule.injective_subtype _)
      (exact_subtype_ker_map _)
      (surjective_comp (surjective_prodMap Function.surjective_id
        fun y ↦ (hB (0, y)).imp fun x hx ↦ by rw [hB₂, hx]) hA)
      ((finrank_eq_card_basis b).trans (Fintype.card_fin _))
      (by rw [finrank_prod, finrank_self, hc]) (reindex K P (finCongr (by omega)) op)
      ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) := by
  -- Move the vector `b 0` to the end, where the `snoc` form reads it.
  have hcyc (t : Fin (m₁ + m₂)) :
      b.reindex (Fin.last (m₁ + m₂)).cycleRange.symm (Fin.castSucc t) = b t.succ := by
    simp
  have h := basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_snoc hA hB hB₂ op or oq
    hpr hrq hR hc b₁ b₂ hb₁ hb₂ hw₀ (b.reindex (Fin.last (m₁ + m₂)).cycleRange.symm)
    (fun i ↦ by rw [hcyc]; exact hb_1 i) (fun j ↦ by rw [hcyc]; exact hb_2 j)
    (by simpa using hb_0)
  rw [Basis.orientation_reindex_cycleRange_symm, Fin.val_last, ← eq_inv_smul_iff] at h
  rw [h, smul_smul, ← inv_pow, inv_neg_one, ← pow_add,
    show m₁ + m₂ + (m₂ + 1) = m₁ + 1 + 2 * m₂ by ring, pow_add, pow_mul]
  simp

end BrokenBasis

/-! ### Breaking at the source of a pair -/

section SourceBroken

variable {G : P →ₗ[K] Q} {c : ℕ}

/-- **The orientation at a configuration broken at the source.** Let `A : P ≃ K × R` and
`β : R ≃ Q` be linear equivalences and `G = β ∘ snd ∘ A`, whose kernel is the line
`A⁻¹ (K × 0)`. Suppose that `A` carries `op` to `u₁` times the orientation `[K][or]` of `K × R`
and that `β` carries `or` to `u₂` times `oq`. Then a vector `v` spanning `ker G` is a positive
basis of the orientation induced on `ker G` by `op` and `oq`, subspace first, exactly when
`u₁ u₂ (A v).1 > 0`.

For a pair of pseudo-gradients `(X₀, X₁)`, `A` is the comparison map of a trajectory of `X₀` from
`p` to `a`, read as the derivative of `f₀` and the normal coordinates of `W^s_{X₀}(a)`, and `β` is
the comparison map of a point of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`; when both are isomorphisms, the
units `u₁` and `u₂` are their signs. The map `G` is then the limit of the comparison maps of the
points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` close to the configuration they form, broken at the source.
-/
theorem basis_orientation_eq_shortExactLeft_ker_comp_snd_iff (A : P ≃ₗ[K] K × R) (β : R ≃ₗ[K] Q)
    (hGA : ∀ v, G v = β (A v).2) (hG : Function.Surjective G) (hk : finrank K (ker G) = 1)
    (hc : finrank K Q = c) (op : Orientation K P (Fin (1 + c))) (or : Orientation K R (Fin c))
    (oq : Orientation K Q (Fin c)) {u₁ u₂ : Kˣ}
    (h₁ : map (Fin (1 + c)) A op =
      u₁ • (Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) (β.finrank_eq.trans hc))
    (h₂ : map (Fin c) β or = u₂ • oq) (b : Basis (Fin 1) K (ker G)) :
    b.orientation = shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG
        hk hc op oq ↔
      0 < ((u₁ * u₂ : Kˣ) : K) * (A (b 0)).1 := by
  -- The vectors of `ker G` have vanishing second coordinate under `A`, so `v ↦ (A v).1`
  -- identifies `ker G` with `K`.
  have hker (v : ker G) : (A v).2 = 0 := β.injective (by rw [← hGA, map_zero]; exact v.property)
  have hA (v : ker G) : A v = ((A v).1, 0) := Prod.ext rfl (hker v)
  let eU : ker G ≃ₗ[K] K := LinearEquiv.ofBijective (fst K K R ∘ₗ A.toLinearMap ∘ₗ (ker G).subtype)
    ⟨fun v w hvw ↦ Subtype.ext (A.injective (by rw [hA v, hA w]; exact Prod.ext hvw rfl)),
      fun t ↦ ⟨⟨A.symm (t, 0), by simp [mem_ker, hGA]⟩, by simp⟩⟩
  have heU (v : ker G) : eU v = (A v).1 := (LinearEquiv.ofBijective_apply _ v).trans (by simp)
  -- Transport `0 → ker G → P → Q → 0` along `A` to `0 → K → K × R → Q → 0`, and that sequence
  -- along `id × β` to the split sequence `0 → K → K × Q → Q → 0`.
  have hex : Function.Exact (inl K K R) (β.toLinearMap ∘ₗ snd K K R) :=
    Function.Exact.comp_injective β Function.Exact.inl_snd β.injective β.map_zero
  have hsurj : Function.Surjective (β.toLinearMap ∘ₗ snd K K R) :=
    β.surjective.comp snd_surjective
  have T₁ := map_shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG hk hc
    inl_injective hex hsurj eU A (LinearEquiv.refl K Q)
    (by ext v <;> simp [heU, hker]) (by ext v; simp [hGA]) b.orientation oq
  have T₂ := map_shortExact inl_injective hex hsurj (finrank_self K) hc inl_injective
    Function.Exact.inl_snd snd_surjective (LinearEquiv.refl K K)
    ((LinearEquiv.refl K K).prodCongr β) (LinearEquiv.refl K Q) (by ext <;> simp)
    (by ext <;> simp) (map (Fin 1) eU b.orientation) oq
  simp only [map_refl, Equiv.refl_apply, shortExact_inl_snd] at T₁ T₂
  -- Both orientations of `P` are compared after transport to `K × Q`.
  have key : shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG b.orientation
      oq hk hc = op ↔
      prod (map (Fin 1) eU b.orientation) oq (finrank_self K) hc =
        prod ((u₁ * u₂) • (Basis.singleton (Fin 1) K).orientation) oq (finrank_self K) hc := by
    rw [← (map (Fin (1 + c)) (A.trans ((LinearEquiv.refl K K).prodCongr β))).injective.eq_iff,
      map_trans, map_trans, T₁, T₂, h₁]
    simp [map_prod, h₂, smul_smul]
  -- The product orientation determines its first factor, which is read off the vector of `b`.
  rw [eq_comm, shortExactLeft_eq_iff, key, prod_inj_left, ← Basis.orientation_map,
    Basis.orientation_eq_units_smul_singleton_iff]
  simp [heU]

end SourceBroken

/-! ### Breaking at the source of a family of pairs -/

section FamilySourceBroken

variable {G : K × P →ₗ[K] Q} {c : ℕ}

/-- **The orientation at a configuration broken at the source of a family.** Let `A : P ≃ K × R`
and `B : K × R ≃ Q` be linear equivalences and `G (μ, v) = B (μ, (A v).2)`, that is
`G = B ∘ (id × snd ∘ A)`, whose kernel is the line `0 × A⁻¹ (K × 0)`. Suppose that `A` carries
`op` to `u₁` times the orientation `[K][or]` of `K × R`, and that `B` carries `[K][or]` to `u₂`
times `oq`, the index types being identified through `1 + dim R = dim P = dim Q`. Then a vector
`(μ, v)` spanning `ker G` is a positive basis of the orientation induced on `ker G` by `[K][op]`
and `oq`, subspace first, exactly when `-u₁ u₂ (A v).1 > 0`.

For a family of pairs of pseudo-gradients `(X₀, X₁)` along maps `Φ λ`, `A` is the comparison map
of a trajectory of `X₀` from `p` to `a`, and `B` that of a point of the parametrized intersection
from `a` to `r`, which reads a parameter velocity and the unstable directions of `a`; when both are
isomorphisms, `u₁` and `u₂` are their signs. The map `G` is then the limit of the comparison maps
of the points of the parametrized intersection from `p` to `r` close to the configuration they
form, broken at the source. The sign `-1` is that of exchanging the two lines `K`, the parameter
line and the direction of `f₀` at `p`. -/
theorem basis_orientation_eq_shortExactLeft_ker_comp_prodMap_snd_iff {m n : ℕ}
    (A : P ≃ₗ[K] K × R) (B : (K × R) ≃ₗ[K] Q) (hGA : ∀ w, G w = B (w.1, (A w.2).2))
    (hG : Function.Surjective G) (hk : finrank K (ker G) = 1) (hR : finrank K R = c)
    (hm : 1 + c = m) (hn : 1 + c = n) (hc : finrank K Q = n) (op : Orientation K P (Fin m))
    (or : Orientation K R (Fin c)) (oq : Orientation K Q (Fin n)) {u₁ u₂ : Kˣ}
    (h₁ : map (Fin m) A op =
      u₁ • reindex K (K × R) (finCongr hm)
        ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR))
    (h₂ : map (Fin (1 + c)) B
      ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR) =
        u₂ • reindex K Q (finCongr hn.symm) oq)
    (b : Basis (Fin 1) K (ker G)) :
    b.orientation = shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG
        hk hc (reindex K (K × P) (finCongr (by omega))
          ((Basis.singleton (Fin 1) K).orientation.prod op (finrank_self K)
            (A.finrank_eq.trans (by rw [finrank_prod, finrank_self, hR, hm])))) oq ↔
      0 < -((u₁ * u₂ : Kˣ) : K) * (A (b 0 : K × P).2).1 := by
  subst hm hn
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply] at h₁ h₂ ⊢
  -- `id × A` carries `[K][op]` to `u₁ [K][K][or]`.
  set A' := (LinearEquiv.refl K K).prodCongr A
  have hA' : map (Fin (1 + (1 + c))) A'
      ((Basis.singleton (Fin 1) K).orientation.prod op (finrank_self K)
        (A.finrank_eq.trans (by rw [finrank_prod, finrank_self, hR]))) =
      u₁ • (Basis.singleton (Fin 1) K).orientation.prod
        ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR) (finrank_self K)
        (by rw [finrank_prod, finrank_self, hR]) := by
    rw [map_prod, map_refl, Equiv.refl_apply, h₁, prod_units_smul_right]
  -- Exchanging the two lines, `σ (s, (t, w)) = (t, (s, w))`, reverses the orientation.
  have hσ := map_prodAssoc_symm_trans_prodComm_prod (Basis.singleton (Fin 1) K).orientation
    (Basis.singleton (Fin 1) K).orientation or (finrank_self K) (finrank_self K) hR
  set σ := ((LinearEquiv.prodAssoc K K K R).symm.trans
    ((LinearEquiv.prodComm K K K).prodCongr (LinearEquiv.refl K R))).trans
    (LinearEquiv.prodAssoc K K K R)
  -- So `D = σ ∘ (id × A)`, with `D (μ, v) = ((A v).1, (μ, (A v).2))`, has `G = B ∘ snd ∘ D`.
  have hD (w : K × P) : (A'.trans σ) w = ((A w.2).1, (w.1, (A w.2).2)) := by
    simp [A', σ]
  have h : map (Fin (1 + (1 + c))) (A'.trans σ)
      ((Basis.singleton (Fin 1) K).orientation.prod op (finrank_self K)
        (A.finrank_eq.trans (by rw [finrank_prod, finrank_self, hR]))) =
      (-u₁) • (Basis.singleton (Fin 1) K).orientation.prod
        ((Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K) hR) (finrank_self K)
        (B.finrank_eq.trans hc) := by
    rw [Orientation.map_trans A' σ, hA', map_units_smul, hσ]
    simp only [reindex_refl, finCongr_refl, Equiv.refl_apply, smul_smul]
    congr 1
    simp
  rw [basis_orientation_eq_shortExactLeft_ker_comp_snd_iff (A'.trans σ) B
    (fun w ↦ by rw [hGA, hD]) hG hk hc _ _ oq h h₂ b, hD]
  simp

end FamilySourceBroken

/-! ### Breaking at the target of a pair -/

section TargetBroken

variable {G : P →ₗ[K] Q} {c : ℕ}

/-- **The orientation at a configuration broken at the target.** Let `C : P ≃ K × Q` be a linear
equivalence and `G = snd ∘ C`, whose kernel is the line `C⁻¹ (K × 0)`. Suppose that `C` carries
`op` to `u` times the orientation `[K][oq]` of `K × Q`. Then a vector `v` spanning `ker G` is a
positive basis of the orientation induced on `ker G` by `op` and `oq`, subspace first, exactly when
`u (C v).1 > 0`.

For a pair of pseudo-gradients `(X₀, X₁)`, `C` is the comparison map of a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)` followed by the comparison map of a trajectory of `X₁` from `b` to `r`,
read as the derivative of `f₁` and the normal coordinates of `W^s_{X₁}(r)`; when both are
isomorphisms, `u` is the product of their signs. The map `G` is then the limit of the comparison
maps of the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` close to the configuration they form, broken at
the target. -/
theorem basis_orientation_eq_shortExactLeft_ker_snd_comp_iff (C : P ≃ₗ[K] K × Q)
    (hGC : ∀ v, G v = (C v).2) (hG : Function.Surjective G) (hk : finrank K (ker G) = 1)
    (hc : finrank K Q = c) (op : Orientation K P (Fin (1 + c))) (oq : Orientation K Q (Fin c))
    {u : Kˣ}
    (h : map (Fin (1 + c)) C op =
      u • (Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc)
    (b : Basis (Fin 1) K (ker G)) :
    b.orientation = shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG
        hk hc op oq ↔
      0 < (u : K) * (C (b 0)).1 := by
  -- The vectors of `ker G` have vanishing second coordinate under `C`, so `v ↦ (C v).1`
  -- identifies `ker G` with `K`.
  have hker (v : ker G) : (C v).2 = 0 := by rw [← hGC]; exact v.property
  have hC (v : ker G) : C v = ((C v).1, 0) := Prod.ext rfl (hker v)
  let eU : ker G ≃ₗ[K] K := LinearEquiv.ofBijective (fst K K Q ∘ₗ C.toLinearMap ∘ₗ (ker G).subtype)
    ⟨fun v w hvw ↦ Subtype.ext (C.injective (by rw [hC v, hC w]; exact Prod.ext hvw rfl)),
      fun t ↦ ⟨⟨C.symm (t, 0), by simp [mem_ker, hGC]⟩, by simp⟩⟩
  have heU (v : ker G) : eU v = (C v).1 := (LinearEquiv.ofBijective_apply _ v).trans (by simp)
  -- Transport `0 → ker G → P → Q → 0` along `C` to the split sequence `0 → K → K × Q → Q → 0`.
  have T := map_shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG hk hc
    inl_injective Function.Exact.inl_snd snd_surjective eU C (LinearEquiv.refl K Q)
    (by ext v <;> simp [heU, hker]) (by ext v; simp [hGC]) b.orientation oq
  simp only [map_refl, Equiv.refl_apply, shortExact_inl_snd] at T
  -- Both orientations of `P` are compared after transport to `K × Q`.
  have key : shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG b.orientation
      oq hk hc = op ↔
      prod (map (Fin 1) eU b.orientation) oq (finrank_self K) hc =
        prod (u • (Basis.singleton (Fin 1) K).orientation) oq (finrank_self K) hc := by
    rw [← (map (Fin (1 + c)) C).injective.eq_iff, T, h, prod_units_smul_left]
  -- The product orientation determines its first factor, which is read off the vector of `b`.
  rw [eq_comm, shortExactLeft_eq_iff, key, prod_inj_left, ← Basis.orientation_map,
    Basis.orientation_eq_units_smul_singleton_iff]
  simp [heU]

end TargetBroken

/-! ### The limiting line at a broken trajectory -/

section BrokenLine

variable {c : ℕ}

/-- **The orientation of the limiting line at a broken trajectory.** Let `A : P ≃ K × R` and
`B : R ≃ K × Q` be linear equivalences and `G v = ((A v).1, (B (A v).2).2)`, that is
`G = (id × snd ∘ B) ∘ A`, whose kernel is the line `A⁻¹ (0 × B⁻¹ (K × 0))`. Suppose that `A`
carries `op` to `u₁` times the orientation `[K][or]` of `K × R`, and that `B` carries `or` to `u₂`
times `[K][oq]`. Then a vector `v` spanning `ker G` is a positive basis of the orientation induced
on `ker G` by `op` and `[K][oq]`, subspace first, exactly when `-u₁ u₂ (B (A v).2).1 > 0`.

For Morse trajectories with `ind p = ind r + 1 = ind q + 2`, `A` and `B` are the comparison maps
of a trajectory from `p` to `r` and of one from `r` to `q`, and `u₁`, `u₂` their signs `ε(u)`,
`ε(v)`. The gluing direction `g`, with `A g = (0, w₀)` and `B w₀ = (1, 0)`, has
`(B (A g).2).1 = 1`, so the limiting line is oriented by `-ε(u) ε(v) g`. The sign `-1` is that of
exchanging the two lines `K`, the direction of `f` at `p` and the one at `r`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_equiv {G : P →ₗ[K] K × Q}
    (A : P ≃ₗ[K] K × R) (B : R ≃ₗ[K] K × Q) (hGA : ∀ v, G v = ((A v).1, (B (A v).2).2))
    (hG : Function.Surjective G) (hk : finrank K (ker G) = 1) (hc : finrank K Q = c)
    (op : Orientation K P (Fin (1 + (1 + c)))) (or : Orientation K R (Fin (1 + c)))
    (oq : Orientation K Q (Fin c)) {u₁ u₂ : Kˣ}
    (h₁ : map (Fin (1 + (1 + c))) A op =
      u₁ • (Basis.singleton (Fin 1) K).orientation.prod or (finrank_self K)
        (B.finrank_eq.trans (by rw [finrank_prod, finrank_self, hc])))
    (h₂ : map (Fin (1 + c)) B or = u₂ • (Basis.singleton (Fin 1) K).orientation.prod oq
      (finrank_self K) hc)
    (b : Basis (Fin 1) K (ker G)) :
    b.orientation = shortExactLeft (Submodule.injective_subtype _) (exact_subtype_ker_map G) hG
        hk (by rw [finrank_prod, finrank_self, hc]) op
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) ↔
      0 < -((u₁ * u₂ : Kˣ) : K) * (B (A (b 0)).2).1 := by
  -- `A` followed by `id × B` carries `op` to `u₁ u₂ [K][K][oq]`.
  set A' := A.trans ((LinearEquiv.refl K K).prodCongr B)
  have hA' : map (Fin (1 + (1 + c))) A' op = (u₁ * u₂) •
      (Basis.singleton (Fin 1) K).orientation.prod
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) (finrank_self K)
        (by rw [finrank_prod, finrank_self, hc]) := by
    rw [Orientation.map_trans, h₁, map_units_smul, map_prod, map_refl, Equiv.refl_apply, h₂,
      prod_units_smul_right, smul_smul]
  -- Exchanging the two lines, `σ (s, (t, w)) = (t, (s, w))`, reverses the orientation.
  have hσ := map_prodAssoc_symm_trans_prodComm_prod (Basis.singleton (Fin 1) K).orientation
    (Basis.singleton (Fin 1) K).orientation oq (finrank_self K) (finrank_self K) hc
  set σ := ((LinearEquiv.prodAssoc K K K Q).symm.trans
    ((LinearEquiv.prodComm K K K).prodCongr (LinearEquiv.refl K Q))).trans
    (LinearEquiv.prodAssoc K K K Q)
  -- So `D = σ ∘ A'`, with `D v = ((B (A v).2).1, G v)`, has `G = snd ∘ D`.
  have hD (v : P) : (A'.trans σ) v = ((B (A v).2).1, ((A v).1, (B (A v).2).2)) := by
    simp [A', σ]
  have h : map (Fin (1 + (1 + c))) (A'.trans σ) op = (-(u₁ * u₂)) •
      (Basis.singleton (Fin 1) K).orientation.prod
        ((Basis.singleton (Fin 1) K).orientation.prod oq (finrank_self K) hc) (finrank_self K)
        (by rw [finrank_prod, finrank_self, hc]) := by
    rw [Orientation.map_trans A' σ, hA', map_units_smul, hσ]
    simp only [reindex_refl, finCongr_refl, Equiv.refl_apply, smul_smul]
    congr 1
    simp
  rw [basis_orientation_eq_shortExactLeft_ker_snd_comp_iff (A'.trans σ)
    (fun v ↦ by rw [hGA, hD]) hG hk (by rw [finrank_prod, finrank_self, hc]) op _ h b, hD]
  simp

end BrokenLine

end Orientation
