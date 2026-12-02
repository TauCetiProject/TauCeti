/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.ExponentPrime.Basic
import TauCeti.GroupTheory.Index.Comap

/-!
# Prime-order quotients and character-driven index descent

Let `D ≤ G` be a normal subgroup of finite index whose quotient `G ⧸ D` is commutative, and let
`p` be a prime dividing `[G : D]`. Passing to the quotient of `G ⧸ D` by its `p`-th powers yields
a nontrivial finite commutative group of exponent `p` (since Cauchy's theorem gives an element of
order `p` in `G ⧸ D`, so the `p`-th power endomorphism is not injective, hence not surjective on
the finite group `G ⧸ D`). Separating a nontrivial element by an index-`p` subgroup
(`TauCeti.exists_index_eq_notMem_of_exponent_dvd`) produces a surjective homomorphism
`G →* Multiplicative (ZMod p)` trivial on `D`, and hence a homomorphism `G →* M` trivial on `D`
hitting any `p`-torsion element `ζ` of a monoid `M`.

Combined with `Subgroup.index_comap_lt_of_range_le`, any homomorphism `χ : G →* M` into a monoid
that kills `D` and the range of `N : G' →* G` while being nontrivial at some `x₀ : G` forces the
pullback index `[G' : N⁻¹(D)]` to be strictly smaller than `[G : D]`.

## Main results

* `Subgroup.exists_surjective_hom_zmod_of_prime_dvd_index`: if a prime `p` divides the finite index
  of a normal subgroup `D ≤ G` with commutative quotient, there is a surjective homomorphism
  `G →* Multiplicative (ZMod p)` whose kernel contains `D`.
* `Subgroup.exists_hom_of_prime_dvd_index`: under the same hypotheses, for any `ζ : M` in a monoid
  with `ζ ^ p = 1`, there exist `χ : G →* M` and `x₀ : G` with `χ x₀ = ζ`, `χ y ^ p = 1`
  for all `y : G`, and `χ y = 1` for all `y ∈ D`.
* `Subgroup.index_comap_lt_of_hom_ne_one`: if a homomorphism `χ : G →* M` into a monoid kills a
  finite-index subgroup `D ≤ G` and the range of `N : G' →* G` while being nontrivial at some
  `x₀ : G`, then `(D.comap N).index < D.index`.

## Provenance

Adapted and generalized from `New.exists_char_trivial_of_prime_dvd_index` and
`New.index_comap_lt_of_char_ne_one` in `src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- If a prime `p` divides the finite index of a normal subgroup `D ≤ G` with commutative quotient
`G ⧸ D`, then there exists a surjective homomorphism `χ : G →* Multiplicative (ZMod p)` whose
kernel contains `D`. -/
theorem Subgroup.exists_surjective_hom_zmod_of_prime_dvd_index {G : Type*} [Group G]
    (D : Subgroup G) [D.Normal] [IsMulCommutative (G ⧸ D)] [D.FiniteIndex] {p : ℕ}
    (hp : p.Prime) (hp_dvd : p ∣ D.index) :
    ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧ D ≤ χ.ker := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (G ⧸ D) := D.finite_quotient_of_finiteIndex
  let : CommGroup (G ⧸ D) := { mul_comm := IsMulCommutative.is_comm.comm }
  -- Cauchy gives an element of order `p` in `G ⧸ D`, so the `p`-th power map is not surjective.
  obtain ⟨q, hq⟩ :=
    exists_prime_orderOf_dvd_card' (G := G ⧸ D) p (by rwa [← D.index_eq_card])
  have hpow_not_inj : ¬Function.Injective (powMonoidHom p : (G ⧸ D) →* (G ⧸ D)) :=
    fun hinj ↦ mt orderOf_eq_one_iff.mpr (hq ▸ hp.ne_one)
      (hinj (by simp [powMonoidHom_apply, ← hq, pow_orderOf_eq_one]))
  have hpow_not_surj : ¬Function.Surjective (powMonoidHom p : (G ⧸ D) →* (G ⧸ D)) :=
    fun hsurj ↦ hpow_not_inj (Finite.injective_iff_surjective.mpr hsurj)
  set P : Subgroup (G ⧸ D) := (powMonoidHom p : (G ⧸ D) →* (G ⧸ D)).range
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : (G ⧸ D) ⧸ P, r₀ ≠ 1 := by
    obtain ⟨y, hy⟩ := not_forall.mp hpow_not_surj
    exact ⟨y, mt (QuotientGroup.eq_one_iff y).mp hy⟩
  have hexp : Monoid.exponent ((G ⧸ D) ⧸ P) ∣ p :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P x
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨y, rfl⟩
  -- Separate `r₀ ≠ 1` by an index-`p` subgroup `H` of `(G ⧸ D) ⧸ P`.
  obtain ⟨H, hH_idx, _⟩ := TauCeti.exists_index_eq_notMem_of_exponent_dvd hp hexp hr₀
  have hcard : Nat.card (((G ⧸ D) ⧸ P) ⧸ H) = p := by rwa [← H.index_eq_card]
  have : IsCyclic (((G ⧸ D) ⧸ P) ⧸ H) := isCyclic_of_prime_card hcard
  let e : (((G ⧸ D) ⧸ P) ⧸ H) ≃* Multiplicative (ZMod p) :=
    mulEquivOfCyclicCardEq (by simp [hcard])
  refine ⟨e.toMonoidHom.comp ((QuotientGroup.mk' H).comp
      ((QuotientGroup.mk' P).comp (QuotientGroup.mk' D))),
    e.surjective.comp ((QuotientGroup.mk'_surjective H).comp
      ((QuotientGroup.mk'_surjective P).comp (QuotientGroup.mk'_surjective D))), fun y hy ↦ ?_⟩
  simp [MonoidHom.mem_ker, (QuotientGroup.eq_one_iff y).mpr hy]

/-- If a prime `p` divides the finite index of a normal subgroup `D ≤ G` with commutative quotient
`G ⧸ D`, and `ζ` is an element of a monoid `M` with `ζ ^ p = 1`, then there exist a homomorphism
`χ : G →* M` and `x₀ : G` such that `χ x₀ = ζ`, `χ y ^ p = 1` for all `y : G`,
and `χ y = 1` for all `y ∈ D`. -/
theorem Subgroup.exists_hom_of_prime_dvd_index {G M : Type*} [Group G] [Monoid M] (D : Subgroup G)
    [D.Normal] [IsMulCommutative (G ⧸ D)] [D.FiniteIndex] {p : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ D.index) {ζ : M} (hζ : ζ ^ p = 1) :
    ∃ (χ : G →* M) (x₀ : G),
      χ x₀ = ζ ∧ (∀ y : G, χ y ^ p = 1) ∧ ∀ y ∈ D, χ y = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ_surj, hφ_ker⟩ := D.exists_surjective_hom_zmod_of_prime_dvd_index hp hp_dvd
  let ι : Multiplicative (ZMod p) →* M :=
    { toFun := fun a ↦ ζ ^ a.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [← pow_add, toAdd_mul, ZMod.val_add]
        conv_rhs => rw [← Nat.mod_add_div (a.toAdd.val + b.toAdd.val) p]
        rw [pow_add, pow_mul, hζ, one_pow, mul_one] }
  obtain ⟨x₀, hx₀⟩ := hφ_surj (Multiplicative.ofAdd (1 : ZMod p))
  refine ⟨ι.comp φ, x₀, ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · simp [ι, hx₀, ZMod.val_one]
  · simp only [MonoidHom.comp_apply, ι, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  · simp [ι, MonoidHom.mem_ker.mp (hφ_ker hy)]

/-- If a homomorphism `χ : G →* M` into a monoid kills a finite-index subgroup `D ≤ G` and the
range of `N : G' →* G`, yet is nontrivial at some `x₀ : G`, then the preimage `D.comap N` has
strictly smaller index than `D`. -/
theorem Subgroup.index_comap_lt_of_hom_ne_one {G G' M : Type*} [Group G] [Group G'] [Monoid M]
    (D : Subgroup G) [D.FiniteIndex] (N : G' →* G) {χ : G →* M} {x₀ : G}
    (hχ₀ : χ x₀ ≠ 1) (hχD : ∀ y ∈ D, χ y = 1) (hχN : ∀ z : G', χ (N z) = 1) :
    (D.comap N).index < D.index := by
  let K : Subgroup G :=
    { carrier := {g | χ g = 1}
      one_mem' := map_one χ
      mul_mem' := fun {a b} (ha : χ a = 1) (hb : χ b = 1) ↦ by simp [map_mul, ha, hb]
      inv_mem' := fun {a} (ha : χ a = 1) ↦ by
        have h := map_mul χ a a⁻¹
        simp only [mul_inv_cancel, map_one, ha, one_mul] at h
        exact h.symm }
  refine D.index_comap_lt_of_range_le N (K := K) (fun y hy ↦ hχD y hy) ?_ ?_
  · intro htop
    have hmem : x₀ ∈ K := htop ▸ Subgroup.mem_top x₀
    exact hχ₀ hmem
  · rintro _ ⟨z, rfl⟩
    exact hχN z
