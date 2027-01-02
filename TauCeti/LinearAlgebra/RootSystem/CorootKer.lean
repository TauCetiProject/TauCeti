/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Base.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.LinearAlgebra.Dual.DoubleDual
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite

/-!
# Sets of weights and the weights killed by every coroot

Let `P` be a root pairing and let `P.corootKer` be the set of weights killed by every coroot
(`RootPairing.corootKer`), which vanishes when `P` is a root system. This file treats sets `S` of
weights modulo `P.corootKer`. If membership in `S` depends only on the values of the coroots, then
`S` is a union of cosets of `P.corootKer`. If the simple coroots of a base take natural number
values below fixed bounds on `S`, then `S` has a finite image in the quotient by `P.corootKer`.

Over a domain the module `P.corootKer` is reflexive if the weights are finitely
generated, so it is in perfect duality with its dual. For a root datum these are the character and
cocharacter lattices of a torus.

Over a principal ideal domain `P.corootKer` is a direct summand of the weights, so all its linear
forms are pairings with coweights. If the ring has characteristic zero and there are finitely many
roots, the rank of `P.corootKer` is the rank of the weights minus the rank of the roots, and it is
also the rank of the coweights killed by every root. For a root datum these coweights give a
subgroup of finite index in the dual lattice of `P.corootKer`. The corresponding statements over a
field are in `TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite`.

## Main results

* `RootPairing.isReflexive_corootKer`: over a domain, `P.corootKer` is reflexive if the weights are
  finitely generated.
* `RootPairing.add_corootKer_eq_of_forall_mem_iff`: `S + P.corootKer = S` when membership in `S`
  depends only on the values of the coroots.
* `RootPairing.Base.finite_image_mkQ_corootKer`: the image of `S` modulo `P.corootKer` is finite
  when the simple coroots take bounded natural values on `S`.
* `RootPairing.exists_toLinearMap_eq_of_dual_corootKer`: over a principal ideal domain every linear
  form on `P.corootKer` is the pairing with a coweight.
* `RootPairing.finrank_rootSpan_add_finrank_corootKer`, `RootPairing.finrank_corootKer_flip`: the
  rank of `P.corootKer`.
* `RootPairing.finite_quotient_range_flip_corootKer`: for a root datum, the coweights killed by
  every root have finite index in the dual of `P.corootKer`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- Over a domain, the weights killed by every coroot form a reflexive module if the weights are
finitely generated. -/
instance isReflexive_corootKer [IsDomain R] [Module.Finite R M] :
    Module.IsReflexive R P.corootKer := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  rw [corootKer_def, iInf_ker_coroot'_eq]
  exact Submodule.isReflexive_dualCoannihilator _

/-- If membership in `S` depends only on the values of the coroots, then adding a weight killed by
every coroot does not change it. -/
theorem add_mem_iff_of_mem_corootKer {S : Set M}
    (hS : ∀ x y : M, (∀ j, P.coroot' j x = P.coroot' j y) → (x ∈ S ↔ y ∈ S)) {x z : M}
    (hz : z ∈ P.corootKer) : x + z ∈ S ↔ x ∈ S :=
  hS _ _ fun j ↦ by rw [map_add, mem_corootKer.mp hz j, add_zero]

open Pointwise in
/-- **A set of weights cut out by conditions on the coroots is a union of cosets of the weights
killed by every coroot.** -/
theorem add_corootKer_eq_of_forall_mem_iff {S : Set M}
    (hS : ∀ x y : M, (∀ j, P.coroot' j x = P.coroot' j y) → (x ∈ S ↔ y ∈ S)) :
    S + (P.corootKer : Set M) = S := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, 0, zero_mem _, add_zero x⟩⟩
  rintro ⟨y, hy, z, hz, rfl⟩
  exact (add_mem_iff_of_mem_corootKer hS hz).mpr hy

/-- **Weights with bounded natural values on the simple coroots are finite in number modulo the
weights killed by every coroot**: a weight is determined modulo `P.corootKer` by the values of the
simple coroots. -/
theorem Base.finite_image_mkQ_corootKer (b : P.Base) {S : Set M} (c : ι → ℕ)
    (hS : ∀ x ∈ S, ∀ i ∈ b.support, ∃ n < c i, P.coroot' i x = n) :
    (P.corootKer.mkQ '' S).Finite := by
  -- `L` records the values of the simple coroots; its kernel is `P.corootKer`.
  let L : M →ₗ[R] b.support → R := LinearMap.pi fun i ↦ P.coroot' i
  have hL : P.corootKer = LinearMap.ker L := by
    simpa only [L, LinearMap.ker_pi, iInf_subtype] using
      b.iInf_ker_coroot'_support_eq_corootKer.symm
  refine Set.Finite.of_finite_image (f := P.corootKer.liftQ L hL.le) ?_
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hL.ge)).injOn
  refine (Set.Finite.pi' fun i : b.support ↦
    (Set.finite_Iio (c i)).image ((↑) : ℕ → R)).subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
  obtain ⟨n, hn, h⟩ := hS x hx i i.property
  exact ⟨n, hn, by simp [L, h]⟩

section PID

open Module Submodule

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]
  (P : RootPairing ι R M N)

/-- **Every linear form on the weights killed by the coroots is the pairing with a coweight**, over
a principal ideal domain: these weights are a direct summand of the weight lattice. -/
theorem exists_toLinearMap_eq_of_dual_corootKer (φ : Dual R P.corootKer) :
    ∃ y : N, ∀ x : P.corootKer, P.toLinearMap x y = φ x := by
  have : Module.Free R (LinearMap.range (LinearMap.pi P.coroot')) := inferInstance
  obtain ⟨ρ, hρ⟩ : ∃ ρ : M →ₗ[R] P.corootKer, ρ ∘ₗ P.corootKer.subtype = .id := by
    rw [corootKer_def, ← LinearMap.ker_pi]
    exact LinearMap.exists_leftInverse_subtype_ker_of_projective_range _
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right P.toLinearMap).surjective (φ ∘ₗ ρ)
  refine ⟨y, fun x ↦ ?_⟩
  have h := LinearMap.congr_fun hy x
  rw [LinearMap.flip_apply] at h
  rw [h, LinearMap.comp_apply]
  exact congrArg φ (LinearMap.congr_fun hρ x)

private theorem finrank_le_finrank_corootSpan_add :
    finrank R M ≤ finrank R (P.corootSpan R) + finrank R P.corootKer := by
  let f : M →ₗ[R] Dual R (P.corootSpan R) := (P.corootSpan R).subtype.dualMap ∘ₗ P.toLinearMap
  have hker : LinearMap.ker f = P.corootKer := by
    ext x
    rw [LinearMap.mem_ker, mem_corootKer]
    refine ⟨fun h i ↦ LinearMap.congr_fun h ⟨_, subset_span (Set.mem_range_self i)⟩, fun h ↦ ?_⟩
    ext ⟨y, hy⟩
    exact LinearMap.eqOn_span (f := P.toLinearMap x) (g := 0) (by rintro _ ⟨i, rfl⟩; exact h i) hy
  have : IsReflexive R N := .of_isPerfPair P.toLinearMap.flip
  have : Module.Finite R N := .equiv P.flip.toPerfPair.symm
  have h := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_linearMap_self] at h
  have h' := LinearMap.finrank_range_add_finrank_ker f
  rw [hker] at h'
  omega

private theorem finrank_rootSpan_add_le [Finite ι] [CharZero R] :
    finrank R (P.rootSpan R) + finrank R P.corootKer ≤ finrank R M := by
  have : IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (P.rootSpan R).subtype.coprod P.corootKer.subtype) (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _
        (by simpa using P.disjoint_rootSpan_corootKer)]
      simp)
  rwa [finrank_prod] at h

variable [Finite ι] [CharZero R]

private theorem finrank_add_eq_and_eq :
    finrank R (P.rootSpan R) + finrank R P.corootKer = finrank R M ∧
      finrank R (P.rootSpan R) = finrank R (P.corootSpan R) := by
  have : Module.Finite R N := .equiv P.flip.toPerfPair.symm
  have h₁ := P.finrank_le_finrank_corootSpan_add
  have h₂ := P.finrank_rootSpan_add_le
  have h₃ : finrank R N ≤ finrank R (P.rootSpan R) + finrank R P.flip.corootKer :=
    P.flip.finrank_le_finrank_corootSpan_add
  have h₄ : finrank R (P.corootSpan R) + finrank R P.flip.corootKer ≤ finrank R N :=
    P.flip.finrank_rootSpan_add_le
  constructor <;> omega

/-- **The rank of the weights killed by the coroots** is the rank of the weights minus the rank of
the roots. -/
theorem finrank_rootSpan_add_finrank_corootKer :
    finrank R (P.rootSpan R) + finrank R P.corootKer = finrank R M :=
  P.finrank_add_eq_and_eq.1

/-- **The weights killed by every coroot and the coweights killed by every root have the same
rank.** -/
theorem finrank_corootKer_flip : finrank R P.flip.corootKer = finrank R P.corootKer := by
  have : IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.Finite R N := .equiv P.flip.toPerfPair.symm
  have h₁ := P.finrank_rootSpan_add_finrank_corootKer
  have h₂ : finrank R (P.corootSpan R) + finrank R P.flip.corootKer = finrank R N :=
    P.flip.finrank_rootSpan_add_finrank_corootKer
  have h₃ := finrank_of_isPerfPair P.toLinearMap
  have h₄ := P.finrank_add_eq_and_eq.2
  omega

end PID

open Module Submodule in
/-- **The coweights killed by every root have finite index in the dual of the weights killed by
every coroot**, for a root datum. The map is the restriction of the pairing. -/
theorem finite_quotient_range_flip_corootKer {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] [Module.Finite ℤ X] (P : RootPairing ι ℤ X Y) :
    Finite (Dual ℤ P.corootKer ⧸ LinearMap.range
      (P.corootKer.subtype.dualMap ∘ₗ P.toLinearMap.flip ∘ₗ P.flip.corootKer.subtype)) := by
  have : IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  refine finiteQuotientOfFreeOfRankEq _ ?_
  rw [LinearMap.finrank_range_of_inj, P.finrank_corootKer_flip, finrank_linearMap_self]
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ Subtype.ext ?_
  exact P.flip.eq_zero_of_mem_corootKer_of_forall_mem_corootKer_flip y.property
    fun x hx ↦ LinearMap.congr_fun hy ⟨x, hx⟩

end RootPairing
