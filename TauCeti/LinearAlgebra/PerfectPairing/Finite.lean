/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Finiteness of perfect pairings

If `p : M × N → R` is a perfect pairing and the scalars `R` and the module `M` are finite sets,
then so is `N`: the map `N → (M → R)` sending `y` to `x ↦ p x y` is injective.

Over a field, perfectly paired spaces are finite-dimensional
(`LinearMap.IsPerfPair.finiteDimensional_left` and `LinearMap.IsPerfPair.finiteDimensional_right`)
and have equal dimension.
Thus a linear map between them is bijective exactly when it is injective
(`LinearMap.bijective_iff_injective_of_isPerfPair`).

Over a noetherian domain a module which embeds into the dual of a module of positive `finrank` is
finitely generated (`LinearMap.finite_of_injective_of_finrank_pos`). So the modules in a perfect
pairing are finitely generated as soon as their `finrank` does not have the junk value `0`.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

/-- The right module of a perfect pairing over finite scalars with a finite left module is
finite. -/
theorem IsPerfPair.finite_right (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] [Finite R] [Finite M] :
    Finite N :=
  Finite.of_injective (fun y ↦ ⇑(p.flip y))
    (DFunLike.coe_injective.comp (IsPerfPair.bijective_right p).injective)

variable {K : Type*} [Field K] [Module K M] [Module K N]

/-- The left space of a perfect pairing over a field is finite-dimensional. -/
theorem IsPerfPair.finiteDimensional_left {B : M →ₗ[K] N →ₗ[K] K} (h : B.IsPerfPair) :
    Module.Finite K M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  have : Module.IsReflexive K M := .of_isPerfPair B
  infer_instance

/-- The right space of a perfect pairing over a field is finite-dimensional. -/
theorem IsPerfPair.finiteDimensional_right {B : M →ₗ[K] N →ₗ[K] K} (h : B.IsPerfPair) :
    Module.Finite K N :=
  h.flip.finiteDimensional_left

/-- A linear map between perfectly paired vector spaces is bijective iff it is injective. -/
theorem bijective_iff_injective_of_isPerfPair (f : M →ₗ[K] N)
    {B : N →ₗ[K] M →ₗ[K] K} (h : B.IsPerfPair) :
    Function.Bijective f ↔ Function.Injective f := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  have := h.finiteDimensional_left
  have := h.finiteDimensional_right
  have hd := (Module.finrank_of_isPerfPair B).symm
  rw [Function.Bijective, ← injective_iff_surjective_of_finrank_eq_finrank hd, and_self]

/-- **Finite generation from a pairing.** Let `R` be a noetherian domain and let `p : M → Dual N` be
injective, for instance a perfect pairing. If `N` has positive `finrank`, so that its rank is
finite, then `M` is finitely generated: it embeds into `Rⁿ` by the pairings with a maximal linearly
independent family of `N`. -/
theorem finite_of_injective_of_finrank_pos {R M N : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) (hp : Function.Injective p) (h : 0 < Module.finrank R N) :
    Module.Finite R M := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (Module.finrank R N))
  refine .of_injective (LinearMap.pi fun i ↦ p.flip (v i))
    ((injective_iff_map_eq_zero _).2 fun m hm ↦ hp ?_)
  replace hm (i) : p m (v i) = 0 := congrFun hm i
  ext x
  -- the family `v` is maximal, so a nonzero multiple of `x` lies in its span
  have hx : ¬ LinearIndependent R (Fin.snoc v x : Fin (Module.finrank R N + 1) → N) := fun hx ↦ by
    have := Cardinal.toNat_le_toNat hx.cardinal_lift_le_rank (by
      rw [Module.finrank, Cardinal.toNat_pos] at h
      exact Cardinal.lift_lt_aleph0.2 h.2)
    simp [Module.finrank] at this
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hx
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have h0 : c (Fin.last _) ≠ 0 := fun h0 ↦ hi <| by
    rw [h0, zero_smul, add_zero] at hc
    exact Fin.lastCases h0 (Fintype.linearIndependent_iff.1 hv _ hc) i
  have := congrArg (p m) hc
  simpa [hm, h0] using this

end LinearMap
